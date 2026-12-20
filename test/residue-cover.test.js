'use strict';

const test = require('node:test');
const assert = require('node:assert/strict');
const {
  maxDisjointPairCoverage: opt,
  expandDisjointPairWitness: expand
} = require('..');

// Independent natural-period phase masks: no normalized slot layout is used.
function testGcd(a,b){while(b)[a,b]=[b,a%b];return a;}
function periodOf(rows){return rows.flat().reduce((a,b)=>a/testGcd(a,b)*b,1);}
const pop16=Array.from({length:65536},()=>0);
for(let i=1;i<pop16.length;i++)pop16[i]=pop16[i>>1]+(i&1);
function popDirect(v){let s=0;while(v){s+=pop16[Number(v&65535n)];v>>=16n;}return s;}
function literalPhases(moduli,P){
  return moduli.map(m=>Array.from({length:m},(_,r)=>{
    let b=0n;for(let x=0;x<P;x++)if(x%m===r)b|=1n<<BigInt(x);
    return b;
  }));
}
function subsetTable(phases){
  let out=[[0n,0]];
  for(const p of phases){const a=out.map(([o,n])=>[o|p,n+1]);out=out.concat(a);}
  return out;
}
function jointLiteralAll(pairs){
  const moduli=pairs.flat(),P=periodOf(pairs),ls=literalPhases(moduli,P).map(subsetTable);
  let stride=1;
  const strides=moduli.map(m=>{const s=stride;stride*=m+1;return s;});
  const best=new Uint16Array(stride);
  let visits=0;
  function search(i,mask,key){
    if(i===ls.length){
      visits++;
      const n=popDirect(mask);
      if(n>best[key])best[key]=n;
      return;
    }
    for(const [o,n] of ls[i])search(i+1,mask|o,key+n*strides[i]);
  }
  search(0,0n,0);
  return {P,visits,tests:[...best].map((best,key)=>[best,
    moduli.map((m,i)=>Math.floor(key/strides[i])%(m+1))])};
}
function jointLiteralFixed(pairs,budget){
  const moduli=pairs.flat(),P=periodOf(pairs),q=budget.flat();
  const ls=literalPhases(moduli,P).map((p,i)=>{
    const out=[];
    function search(pos,k,mask){
      if(k===0){out.push(mask);return;}
      for(let j=pos;j<=p.length-k;j++)search(j+1,k-1,mask|p[j]);
    }
    search(0,Math.min(q[i],moduli[i]),0n);return out;
  });
  let visits=0,best=0;
  function rec(i,mask){
    if(i===ls.length){visits++;best=Math.max(best,popDirect(mask));return;}
    for(const o of ls[i])rec(i+1,mask|o);
  }
  rec(0,0n);return {best,visits};
}
function literalWitness(pairs,quota,covered,expand){
  const rows=expand(pairs,quota),P=periodOf(pairs),moduli=pairs.flat();
  const full=rows.flat(),q=quota.flat();
  for(let i=0;i<full.length;i++){
    if(full[i].length!==Math.min(q[i],moduli[i]) || new Set(full[i]).size!==full[i].length ||
      full[i].some(x=>x<0n||x>=BigInt(moduli[i])))throw new Error('invalid witness phase cardinality or range');
  }
  let actual=0;
  for(let x=0;x<P;x++)if(full.some((out,i)=>out.includes(BigInt(x%moduli[i]))))actual++;
  if(BigInt(actual)!==covered)throw new Error('literal witness miss');
}

let comparisons = 0;
const equal = (a,b) => { comparisons++; assert.equal(a,b); };

test('all quota vectors against a literal independent phase oracle',()=>{
  for(const pairs of [[[2,2],[3,3],[5,5]],[[2,4],[3,3]],[[2,3],[5,5]]]){
    const all=jointLiteralAll(pairs);
    for(let i=0;i<all.tests.length;i++){
      const [n,flat]=all.tests[i],q=pairs.map((_,k)=>flat.slice(2*k,2*k+2));
      const o=opt(pairs,q);
      equal(o.covered,BigInt(n)); equal(o.period,BigInt(all.P));
      if(i%101===0)literalWitness(pairs,q,o.covered,expand);
    }
  }
});

test('literal mixed pair partials, clipping, and full cover',()=>{
  for(const [pairs,q] of [
    [[[4,6],[5,5],[7,7]],[[3,2],[1,1],[1,1]]],
    [[[8,12],[10,10],[14,14]],[[2,2],[1,0],[0,0]]],
    [[[2,4],[3,9],[5,25]],[[7,1],[0,0],[0,0]]],
    [[[4,6],[5,25]],[[3,2],[1,1]]]
  ]){
    const direct=jointLiteralFixed(pairs,q);
    const result=opt(pairs,q);
    equal(result.covered,BigInt(direct.best));
    literalWitness(pairs,q,result.covered,expand);
  }
});

test('two live groups: literal optimum and unique unordered alignment',()=>{
  const pairs=[[4,4],[6,6],[10,10],[14,14]],q=[[1,0],[1,0],[1,0],[1,0]];
  const o=opt(pairs,q),direct=jointLiteralFixed(pairs,q);
  equal(o.period,420n); equal(o.covered,219n); equal(o.uncovered,201n);
  equal(o.covered,BigInt(direct.best)); equal(o.plan.anon.branch,'two-group-mitm');
  literalWitness(pairs,q,o.covered,expand);
  let min=Infinity,ways=0;
  const w=[2,3,5,7];
  for(let mask=1;mask<15;mask+=2){
    const a=w.reduce((p,x,i)=>p*(mask&(1<<i)?x-1:x),1);
    const b=w.reduce((p,x,i)=>p*(mask&(1<<i)?x:x-1),1);
    if(a+b<min){min=a+b;ways=1;}else if(a+b===min)ways++;
  }
  equal(min,201); equal(ways,1);
});

// Each direction enumerates all integer occupancies of its exact quota
// across anonymous classes. No canonicalization or subset partition logic.
function bruteUnrestricted(n,widths,demands){
  const vectors=widths.map((w,i)=>{
    const out=[],line=new Array(n);
    function rec(j,left){
      if(j===n){if(!left)out.push(line.slice());return;}
      for(let x=0;x<=Math.min(w,left);x++){line[j]=x;rec(j+1,left-x);}
    }
    rec(0,demands[i]);return out;
  });
  let best=Infinity;
  function rec(i,values){
    if(i===widths.length){best=Math.min(best,values.reduce((a,b)=>a+b,0));return;}
    for(const row of vectors[i])rec(i+1,values.map((p,j)=>p*(widths[i]-row[j])));
  }
  rec(0,new Array(n).fill(1));
  return best;
}

test('three live groups: actual subset DP equals unrestricted occupancy',()=>{
  const h=[2,3,5,7,11],pairs=h.map(x=>[3*x,3*x]);
  for(const d of [[1,1,2,3,3],[1,2,1,1,2],[1,1,2,1,3],[1,2,1,2,1]]){
    const q=d.map(x=>[x,0]),o=opt(pairs,q);
    equal(o.plan.anon.branch,'partition-dp');
    equal(o.uncovered,BigInt(bruteUnrestricted(3,h,d)));
    literalWitness(pairs,q,o.covered,expand);
  }
});

test('quota guards and supported indexed equal moduli',()=>{
  equal(opt([[1,1]],[[0,0]]).covered,0n);
  equal(opt([[1,1]],[[0,9]]).covered,1n);
  equal(opt([[2,2]],[[1,1]]).covered,2n);
  equal(opt([[4,4],[6,6]],[[1,0],[1,0]]).uncovered,7n);
  assert.throws(()=>opt([[0,1]],[[0,0]]),RangeError);
  assert.throws(()=>opt([[6,9],[10,20]],[[1,1],[1,1]]),RangeError);
  assert.throws(()=>opt([[2,3]],[[0,-1]]),RangeError);
  assert.throws(()=>opt([[4,4],[6,6],[10,10],[14,14]],[[1,0],[1,0],[1,0],[1,0]],{maxSteps:2}),RangeError);
  assert.throws(()=>expand([[4,4]],[[2,0]],{maxPhases:1}),RangeError);
});

test('374-bit period is solved compactly without scanning it',()=>{
  const g=10n**110n;
  const pairs=[2n,3n,5n,7n].map(h=>[g*h,g*h]);
  const q=[[2n*(g-2n)+1n,0n],[1n,0n],[1n,0n],[1n,0n]];
  const ans=opt(pairs,q);
  equal(ans.period.toString(2).length,374);
  equal(ans.uncovered,201n);
  equal(ans.plan.anon.branch,'two-group-mitm');
  assert.ok(ans.steps<100);
  assert.throws(()=>expand(pairs,q),RangeError);
});
