'use strict';

const min = (a, b) => a < b ? a : b;
function asBig(x, name) {
  if (typeof x === 'bigint') return x;
  if (typeof x === 'number' && Number.isSafeInteger(x)) return BigInt(x);
  throw new TypeError(name + ' must be bigint or a safe integer');
}
function gcd(a, b) {
  while (b !== 0n) [a, b] = [b, a % b];
  return a;
}
function product(xs) { return xs.reduce((a, b) => a * b, 1n); }

function input(pairs, budgets) {
  if (!Array.isArray(pairs) || pairs.length === 0 || pairs.length > 14 ||
      !Array.isArray(budgets) || pairs.length !== budgets.length) {
    throw new RangeError('provide 1 to 14 modulus pairs and matching budget pairs');
  }
  const read = (row, name) => {
    if (!Array.isArray(row) || row.length !== 2) throw new TypeError(name + ' must be a pair');
    return row.map(x => asBig(x, name));
  };
  const moduli = pairs.map(row => read(row, 'moduli'));
  const limits = budgets.map(row => read(row, 'budgets'));
  if (moduli.flat().some(x => x <= 0n) || limits.flat().some(x => x < 0n)) {
    throw new RangeError('moduli must be positive and budgets nonnegative');
  }
  const g = moduli.flat().reduce(gcd);
  let prefix = 1n;
  const sides = moduli.map(([a, b], i) => {
    const h = gcd(a / g, b / g);
    const A = a / g / h, B = b / g / h;
    const local = h * A * B;
    if (gcd(prefix, local) !== 1n) throw new RangeError('normalized pair periods not pairwise coprime');
    prefix *= local;
    const L = min(a, limits[i][0]), R = min(b, limits[i][1]);
    const ua = L / A, ub = R / B, ra = L % A, rb = R % B;
    return {h,A,B,ua,ub,ra,rb,F:ua+ub};
  });
  return {g,period:g*prefix,sides,moduli,limits};
}

// Optimal normalized anonymous residual. No loop over n or any width.
function anonymous(n, widths, demands, tick) {
  const full = demands.map((d,i) => d / widths[i]);
  const rem = demands.map((d,i) => d % widths[i]);
  const starts = [];
  let p = 0n;
  for (const u of full) { starts.push(n === 0n ? 0n : p % n); p += u; }
  const live = n-p;
  const fractions = rem.map((s,i) => s === 0n ? -1 : i).filter(i => i >= 0);
  const W = product(widths);
  const fractionalOffset = widths.map((h,i) => n === 0n || !rem[i] ? -1n : (starts[i]+full[i])%n);
  if (live <= 0n) return {cost:0n,full,starts,fractionalOffset,live:0n,branch:'covered'};
  const m = fractions.length;
  if (m === 0) return {cost:live*W,full,starts,fractionalOffset,live,branch:'whole-only'};
  const groups = Number(min(live, BigInt(m)));
  const normalizedIn = i => W / widths[i];
  if (groups === m) {
    let cost = live*W;
    for (let t=0;t<m;t++) {
      const i=fractions[t]; fractionalOffset[i]=p+BigInt(t);
      cost -= normalizedIn(i)*rem[i];
    }
    return {cost,full,starts,fractionalOffset,live,branch:'separate'};
  }
  if (groups === m-1) {
    const order = fractions.slice().sort((i,j) => {
      const lhs=rem[i]*widths[j], rhs=rem[j]*widths[i];
      return lhs<rhs?-1:lhs>rhs?1:i-j;
    });
    let cost = live*W;
    for(let t=0;t<m;t++) {
      const i=order[t]; fractionalOffset[i]=p+BigInt(Math.max(0,t-1));
      cost -= normalizedIn(i)*rem[i];
    }
    const i=order[0],j=order[1];
    cost += (normalizedIn(i)/widths[j])*rem[i]*rem[j];
    return {cost,full,starts,fractionalOffset,live,branch:'one-collision'};
  }
  if (groups === 2) {
    // A half entry is a subset product scaled by that half's entire width.
    const mid=m>>1;
    function half(indices) {
      const base=product(indices.map(i=>widths[i]));
      const result=[[base,0]];
      for(let b=0;b<indices.length;b++){
        const i=indices[b],len=result.length;
        for(let z=0;z<len;z++){
          tick();
          result.push([result[z][0]/widths[i]*(widths[i]-rem[i]),result[z][1]|(1<<b)]);
        }
      }
      return {base,list:result,all:result.at(-1)[0]};
    }
    const leftHalf=half(fractions.slice(0,mid)),rightHalf=half(fractions.slice(mid));
    const denominator=leftHalf.base*rightHalf.base;
    const target=denominator*leftHalf.all*rightHalf.all;
    const rs=rightHalf.list.sort(([a],[b])=>{tick();return a<b?-1:a>b?1:0;});
    let best=0n, chosen=0;
    for(const [left,leftMask] of leftHalf.list){
      let lo=0,hi=rs.length;
      while(lo<hi){
        tick();
        const p=(lo+hi)>>1,x=left*rs[p][0];
        if(x*x<=target)lo=p+1;else hi=p;
      }
      if(lo){
        const [right,rightMask]=rs[lo-1], x=left*right;
        if(x>best){best=x;chosen=leftMask|(rightMask<<mid);}
      }
    }
    if(!chosen||chosen===(1<<m)-1)throw new Error('two-group choice must be nontrivial');
    for(let t=0;t<m;t++)fractionalOffset[fractions[t]]=p+BigInt(chosen&(1<<t)?0:1);
    const cost=(W/denominator)*(best+target/best);
    return {cost,full,starts,fractionalOffset,live,branch:'two-group-mitm'};
  }
  const top=(1<<m)-1, w=[W], count=[0];
  for(let mask=1;mask<=top;mask++) {
    tick();
    const bit=mask&-mask, old=mask^bit, i=fractions[31-Math.clz32(bit)];
    w[mask]=(w[old]/widths[i])*(widths[i]-rem[i]);
    count[mask]=count[old]+1;
  }
  const memo=Array.from({length:groups+1},()=>new Map());
  function solve(mask,k) {
    if(k===1) return [w[mask],mask];
    const old=memo[k].get(mask);
    if(old!==undefined) return old;
    const bit=mask&-mask, rest=mask^bit;
    let best;
    for(let sub=rest;;sub=(sub-1)&rest){
      tick();
      const block=sub|bit, remain=mask^block;
      if(count[remain]>=k-1) {
        const loss=w[block]+solve(remain,k-1)[0];
        if(best===undefined || loss<best[0]) best=[loss,block];
      }
      if(!sub) break;
    }
    memo[k].set(mask,best); return best;
  }
  const [cost]=solve(top,groups);
  let left=top;
  for(let c=0;c<groups;c++){
    const block=solve(left,groups-c)[1];
    for(let bits=block;bits;bits&=bits-1) fractionalOffset[fractions[31-Math.clz32(bits&-bits)]]=p+BigInt(c);
    left^=block;
  }
  return {cost,full,starts,fractionalOffset,live,branch:'partition-dp'};
}

function maxDisjointPairCoverage(pairs,budgets,{maxSteps=1000000}={}) {
  if(!Number.isSafeInteger(maxSteps)||maxSteps<1) throw new RangeError('maxSteps must be a positive safe integer');
  let steps=0;
  const tick=()=>{ if(++steps>maxSteps) throw new RangeError('exact search step limit reached'); };
  const {g,period,sides}=input(pairs,budgets);
  const mod=sides.length, widths=sides.map(s=>s.h);
  let cover=0n;
  const axisStarts=sides.map(s=>{
    const a=(cover%g)*s.h; cover=min(g,cover+s.F/s.h);
    return [a,(a+s.ua)%(g*s.h)];
  });
  if(cover===g) return {g,period,covered:period,uncovered:0n,steps,plan:{kind:'full',axisStarts}};

  const active=[];
  for(let i=0;i<mod;i++){
    if(sides[i].ra) active.push([i,0]);
    if(sides[i].rb) active.push([i,1]);
  }
  const marks=sides.map(()=>[-1,-1]), positions=sides.map(()=>[-1,-1]);
  const scaled=product(sides.map(s=>s.A*s.B));
  let best;
  const stats={patterns:0,localOptions:0,jointMarked:0,anonymousCalls:0,anonymousCacheHits:0};
  function alternatives(s,t,n) {
    const caps=t.map(q=>s.h-BigInt(q)), out=[];
    const xs=t.map(()=>0n);
    function endpoints(j,sum){
      tick();
      if(sum>s.F)return;
      if(j===t.length){
        const left=s.F-sum, maximum=n*s.h;
        if(left<=maximum)out.push({xs:xs.slice(),left});
        const r=left%s.h;
        if(r===0n || left-r>maximum)return;
        for(let u=0;u<t.length;u++){
          if(xs[u]===0n && r<caps[u]){
            const copy=xs.slice(); copy[u]=r; out.push({xs:copy,left:left-r});
          }
        }
        return;
      }
      endpoints(j+1,sum);
      if(caps[j]>0n){xs[j]=caps[j];endpoints(j+1,sum+caps[j]);xs[j]=0n;}
    }
    endpoints(0,0n);
    stats.localOptions+=out.length;
    return out;
  }
  function evaluate(m) {
    tick();
    stats.patterns++;
    const n=g-BigInt(m);
    const reserved=sides.map(()=>Array(m).fill(0)), reductions=sides.map(()=>Array(m).fill(0n));
    for(let i=0;i<mod;i++){
      const {A,B,ra,rb}=sides[i];
      const [a,b]=marks[i], [p,q]=positions[i];
      if(a>=0){reserved[i][a]=Math.max(reserved[i][a],p+1);reductions[i][a]+=B*ra;}
      if(b>=0){reserved[i][b]=Math.max(reserved[i][b],q+1);reductions[i][b]+=A*rb;}
      if(a>=0 && a===b && p===q) reductions[i][a]-=ra*rb;
    }
    const lists=sides.map((s,i)=>alternatives(s,reserved[i],n));
    if(lists.some(xs=>!xs.length))return;
    const choices=[], demand=[], cache=new Map();
    function combine(i,rowLoss){
      tick();
      if(i===mod){
        stats.jointMarked++;
        const markedCost=rowLoss.reduce((a,b)=>a+b,0n);
        if(best!==undefined&&markedCost>=best.uncovered)return;
        const key=demand.join(',');
        let anon=cache.get(key);
        if(anon===undefined){anon=anonymous(n,widths,demand,tick);cache.set(key,anon);stats.anonymousCalls++;}
        else stats.anonymousCacheHits++;
        const uncovered=markedCost+scaled*anon.cost;
        if(best===undefined||uncovered<best.uncovered){
          best={uncovered,plan:{kind:'marked',marked:m,marks:marks.map(x=>x.slice()),
            positions:positions.map(x=>x.slice()), markedFull:choices.map(x=>x.slice()), anon}};
        }
        return;
      }
      const s=sides[i], P=s.A*s.B;
      for(const x of lists[i]){
        choices[i]=x.xs;demand[i]=x.left;
        combine(i+1,rowLoss.map((y,j)=>y*(P*(s.h-x.xs[j])-reductions[i][j])));
      }
    }
    combine(0,Array(m).fill(1n));
  }
  function inner(i,m){
    tick();
    if(i===mod){evaluate(m);return;}
    const [a,b]=marks[i];
    positions[i]=[a<0?-1:0,b<0?-1:0];
    inner(i+1,m);
    if(a>=0&&a===b&&sides[i].h>1n){positions[i][1]=1;inner(i+1,m);}
  }
  function partitions(j,m){
    tick();
    if(j===active.length){inner(0,m);return;}
    const [i,a]=active[j];
    for(let c=0;c<m;c++){marks[i][a]=c;partitions(j+1,m);}
    if(BigInt(m)<g){marks[i][a]=m;partitions(j+1,m+1);}
  }
  partitions(0,0);
  if(best===undefined)throw new Error('no feasible compact placement');
  return {g,period,covered:period-best.uncovered,uncovered:best.uncovered,steps,stats,plan:best.plan};
}

function expandDisjointPairWitness(pairs,budgets,{maxPhases=100000,maxSteps=1000000}={}) {
  if(!Number.isSafeInteger(maxPhases)||maxPhases<0) throw new RangeError('invalid maxPhases');
  const {g,sides,moduli,limits}=input(pairs,budgets);
  const total=moduli.reduce((z,row,i)=>z+min(row[0],limits[i][0])+min(row[1],limits[i][1]),0n);
  if(total>BigInt(maxPhases))throw new RangeError('expanded witness exceeds maxPhases');
  const {plan}=maxDisjointPairCoverage(pairs,budgets,{maxSteps});
  return sides.map((s,i)=>{
    const out=[[],[]];
    const emit=(ax,j,p,t)=>{for(let x=0n;x<t;x++)out[ax].push(j+g*p+g*s.h*x);};
    if(plan.kind==='full'){
      for(const [ax,u,r,A] of [[0,s.ua,s.ra,s.A],[1,s.ub,s.rb,s.B]]){
        const start=plan.axisStarts[i][ax], m=g*s.h;
        for(let t=0n;t<u;t++){const slot=(start+t)%m;emit(ax,slot/s.h,slot%s.h,A);}
        if(r){const slot=(start+u)%m;emit(ax,slot/s.h,slot%s.h,r);}
      }
      return out;
    }
    const cap=[s.A,s.B], left=[s.ua,s.ub], reserved=Array(plan.marked).fill(0);
    for(let ax=0;ax<2;ax++){
      const j=plan.marks[i][ax], p=plan.positions[i][ax];
      if(j>=0){reserved[j]=Math.max(reserved[j],p+1);emit(ax,BigInt(j),BigInt(p),ax?s.rb:s.ra);}
    }
    const full=(j,start,n)=>{
      for(let t=0n;t<n;t++){
        const ax=left[0]>0n?0:1;
        if(!left[ax]) throw new Error('inconsistent compact allocation');
        left[ax]--;emit(ax,j,start+t,cap[ax]);
      }
    };
    for(let j=0;j<plan.marked;j++)full(BigInt(j),BigInt(reserved[j]),plan.markedFull[i][j]);
    const m=BigInt(plan.marked),n=g-m,a=plan.anon;
    for(let t=0n;t<a.full[i];t++)full(m+(a.starts[i]+t)%n,0n,s.h);
    if(a.fractionalOffset[i]>=0n){
      const residual=left[0]+left[1];full(m+a.fractionalOffset[i],0n,residual);
    }
    if(left[0]||left[1])throw new Error('incomplete compact allocation');
    return out;
  });
}

module.exports={maxDisjointPairCoverage,expandDisjointPairWitness};
