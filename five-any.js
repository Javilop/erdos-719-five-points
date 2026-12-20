// Five points in a projected triple family. No palette inequality.
// Standalone finite checks, all values are safe integers. No dependencies.
"use strict";
function check(ok,...context) {
  if(!ok) throw Error("failed check "+JSON.stringify(context));
}
const nums=Array.from({length:1024},(_,i)=>i);
const bit=nums.map(x=>[1,2,4,8,16,32,64,128,256,512].filter(i=>x&i));
const pc=bit.map(a=>a.length), idx=v=>31-Math.clz32(v);
const masks=nums.slice(0,32).filter(c=>pc[c]>=2);
const pairs=masks.filter(t=>pc[t]==2);
const union=A=>A.reduce((x,k)=>x|k,0);
const perms=[];
function permute(P=[],left=31){
  if(!left) perms.push(nums.slice(0,32).map(t=>union(bit[t].map(i=>P[idx(i)]))));
  for(let i of bit[left]) permute(P.concat(i),left^i);
}
permute(); check(perms.length==120);
function canonical(A,ps=perms){
  const f=a=>a.reduce((x,k)=>x*32+k,0);
  return ps.every(p=>f(A.map(a=>p[a]).sort((a,b)=>a-b))>=f(A));
}
function hall(S){
  for(let i=1;i<(1<<S.length);i++)
    if(pc[union(bit[i].map(j=>S[idx(j)]))]<=pc[i])return false;
  return true;
}
function count(S,i){return S.filter(t=>t&i).length}
function soft(S){return union(bit[union(S)].filter(i=>count(S,i)==2))}
function link(S,Q){
  let G=[0,0,0,0,0,...S];
  for(let i of bit[Q])for(let v of bit[pairs[idx(i)]])
    G[idx(v)]|=pairs[idx(i)]^v;
  for(let [j,m]of S.entries())for(let v of bit[m]) G[idx(v)]|=32<<j;
  return G;
}
// All nonempty matchings. A matching is a list of two-bit masks.
function matchings(G){
  let out=[];
  function go(U,M=[],W=0){
    if(!U){
      if(M.length)out.push({M,W});
      return;
    }
    let i=U&-U;
    go(U^i,M,W);
    for(let j of bit[U&G[idx(i)]])go(U^i^j,M.concat(i|j),W|i|j);
  }
  go(union(G));return out;
}
// Can all edges of G[V] incident with W be hit with this budget?
function cover(G,V,W,budget){
  for(let i of bit[W]){
    let e=G[idx(i)]&V;
    if(!e)continue;
    if(!budget)return false;
    let j=e&-e;
    return cover(G,V^i,W&~i,budget-1)||cover(G,V^j,W&~j,budget-1);
  }
  return true;
}
function puncture(G,M){
  let H=G.slice();
  for(let e of M)for(let i of bit[e]){
    check(H[idx(i)]&(e^i));
    H[idx(i)]^=e^i;
  }
  return H;
}
function first(G){
  let V=union(G);
  return matchings(G).some(({M,W})=>cover(puncture(G,M),V,W,M.length));
}
function second(G,k){
  let V=union(G);
  for(let {M,W}of matchings(G)){
    if(M.length<k-1||bit[V&~W].some(i=>G[idx(i)]&(V&~W)))continue;
    let H=puncture(G,M);
    if(!cover(H,V,V,M.length+2))continue;
    for(let {M:N,W:U}of matchings(H))
      if(N.length>=k&&cover(puncture(H,N),V,U,N.length))return true;
  }
  return false;
}
function bonus(Q,d){
  return nums.slice(0,32).every(m=>pc[m]!=d||bit[Q].some(i=>!(m&pairs[idx(i)])));
}
const profiles=[];
// Random first colours, then any use of available colours on the
// unfilled slots. At least half the permutations always leave a bonus.
function halfBonus(S,q){
  function free(used){return bit[q].some(i=>!(used&pairs[idx(i)]))}
  let good=0;
  for(let f of perms){
    let A=[],M=0;
    for(let [j,m] of S.entries()){
      const c=f[1<<j];
      if(c&m)M|=c;else A.push(m);
    }
    function all(j,m){
      if(j==A.length)return free(m);
      return all(j+1,m)&&bit[A[j]&~m].every(i=>all(j+1,m|i));
    }
    if(all(0,M))good++;
  }
  return good>=60;
}
function register(S,b){
  const d=S.length,T=b==d+1,R=!!soft(S)&&T;
  const min=R?10+d:d==3&&b==5&&S.some(x=>x!=31)?14:11;
  profiles.push({S,d,b,T,R,min});
}
// Degrees <=3. Use all centre graphs, also those with isolated colours.
function single(){
  let scanned=0,passed=0,forced=0,low=0,half=0;
  function test(S){
    let d=S.length,U=union(S),seen=new Set();
    if(d==4){
      if(bit[U].some(i=>count(S,i)<2))return;
      check(U==31);
      register(S,5); return;
    }
    for(let q=0;q<1024;q++){
      let G=link(S,q);
      scanned++;
      if(first(G))continue;
      let B=union(G)&31,b=pc[B];passed++;
      check(b>=4||d==2&&b==3&&S.every(x=>x==B),S,q);
      check(d!=1||pc[S[0]]>=3,S,q);
      if(d==3)check(bit[B].every(i=>count(S,i)>=2),S,q);
      // In an intersecting pair of two-colour slots the witness is tight.
      for(let j=0;j<d;j++)for(let h=0;h<j;h++){
        if(pc[S[j]]==2&&pc[S[h]]==2&&pc[S[j]|S[h]]==3)
           check(d==4,S,q);
      }
      if(d==3&&b==5&&S.some(x=>x!=31)){
        check(second(G,4),S,q);
        forced++;
      }
      if(b>=d+2&&!bonus(q,d)){
        check(second(G,3),S,q);
        low++;
      }
      if(b>=d+2&&S.some(x=>pc[x]==2)){check(halfBonus(S,q),S,q);half++}
      if(!seen.has(b)){register(S,b);seen.add(b)}
    }
  }
  function star(S=[],start=0){
    if(S.length){
      if(!hall(S))return;
      if(canonical(S))test(S);
    }
    if(S.length<4)for(let i=start;i<masks.length;i++)star(S.concat(masks[i]),i);
  }
  star();return {scanned,passed,forced,low,half,profiles:profiles.length};
}
// An SDR is a system of distinct representatives of the lists in S.
function assignments(S){
  const out=[];
  function go(x=[],used=0){
    if(x.length==S.length){out.push(x);return}
    for(let i of bit[S[x.length]&~used]) go(x.concat(i),used|i);
  }
  go();return out;
}
// Without adjacency every slot is external. With adjacency, slot 0
// is the common edge. I is the set of possible omitted centres.
function phases(S,adjacent){
  let A=assignments(S),out=[],B=union(S);
  for(let x of A)for(let y of A){
    if(x.some((v,i)=>y[i]==v)) continue;
    let I=B;
    for(let i=Number(adjacent);i<S.length;i++) I&=~(S[i]&~(x[i]|y[i]));
    if(I)out.push({x,y,I});
  }
  return out;
}
// In the two phases we require different colours in matched external
// slots, even if they are two different neighbours. This only makes
// the finite check stronger. The common edge, if present, must agree.
function compatible(U,V,L){
  for(let p of U)for(let q of V){
    if(L){
      if(p.x[0]!=q.x[0]||p.y[0]!=q.y[0])continue;
      if(pc[p.I|q.I]<2&&(p.I|q.I)&L&~p.x[0])continue;
    }
    let good=true;
    for(let j=Number(!!L);j<p.x.length;j++)
      if(p.x[j]==q.x[j]||p.y[j]==q.y[j]){good=false;break}
    if(good)return true;
  }
  return false;
}
// If these roots are both soft then a two-phase success contradicts
// p <= 9+d1+d2. We need the cases (3,3), (3,4), (4,4).
function nonadjacent(){
  let singles=0,trials=0,expanded=0,actual=0;
  let all=[];
  for(let {S,d,R} of profiles)if(R){
    const P=phases(S,false);
    check(P.length,S);
    singles++;
    if(d>=3)all.push({S,d,P,X:P.map(({x,y})=>[pack(x),pack(y)])});
  }
  function pack(A){return A.reduce((v,t,j)=>v|(t<<(5*j)),0)}
  function orders(d,A=[]){
    if(A.length==d)return [A];
    let ans=[];
    for(let i=0;i<d;i++)if(!A.includes(i))ans.push(...orders(d,A.concat(i)));
    return ans;
  }
  const opts={3:orders(3),4:orders(4)};
  for(let [j,C] of all.entries()){
    let seen=new Set();
    for(let f of perms)for(let o of opts[C.d]){
      let mov=x=>o.map(i=>f[x[i]]),B=mov(C.S);
      let h=pack(B);if(seen.has(h))continue;
      seen.add(h);
      const Y=C.P.map(({x,y})=>[pack(mov(x)),pack(mov(y))]);
      for(let [i,A]of all.entries()){
        if(A.d>C.d||A.d==C.d&&i>j)continue;
        trials++;
        if(A.X.some(([x,y])=>Y.some(([u,v])=>!(x&u)&&!(y&v))))continue;
        expanded++;
        actual+=allShared(A.S,B,0);
      }
    }
  }
  return {singles,trials,expanded,actual};
}
// Exhaustive fallback for all possible common-slot subsets. The union
// of two lists in a genuinely common slot has size at least three.
// Slots with disjoint lists need not be marked common.
function allShared(A,B,L){
  function unrestricted(S){
    let out=[],P=assignments(S);
    for(let x of P)for(let y of P)if(x.every((v,i)=>y[i]!=v))out.push({x,y});
    return out;
  }
  let P=unrestricted(A),Q=unrestricted(B),first=Number(!!L),allowed=0;
  for(let i=first;i<A.length;i++){
    if(pc[A[i]|B[i]]>=3&&(A[i]&B[i]))allowed|=1<<i;
  }
  let tested=0;
  for(let m=allowed;;m=(m-1)&allowed){
    tested++;
    const success=P.some(p=>Q.some(q=>{
      if(L&&(p.x[0]!=q.x[0]||p.y[0]!=q.y[0]))return false;
      let I=union(A),J=union(B);
      for(let j=first;j<B.length;j++){
        let same=m>>j&1;
        if(same&&(p.x[j]==q.x[j]||p.y[j]==q.y[j]))return false;
        if(j<A.length)I&=~(A[j]&~p.x[j]&~p.y[j]&~(same?q.y[j]:0));
        J&=~(B[j]&~q.x[j]&~q.y[j]&~(same?p.y[j]:0));
        if(!I||!J)return false;
      }
      return !L||pc[I|J]>=2||!((I|J)&L&~p.x[0]);
    }));
    if(!success){
      let witnesses=0;
      for(let j=first;j<A.length;j++)if((m>>j&1)&&pc[A[j]]==2&&pc[B[j]]==2&&pc[A[j]|B[j]]==3)witnesses++;
      if(!L)check(A.length==4&&B.length==4&&witnesses>=2,A,B,m);
      else {
        const a=!!soft(A),b=!!soft(B);
        if(a&&b)check(A.length==4&&B.length==4&&witnesses>=1,A,B,L,m);
        else check((a&&A.length==4||b&&B.length==4)&&witnesses>=1,A,B,L,m);
      }
    }
    if(!m)break;
  }
  return tested;
}
// Adjacent roots. First try an ordinary assignment, with equations
// reflecting the actual subset of shared external slots.
function ordinary(A,B,L,shared){
  for(let x of A.P)for(let y of B.P){
    if(x[0]!=y[0])continue;
    let I=A.B,J=B.B;
    for(let j=1;j<A.d;j++){
      const same=shared>>(j-1)&1;
      if(same&&x[j]==y[j]){I=0;break}
      I&=~(A.S[j]&~x[j]&~(same?y[j]:0));
      J&=~(B.S[j]&~y[j]&~(same?x[j]:0));
    }
    if(!I)continue;
    for(let j=A.d;j<B.d;j++)J&=~(B.S[j]&~y[j]);
    if(J&&(pc[I|J]>=2||!((I|J)&L)))return true;
  }
  return false;
}
function adjacent(l){
  const L=(1<<l)-1,ps=perms.filter(f=>f[L]==L);
  let all=[],left=[],one=0,two=0,expanded=0,actual=0;
  for(let d=2;d<=4;d++){
    if(l>d+1)continue;
    function go(ext=[]){
      if(ext.length<d-1){
        for(let v of masks)go(ext.concat(v));
        return;
      }
      const S=[L,...ext],B=union(S);
      if(pc[B]!=d+1||!hall(S)||bit[B].some(i=>count(S,i)<2))return;
      const J=soft(S)&L,M=union(bit[L].filter(i=>count(S,i)<=3));
      const q={S,B,d,J,M,soft:!!soft(S)};
      all.push(q);
      if(canonical(ext,ps))left.push(q);
    }
    go();
  }
  const get=(s)=>s.H??=phases(s.S,true);
  for(let B of all){for(let A of left){
    if(A.d>B.d)continue;
    if(l>=3&&A.J&&B.J&&pc[A.J|B.J]>=2){
      A.P??=assignments(A.S);B.P??=assignments(B.S);
      for(let m=0;m<(1<<(A.d-1));m++){
        if(A.S.some((s,j)=>j&&(m>>(j-1)&1)&&pc[s|B.S[j]]<3))continue;
        check(ordinary(A,B,L,m),l,A.S,B.S,m);
        one++;
      }
      continue;
    }
    if(A.d<3)continue;
    const both=A.soft&&B.soft,medium=l>=4&&A.M&&B.M&&pc[A.M|B.M]>=2;
    if(!both&&!medium)continue;
    two++;
    if(compatible(get(A),get(B),L))continue;
    expanded++;
    actual+=allShared(A.S,B.S,L);
  }
  B.H=undefined;B.P=undefined;
  }
  return {l,one,two,expanded,actual};
}
// All entries in units of 1/100000. Each block contains the three
// soft-edge corrections for lengths 3..5, lower bounds V indexed by
// 1000*l+100*a+floor(6Z), and the list of projection parameter rows.
// Rows: p, soft case, bonus flag, U43,U44,U53,U54, beta3,beta4, parity.
const unit=100000;
const tables=[
 {R:[416,0,0],
  V:{
   2100:18669,2201:-25000,2202:8319,2204:5044,2205:12857,2207:12313,2304:-25000,
   2305:-25000,2306:-25000,2307:-25000,2308:-7912,2309:-25000,2310:-25000,2311:-143,
   2312:-25000,2314:-26,2400:-25000,3100:12453,3201:3198,3202:-6093,3203:-25000,
   3204:3180,3205:-1397,3206:6666,3207:6271,3208:2857,3302:-25000,3303:-25000,
   3304:-25000,3305:-25000,3306:-25000,3307:-25000,3308:-5511,3309:-25000,3310:-667,
   3311:-351,3312:-25000,3313:0,3314:0,3315:-25000,3316:-1394,3400:-9121,
   4100:4666,4200:1333,4203:2000,4206:-163,4209:1044,4303:-25000,4306:-25000,
   4309:-223,4312:0,4315:-1434,4318:-951,4400:-7030
  },
  tuples:[
   [11,1,0,10662,4299,17441,0,0,0,0],
   [11,1,1,4369,0,9948,0,0,0,0],
   [12,1,0,8472,0,15359,0,0,0,0],
   [12,1,1,779,0,4563,0,0,0,0],
   [13,1,0,3992,1789,11360,0,51396,0,0],
   [13,1,1,2202,0,6698,0,41719,0,0]
  ]
 },
 {R:[0,0,1235],
  V:{
   2100:17639,2201:7697,2202:8750,2204:11250,2205:11639,2207:11639,2304:-3069,
   2305:-3327,2306:-2595,2307:-1777,2308:-7442,2309:-662,2310:-7044,2311:-1909,
   2312:-5288,2314:-644,2400:-11640,3100:10084,3201:4000,3202:4434,3203:-1229,
   3204:4465,3205:6000,3206:6111,3207:3649,3208:6803,3302:-2189,3303:-2004,
   3304:-4755,3305:-3791,3306:-2618,3307:-1090,3308:-2158,3309:-2899,3310:-286,
   3311:-5545,3312:-5244,3313:0,3314:-7026,3315:-11311,3316:-658,3400:-6804,
   4100:3718,4200:1636,4203:2000,4206:2290,4209:2290,4303:-3839,4306:-1738,
   4309:-69,4312:0,4315:0,4318:-1541,4400:-2291
  },
  tuples:[
   [14,1,0,5077,2161,6374,0,46525,58506,0],
   [14,1,1,8362,0,6374,0,24903,44197,0],
   [14,3,0,4682,186,10277,0,0,55022,0],
   [14,3,1,1441,0,3423,0,0,49655,0]
  ]
 },
 {R:[4041,2476,1788],
  V:{
   2100:18176,2201:1764,2202:9000,2204:11000,2205:12176,2207:12176,2304:-4231,
   2305:-3177,2306:-2732,2307:-2177,2308:-1589,2309:-7203,2310:-3002,2311:0,
   2312:-2878,2314:0,2400:-12177,3100:10542,3201:4285,3202:3186,3203:176,
   3204:5244,3205:5553,3206:3979,3207:6315,3208:6666,3302:-2052,3303:-4727,
   3304:-7596,3305:-3074,3306:-3736,3307:-5560,3308:-667,3309:-2046,3310:0,
   3311:-1065,3312:-3848,3313:-187,3314:0,3315:-7421,3316:-1755,3400:-7209,
   4100:2949,4200:1555,4203:2000,4206:2444,4209:2722,4303:-723,4306:-500,
   4309:-223,4312:0,4315:0,4318:0,4400:-2723
  },
  tuples:[
   [15,1,0,0,2938,0,7208,16832,36850,0],
   [15,3,0,0,3271,0,6833,0,38225,0],
   [16,1,0,0,21,0,1375,0,27719,0],
   [16,3,0,0,104,0,1541,0,34016,0],
   [17,1,0,0,0,0,0,0,36328,0]
  ]
 },
 {R:[5032,8713,14326],
  V:{
   2100:17379,2201:8120,2202:9000,2204:10826,2205:11427,2207:11427,2304:-2856,
   2305:-4153,2306:-6603,2307:-1428,2308:-3959,2309:-2933,2310:-2864,2311:-653,
   2312:-3681,2314:0,2400:-11428,3100:10235,3201:4069,3202:4504,3203:1768,
   3204:4252,3205:5930,3206:4252,3207:4955,3208:6957,3302:-2342,3303:-2158,
   3304:-2717,3305:-1740,3306:-1963,3307:-2376,3308:-958,3309:-642,3310:-291,
   3311:-1287,3312:-1213,3313:0,3314:-3206,3315:-1945,3316:0,3400:-6958,
   4100:3873,4200:1555,4203:2000,4206:2444,4209:414,4303:-981,4306:-1725,
   4309:-274,4312:0,4315:-14,4318:-647,4400:-2445
  },
  tuples:[
   [18,1,0,0,0,0,0,0,0,6365],
   [19,1,0,0,0,0,0,0,0,0]
  ]
 }
];
function numeric(){
  let total=0,margin=unit;
  for(let {R,V,tuples} of tables){
    let vv=new Map();
    for(let f of profiles){
      let {S,d,b,T}=f;
      f.w=0;f.u=[0,0,0,0];
      for(let j=0;j<d;j++){
        const L=S[j],l=pc[L];
        const m=T?bit[L].filter(i=>count(S,i)<=3).length:0;
        const a=T?Math.min(2,pc[L&soft(S)]):0;
        const r=l>=3?Math.sign(a-1)*R[l-3]:0;
        check(Number.isSafeInteger(r),S,l);
        if(l>=4)for(let k=3;k<=4;k++)f.u[2*(l-4)+k-3]+=d<k?-1:Math.sign(m-1);
        f.w+=l*(unit/5)-unit/2+r;
        if(l==5)continue;
        for(let i of bit[L]){
          const a=count(S,i);
          let Z=0;
          for(let h=0;h<d;h++)if(h!=j&&(S[h]&i)){
            const t=pc[S[h]&L],u=pc[S[h]];
            Z+=12*(u-1)-12/(5-l)*(u-t)+6*(t-1);
          }
          check(Number.isSafeInteger(Z)&&Z>=0);
          const z=a==4?0:Math.floor(Z/6);
          const key=1000*l+100*a+z,v=V[key];
          check(Number.isSafeInteger(v),S,key);
          f.w+=v;vv.set(key,{l,a,z,v});
        }
      }
    }
    for(let A of vv.values())for(let B of vv.values())if(A.l==B.l){
      let u=A.a+B.a,den=6*(A.l+u-2)-A.z-B.z;
      if(u>=6)check(A.v+B.v<=0,A,B);
      else check(den>0&&10*den*(A.v+B.v)<=6*unit*(5-A.l)*(6-u),A,B);
    }
    check(R.length==3&&R.every(t=>t>=0));
    for(let [p,t,g,L1,L2,L3,L4,b3,b4,o]of tuples){
      check(Math.min(L1,L2,L3,L4,b3,b4,o)>=0);
      check(p<=14||L1+L3==0);
      check(p<=16||L2+L4==0);
      check(p<=15||b3==0);
      check(p<=17||b4==0);
      check(p==18||o==0);
      const h=p==19?56:2*(2*p-9+(p==11&&!g?1:0));
      const k3=p<=14?1:4,k4=p==17?5:t;
      for(let f of profiles){
        let {min,d,b,w,u,R,S,T}=f;
        if(min>p||p<=12&&!g&&!T)continue;
        if((p==13||p==14)&&!g&&!T&&S.some(x=>pc[x]==2))continue;
        if(t==3&&p<=15&&R&&d==3)continue;
        if(t==3&&R&&d==4&&!(S[0]==3&&S[1]==5))continue;
        const j3=R&&d==3,j4=R&&d==4;
        const lhs=h*(w+L1*u[0]+L2*u[1]+L3*u[2]+L4*u[3]+(j3?b3:0)+(j4?b4:0)-o*(4-d));
        const rhs=((9-(p<=12?2:1)*g)*unit+b3*k3+b4*k4-2*o)*d;
        check(Number.isSafeInteger(lhs)&&lhs>rhs,f,p,t,g,lhs,rhs);
        margin=Math.min(margin,Math.floor((lhs-rhs)/(h*d)));
        total++;
      }
    }
  }
  return {total,margin};
}
const result={single:single(),nonadjacent:nonadjacent(),adjacent:[2,3,4,5].map(adjacent),numeric:numeric()};
console.log(JSON.stringify(result));
