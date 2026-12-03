import{mkdirSync,readdirSync,readFileSync,writeFileSync}from'node:fs';
import{join}from'node:path';
const I=process.env.MAKEFUN_INPUT_DIR??'/input',O=process.env.MAKEFUN_OUTPUT_DIR??'/output';
const ML=128,MK=64,NG=-1e18;
const pF=new Int32Array(ML+1),pE=new Int32Array(ML+1),F=new Uint8Array((MK+1)*(ML+1)),B=new Uint8Array((MK+1)*(ML+2)),mk=new Int32Array(ML+1),cE=new Uint8Array(ML),lb=new Int8Array(ML),lo=new Int8Array(ML),wM=new Int32Array(ML);
let wS=0;
const pU=new Float64Array(ML+1),pV=new Float64Array(ML+1),fW=new Float64Array((MK+1)*(ML+1)),bW=new Float64Array((MK+1)*(ML+2)),w1=new Float64Array(ML),pW=new Float64Array(ML+1);
// GAC line solver with DP-witness reasons (RO[c]=witness positions, RO.conflict on UNSAT)
function SL(ln,L,cl,out,RO){
const k=cl.length,W=L+1,W2=L+2;
for(let i=0;i<L;i++){pF[i+1]=pF[i]+(ln[i]===1);pE[i+1]=pE[i]+(ln[i]===2)}
for(let i=0;i<=L;i++)F[i]=pF[i]===0?1:0;
for(let j=1;j<=k;j++){F[j*W]=0;const n=cl[j-1];
for(let i=1;i<=L;i++){let ok=F[j*W+i-1]===1&&ln[i-1]!==1;
if(!ok){const s=i-n;if(s>=0&&pE[i]===pE[s])ok=j===1?F[s]===1:s>=1&&ln[s-1]!==1&&F[(j-1)*W+s-1]===1}
F[j*W+i]=ok?1:0}}
for(let i=0;i<=L;i++)B[k*W2+i]=pF[L]===pF[i]?1:0;
for(let j=k-1;j>=0;j--){B[j*W2+L]=0;const n=cl[j];
for(let i=L-1;i>=0;i--){let ok=ln[i]!==1&&B[j*W2+i+1]===1;
if(!ok){const e=i+n;if(e<=L&&pE[e]===pE[i])ok=j===k-1?B[k*W2+e]===1:e<L&&ln[e]!==1&&B[(j+1)*W2+e+1]===1}
B[j*W2+i]=ok?1:0}}
let FM=null,BM=null;
const un=(a,r,st)=>{for(const t of r)if(wM[t]!==st){wM[t]=st;a.push(t)}};
function WF(j,i){const key=j*W+i;if(FM[key])return FM[key];let r;
if(j===0){r=[];for(let t=0;t<i;t++)if(ln[t]===1){r=[t];break}}
else if(i===0)r=[];
else{const n=cl[j-1],a=[],st=++wS;
if(ln[i-1]===1)un(a,[i-1],st);else un(a,WF(j,i-1),st);
const s=i-n;
if(s>=0){let et=-1;for(let t=s;t<i;t++)if(ln[t]===2){et=t;break}
if(et>=0)un(a,[et],st);
else if(j===1)un(a,WF(0,s),st);
else if(s>=1){if(ln[s-1]===1)un(a,[s-1],st);else un(a,WF(j-1,s-1),st)}}
r=a}
FM[key]=r;return r}
function WB(j,i){const key=j*W2+i;if(BM[key])return BM[key];let r;
if(j===k){r=[];for(let t=i;t<L;t++)if(ln[t]===1){r=[t];break}}
else if(i===L)r=[];
else{const n=cl[j],a=[],st=++wS;
if(ln[i]===1)un(a,[i],st);else un(a,WB(j,i+1),st);
const e=i+n;
if(e<=L){let et=-1;for(let t=i;t<e;t++)if(ln[t]===2){et=t;break}
if(et>=0)un(a,[et],st);
else if(j===k-1)un(a,WB(k,e),st);
else if(e<L){if(ln[e]===1)un(a,[e],st);else un(a,WB(j+1,e+1),st)}}
r=a}
BM[key]=r;return r}
function RF(c,val){const st=++wS,a=[];
if(val===1){for(let j=0;j<=k;j++){if(!F[j*W+c])un(a,WF(j,c),st);else un(a,WB(j,c+1),st)}}
else{for(let j=0;j<k;j++){const n=cl[j];
for(let s=Math.max(0,c-n+1);s<=Math.min(c,L-n);s++){const e=s+n;let et=-1;
for(let t=s;t<e;t++)if(ln[t]===2){et=t;break}
if(et>=0){un(a,[et],st);continue}
const lok=j===0?F[s]===1:s>=1&&ln[s-1]!==1&&F[j*W+s-1]===1;
if(!lok){if(j===0)un(a,WF(0,s),st);else if(s>=1){if(ln[s-1]===1)un(a,[s-1],st);else un(a,WF(j,s-1),st)}continue}
if(j===k-1)un(a,WB(k,e),st);else if(e<L){if(ln[e]===1)un(a,[e],st);else un(a,WB(j+1,e+1),st)}}}}
return a}
if(!F[k*W+L]){if(RO){FM=new Array((k+1)*W).fill(null);BM=new Array((k+1)*W2).fill(null);RO.conflict=WF(k,L).slice()}return false}
for(let c=0;c<L;c++){cE[c]=0;if(ln[c]===1)continue;for(let j=0;j<=k;j++)if(F[j*W+c]&&B[j*W2+c+1]){cE[c]=1;break}}
for(let i=0;i<=L;i++)mk[i]=0;
for(let j=0;j<k;j++){const n=cl[j];
for(let s=0;s+n<=L;s++){if(pE[s+n]!==pE[s])continue;
const lf=j===0?F[s]===1:s>=1&&ln[s-1]!==1&&F[j*W+s-1]===1;if(!lf)continue;
const e=s+n,rt=j===k-1?B[k*W2+e]===1:e<L&&ln[e]!==1&&B[(j+1)*W2+e+1]===1;if(!rt)continue;
mk[s]++;mk[e]--}}
let run=0;
for(let c=0;c<L;c++){run+=mk[c];const f=run>0,e=cE[c]===1;
if(!f&&!e){if(RO){FM=new Array((k+1)*W).fill(null);BM=new Array((k+1)*W2).fill(null);const st=++wS,a=[];un(a,RF(c,1),st);un(a,RF(c,2),st);RO.conflict=a}return false}
out[c]=f&&e?0:f?1:2}
if(RO){let nd=false;for(let c=0;c<L;c++)if(out[c]!==ln[c]&&out[c]!==0){nd=true;break}
if(nd){FM=new Array((k+1)*W).fill(null);BM=new Array((k+1)*W2).fill(null);
for(let c=0;c<L;c++)if(out[c]!==ln[c]&&out[c]!==0)RO[c]=RF(c,out[c])}}
return true}
function VF(P,g){const{W,H,rows,cols}=P;
const ck=(off,st,n,cl)=>{let r=0,j=0;for(let i=0;i<n;i++){if(g[off+i*st]===1)r++;else if(r){if(cl[j++]!==r)return false;r=0}}if(r&&cl[j++]!==r)return false;return j===cl.length};
for(let y=0;y<H;y++)if(!ck(y*W,1,W,rows[y]))return false;
for(let x=0;x<W;x++)if(!ck(x,W,H,cols[x]))return false;
return true}
// axis helpers: axis 0=rows, 1=cols; cell(a,l,p)
function PG(P,g,wk,seed){
const{W,H,rows,cols}=P,CL=[rows,cols],LCn=[H,W],LL=[W,H];
const dr=[new Uint8Array(H),new Uint8Array(W)];
if(seed<0){dr[0].fill(1);dr[1].fill(1)}else{dr[0][(seed/W)|0]=1;dr[1][seed%W]=1}
for(let more=true;more;){more=false;
for(let a=0;a<2;a++){const nL=LCn[a],L=LL[a];
for(let l=0;l<nL;l++){if(!dr[a][l])continue;dr[a][l]=0;
let unk=0;
for(let p=0;p<L;p++){const c=a?p*W+l:l*W+p;lb[p]=g[c];if(!lb[p])unk++}
if(!unk)continue;
wk.n++;
if(!SL(lb,L,CL[a][l],lo,null))return'bad';
for(let p=0;p<L;p++)if(lo[p]!==lb[p]){const c=a?p*W+l:l*W+p;g[c]=lo[p];dr[1-a][a?l:p]=1;more=true}}}}
for(let i=0;i<g.length;i++)if(!g[i])return'stuck';
return VF(P,g)?'solved':'bad'}
// BP weighted line DP
function lse(a,b){if(a<=NG/2)return b;if(b<=NG/2)return a;const m=a>b?a:b,d=a>b?b-a:a-b;return d<-20?m:m+Math.log1p(Math.exp(d))}
function LBP(u,v,L,cl,lo2){
const k=cl.length,W=L+1,W2=L+2;
for(let i=0;i<L;i++){pU[i+1]=pU[i]+u[i];pV[i+1]=pV[i]+v[i]}
for(let i=0;i<=L;i++)fW[i]=pV[i];
for(let j=1;j<=k;j++){fW[j*W]=NG;const n=cl[j-1];
for(let i=1;i<=L;i++){let bs=fW[j*W+i-1]+v[i-1];const s=i-n;
if(s>=0){const lf=j===1?fW[s]:s>=1?fW[(j-1)*W+s-1]+v[s-1]:NG;
if(lf>NG/2)bs=lse(bs,lf+pU[i]-pU[s])}
fW[j*W+i]=bs}}
const Z=fW[k*W+L];
if(Z<=NG/2)return NG;
for(let i=0;i<=L;i++)bW[k*W2+i]=pV[L]-pV[i];
for(let j=k-1;j>=0;j--){bW[j*W2+L]=NG;const n=cl[j];
for(let i=L-1;i>=0;i--){let bs=v[i]+bW[j*W2+i+1];const e=i+n;
if(e<=L){const rt=j===k-1?bW[k*W2+e]:e<L?v[e]+bW[(j+1)*W2+e+1]:NG;
if(rt>NG/2)bs=lse(bs,pU[e]-pU[i]+rt)}
bW[j*W2+i]=bs}}
for(let c=0;c<L;c++)w1[c]=0;
for(let j=0;j<k;j++){const n=cl[j];pW[0]=0;
for(let s=0;s+n<=L;s++){const e=s+n;
const lW=j===0?fW[s]:s>=1?fW[j*W+s-1]+v[s-1]:NG;
const rW=j===k-1?bW[k*W2+e]:e<L?v[e]+bW[(j+1)*W2+e+1]:NG;
const lw=lW>NG/2&&rW>NG/2?lW+pU[e]-pU[s]+rW-Z:NG;
pW[s+1]=pW[s]+(lw>NG/2?Math.exp(lw):0)}
for(let c=0;c<L;c++){const hi=Math.min(c,L-n),ls=Math.max(0,c-n+1);if(hi>=ls)w1[c]+=pW[hi+1]-pW[ls]}}
for(let c=0;c<L;c++){let p1=w1[c];p1=p1<1e-12?1e-12:p1>1-1e-12?1-1e-12:p1;lo2[c]=Math.log(p1/(1-p1))-(u[c]-v[c])}
return Z}
// CDCL + BP-guided branching. Returns {g,work} or null.
function CD(P,budget,bpI,bpR){
const{W,H,rows,cols}=P,N=W*H,CL=[rows,cols],LCn=[H,W],LL=[W,H];
const as=new Int8Array(N),lv=new Int32Array(N),rs=new Array(N).fill(null),ac=new Float64Array(N),ph=new Int8Array(N).fill(1);
const tr=[],tL=[];
let qh=0,cL=0,cf=0,lS=0,vI=1;
const dr=[new Uint8Array(H).fill(1),new Uint8Array(W).fill(1)];
const slk=(cl,L)=>L-cl.reduce((a,b)=>a+b,0)-Math.max(0,cl.length-1);
for(let y=0;y<H;y++)for(let x=0;x<W;x++)ac[y*W+x]=100/(1+slk(rows[y],W))+100/(1+slk(cols[x],H));
const lam=[new Float64Array(N),new Float64Array(N)],bl=new Float64Array(N);
const bU=new Float64Array(ML),bV=new Float64Array(ML),lL=new Float64Array(ML);
let nR=true,cSR=0;
function RBP(){
for(let it=0;it<bpI;it++){
for(let a=0;a<2;a++){const nL=LCn[a],L=LL[a];
for(let l=0;l<nL;l++){
for(let p=0;p<L;p++){const c=a?p*W+l:l*W+p;
if(as[c]===1){bU[p]=0;bV[p]=-40}else if(as[c]===2){bU[p]=-40;bV[p]=0}else{bU[p]=lam[1-a][c];bV[p]=0}}
lS+=3;
if(LBP(bU,bV,L,CL[a][l],lL)<=NG/2)return;
for(let p=0;p<L;p++){const c=a?p*W+l:l*W+p;if(as[c])continue;
const nv=lam[a][c]*0.6+lL[p]*0.4;lam[a][c]=nv>10?10:nv<-10?-10:nv}}}}
for(let c=0;c<N;c++){bl[c]=lam[0][c]+lam[1][c];if(!as[c]&&Math.abs(bl[c])>=1.5)ph[c]=bl[c]>0?1:2}
nR=false;cSR=0}
let cls=[],clL=[],wt=new Map();
const lV=cd=>{const c=cd>>1,v=(cd&1)+1;return as[c]===0?0:as[c]===v?1:-1};
function wA(lit,ci){let a=wt.get(lit);if(!a)wt.set(lit,a=[]);a.push(ci)}
function aC(lits,lbd){const ci=cls.length;cls.push(lits);clL.push(lbd);wA(lits[0],ci);if(lits.length>1)wA(lits[1],ci)}
function rC(){const nc=[],nl=[];
for(let i=0;i<cls.length;i++)if(clL[i]<=5||cls[i].length<=8){nc.push(cls[i]);nl.push(clL[i])}
cls=nc;clL=nl;wt=new Map();
for(let i=0;i<cls.length;i++){const cl=cls[i];let w=0;
for(let j=0;j<cl.length&&w<2;j++)if(lV(cl[j])!==-1){const t=cl[w];cl[w]=cl[j];cl[j]=t;w++}
wA(cl[0],i);if(cl.length>1)wA(cl[1],i)}
qh=0}
function enq(c,v,r){as[c]=v;ph[c]=v;lv[c]=cL;rs[c]=r;tr.push(c);dr[0][(c/W)|0]=1;dr[1][c%W]=1}
function bj(t){const tg=t===0?(tL[0]??0):tL[t];
while(tr.length>tg){const c=tr.pop();as[c]=0;rs[c]=null;dr[0][(c/W)|0]=1;dr[1][c%W]=1}
tL.length=t;cL=t;qh=Math.min(qh,tr.length)}
function pC(){
while(qh<tr.length){const cell=tr[qh],fl=cell*2+(as[cell]===1?1:0),ws=wt.get(fl);
if(ws){let i=0;
while(i<ws.length){const ci=ws[i],cl=cls[ci];
if(cl[0]===fl){cl[0]=cl[1];cl[1]=fl}
if(cl[1]!==fl){i++;continue}
if(lV(cl[0])===1){i++;continue}
let mv=false;
for(let j=2;j<cl.length;j++)if(lV(cl[j])!==-1){const t=cl[1];cl[1]=cl[j];cl[j]=t;wA(cl[1],ci);ws.splice(i,1);mv=true;break}
if(mv)continue;
if(lV(cl[0])===-1)return ci;
const r=[];for(let j=1;j<cl.length;j++)r.push(cl[j]^1);
enq(cl[0]>>1,(cl[0]&1)+1,r);i++}}
qh++}
return-1}
const RO=new Array(ML).fill(null),wLn=new Int8Array(ML),wO=new Int8Array(ML);
function mW(L,cl,wit){
if(wit.length<=2)return wit;
let cur=wit.slice();
for(let i=0;i<cur.length;i++){wLn.fill(0,0,L);
for(let j=0;j<cur.length;j++)if(j!==i)wLn[cur[j]]=lb[cur[j]];
lS++;
if(!SL(wLn,L,cl,wO,null)){cur.splice(i,1);i--}}
return cur}
function pL(){
for(let more=true;more;){more=false;
for(let a=0;a<2;a++){const nL=LCn[a],L=LL[a];
for(let l=0;l<nL;l++){if(!dr[a][l])continue;dr[a][l]=0;
for(let p=0;p<L;p++)lb[p]=as[a?p*W+l:l*W+p];
lS++;
RO.conflict=null;
for(let p=0;p<L;p++)RO[p]=null;
if(!SL(lb,L,CL[a][l],lo,RO)){const wit=mW(L,CL[a][l],RO.conflict);return wit.map(t=>(a?t*W+l:l*W+t)*2+lb[t]-1)}
for(let p=0;p<L;p++)if(lo[p]!==lb[p]){const c=a?p*W+l:l*W+p;enq(c,lo[p],(RO[p]??[]).map(t=>(a?t*W+l:l*W+t)*2+lb[t]-1));more=true}}}
const tb=tr.length,cc=pC();
if(cc>=0)return cls[cc].map(x=>x^1);
if(tr.length>tb)more=true}
return null}
const sn=new Uint8Array(N),lS2=new Int32Array(N+1);
let lSt=0;
function AN(cl){
let mx=0,hc=false;
for(const lit of cl){const l2=lv[lit>>1];if(l2>mx)mx=l2;if(l2>=cL)hc=true}
if(!hc)return{rt:true,bt:mx};
const ld=[0];let pC2=0,p=-1,idx=tr.length-1,lits=cl;const tch=[];
do{
for(const lit of lits){const c=lit>>1;
if(!sn[c]&&lv[c]>0){sn[c]=1;tch.push(c);ac[c]+=vI;if(lv[c]>=cL)pC2++;else ld.push(lit^1)}}
while(idx>=0&&!sn[tr[idx]])idx--;
if(idx<0)break;
p=tr[idx--];sn[p]=0;pC2--;lits=rs[p]??[]}
while(pC2>0);
ld[0]=p*2+(as[p]===1?1:0);
for(const c of tch)sn[c]=0;
if(ld.length>2){
const iS=new Set(ld.slice(1).map(x=>x>>1)),mm=new Map();
const rd=(c,d)=>{if(lv[c]===0)return true;if(iS.has(c))return true;if(mm.has(c))return mm.get(c);if(d>64)return false;
const r=rs[c];if(!r){mm.set(c,false);return false}
mm.set(c,false);
for(const lit of r)if(!rd(lit>>1,d+1)){mm.set(c,false);return false}
mm.set(c,true);return true};
const kp=[ld[0]];
for(let i=1;i<ld.length;i++){const c=ld[i]>>1;iS.delete(c);if(!rd(c,0))kp.push(ld[i]);iS.add(c)}
ld.length=0;ld.push(...kp)}
let bt=0;lSt++;let lbd=0;
for(let i=0;i<ld.length;i++){const l2=lv[ld[i]>>1];if(i>0)bt=Math.max(bt,l2);if(lS2[l2]!==lSt){lS2[l2]=lSt;lbd++}}
return{cl:ld,bt,uip:p,lbd}}
let cAR=0,lSum=0,lCnt=0;const rL=[];
const wU=()=>cf+lS;
for(;;){
const cnf=pL();
if(cnf){cf++;cSR++;
if(cL===0)return null;
const r=AN(cnf);
if(r.rt){bj(r.bt);dr[0].fill(1);dr[1].fill(1);continue}
lSum+=r.lbd;lCnt++;rL.push(r.lbd);if(rL.length>50)rL.shift();
bj(r.bt);
if(r.cl.length===1)enq(r.uip,(r.cl[0]&1)+1,[]);
else{aC(r.cl,r.lbd);const rr=[];for(let i=1;i<r.cl.length;i++)rr.push(r.cl[i]^1);enq(r.uip,(r.cl[0]&1)+1,rr)}
vI*=1.05;
if(vI>1e100){for(let i=0;i<N;i++)ac[i]*=1e-100;vI*=1e-100}
const sr=cf-cAR,rA=rL.reduce((a,b)=>a+b,0)/Math.max(1,rL.length),gA=lSum/Math.max(1,lCnt);
if((sr>=100&&rL.length>=50&&rA>1.25*gA)||sr>=3000){bj(0);nR=true;if(cls.length>12000)rC();cAR=cf}
if(wU()>budget)return null;
continue}
if(tr.length===N)return VF(P,as)?{g:as.slice(),work:wU()}:null;
if(nR||cSR>=bpR)RBP();
let best=-1,bS=-1;
for(let c=0;c<N;c++){if(as[c])continue;const s=Math.abs(bl[c])+0.001*(ac[c]/(1+ac[c]));if(s>bS){bS=s;best=c}}
tL[cL]=tr.length;cL++;
enq(best,Math.abs(bl[best])>0.3?(bl[best]>0?1:2):ph[best],null)}}
// probing-DFS backup
function PR(P,g,wk,bi,ord,tight,mT){
const{W,H}=P,N=g.length;
let prog=false,bC=-1,bS=-1,tr2=0;
const hN=c=>{const x=c%W,y=(c/W)|0;return(x>0&&g[c-1])||(x<W-1&&g[c+1])||(y>0&&g[c-W])||(y<H-1&&g[c+W])};
for(const c of ord){
if(tr2>=mT)break;
if(g[c])continue;
if(!hN(c)&&tight[c]>14)continue;
tr2++;
const tA=[],ct=[false,false],dc=[0,0];
for(let vi=0;vi<2;vi++){const t=g.slice();t[c]=vi+1;
const s=PG(P,t,wk,c);
if(s==='bad')ct[vi]=true;
tA.push(t);
if(s==='solved'){g.set(t);return'solved'}
let d=0;for(let i=0;i<N;i++)if(!g[i]&&t[i])d++;dc[vi]=d}
if(ct[0]&&ct[1])return'bad';
if(ct[0]||ct[1]){g.set(ct[0]?tA[1]:tA[0]);const s=PG(P,g,wk,-1);if(s==='solved')return'solved';if(s==='bad')return'bad';prog=true;continue}
let ag=0;
for(let i=0;i<N;i++)if(!g[i]&&tA[0][i]&&tA[0][i]===tA[1][i]){g[i]=tA[0][i];ag++}
if(ag>0){const s=PG(P,g,wk,-1);if(s==='solved')return'solved';if(s==='bad')return'bad';prog=true}
const sc=dc[0]*dc[1];
if(sc>bS){bS=sc;bC=c}
if(wk.n>wk.budget)return'none'}
bi.cell=bC;bi.score=bS;
return prog?'progress':'none'}
function DFS(P,budget,mT){
const{W,H,rows,cols}=P,N=W*H,wk={n:0,budget};
const g0=new Int8Array(N);PG(P,g0,{n:0},-1);
const prob=new Float64Array(N),tight=new Float64Array(N);
const slk=(cl,L)=>L-cl.reduce((a,b)=>a+b,0)-Math.max(0,cl.length-1);
{const lam=[new Float64Array(N),new Float64Array(N)],bU=new Float64Array(ML),bV=new Float64Array(ML),lL=new Float64Array(ML),CL=[rows,cols],LCn=[H,W],LL=[W,H];
for(let it=0;it<6;it++)for(let a=0;a<2;a++){const nL=LCn[a],L=LL[a];
for(let l=0;l<nL;l++){
for(let p=0;p<L;p++){const c=a?p*W+l:l*W+p;
if(g0[c]===1){bU[p]=0;bV[p]=-40}else if(g0[c]===2){bU[p]=-40;bV[p]=0}else{bU[p]=lam[1-a][c];bV[p]=0}}
if(LBP(bU,bV,L,CL[a][l],lL)<=NG/2)break;
for(let p=0;p<L;p++){const c=a?p*W+l:l*W+p;if(g0[c])continue;const nv=lam[a][c]*0.6+lL[p]*0.4;lam[a][c]=nv>10?10:nv<-10?-10:nv}}}
for(let c=0;c<N;c++)prob[c]=1/(1+Math.exp(-(lam[0][c]+lam[1][c])))*2}
for(let y=0;y<H;y++)for(let x=0;x<W;x++)tight[y*W+x]=slk(rows[y],W)+slk(cols[x],H);
const ord=[...Array(N).keys()].sort((a,b)=>tight[a]-tight[b]);
const dfs=(g,d)=>{
if(wk.n>budget)return null;
let s=PG(P,g,wk,-1);
if(s==='solved')return g;
if(s==='bad')return null;
const bi={};
for(;;){s=PR(P,g,wk,bi,ord,tight,mT);if(s==='solved')return g;if(s==='bad')return null;if(wk.n>budget)return null;if(s==='none')break}
let cell=bi.cell;
if(cell<0){let bs=-1;for(const c of ord){if(g[c])continue;const sc=-tight[c]*1000+Math.abs(prob[c]-1)*100;if(sc>bs){bs=sc;cell=c}}if(cell<0)return null}
const f=prob[cell]>=1?1:2;
for(const v of[f,3-f]){const t=g.slice();t[cell]=v;const r=dfs(t,d+1);if(r)return r;if(wk.n>budget)return null}
return null};
const r=dfs(new Int8Array(N),0);
return r?{g:r,work:wk.n}:null}
function FB(P){const g=new Int8Array(P.W*P.H);if(Math.max(P.W,P.H)<=120)PG(P,g,{n:0},-1);for(let i=0;i<g.length;i++)if(!g[i])g[i]=2;return g}
function parse(tx){const ls=tx.trim().split('\n');const[W,H]=ls[0].split(' ').map(Number);const cl=l=>l.trim()==='0'?[]:l.trim().split(' ').map(Number);return{W,H,rows:ls.slice(1,1+H).map(cl),cols:ls.slice(1+H,1+H+W).map(cl)}}
const ids=readdirSync(I).sort();
const pz=ids.map(id=>({id,P:parse(readFileSync(join(I,id,'puzzle.txt'),'utf8'))}));
pz.sort((a,b)=>a.P.W*a.P.H-b.P.W*b.P.H);
const wS2=(id,P,g)=>{const r=[];for(let y=0;y<P.H;y++){let s='';for(let x=0;x<P.W;x++)s+=g[y*P.W+x]===1?'#':'.';r.push(s)}mkdirSync(join(O,id),{recursive:true});writeFileSync(join(O,id,'solution.txt'),r.join('\n')+'\n')};
for(const{id,P}of pz)wS2(id,P,FB(P));
const POOL=550000;
let spent=0;
const res=new Map();
const att=(id,P,fn,b)=>{
if(res.has(id))return;
const left=POOL-spent;
if(left<5000)return;
b=Math.min(b,left);
if(b<5000)return;
const r=fn(P,b);spent+=r?r.work:b;
if(r){res.set(id,r.g);wS2(id,P,r.g)}};
for(const{id,P}of pz){if(Math.max(P.W,P.H)>120)continue;att(id,P,(p,b)=>CD(p,b,3,50),Math.max(P.W,P.H)>52?90000:140000)}
for(const{id,P}of pz){if(res.has(id)||Math.max(P.W,P.H)>120)continue;const ul=pz.filter(q=>!res.has(q.id)).length;att(id,P,(p,b)=>CD(p,b,6,15),Math.max(40000,Math.floor((POOL-spent)/Math.max(1,ul))))}
for(const{id,P}of pz){if(res.has(id)||Math.max(P.W,P.H)>120)continue;const ul=pz.filter(q=>!res.has(q.id)).length;att(id,P,(p,b)=>DFS(p,b,400),Math.max(30000,Math.floor((POOL-spent)/Math.max(1,ul))))}
