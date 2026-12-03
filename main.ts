import fs from'node:fs';
const{MAKEFUN_INPUT_DIR:I='/input',MAKEFUN_OUTPUT_DIR:O='/output'}=process.env;
let W,H,RT,CT,G,dr,dc,budget,bel,rm,cm,field,nodes=0,trackConf=0,trackChg=0,totV,totA;const confSet=new Set();const chg=[];const stamp=new Int32Array(4900);let stampGen=0;
const mk=(cl,id)=>{const k=cl.length,off=[0];for(let j=0;j<k;j++)off.push(off[j]+cl[j]+1);const S=off[k]+1,ft=new Int16Array(S).fill(-1),et=new Int16Array(S).fill(-1);
let fm=0n,es=0n,ea=0n;
for(let j=0;j<k;j++)for(let r=0;r<=cl[j];r++){const s=off[j]+r,b=1n<<BigInt(s);if(r<cl[j]){ft[s]=s+1;fm|=b}if(r==0){et[s]=s;es|=b}else if(r==cl[j]){et[s]=off[j+1];ea|=b}}
et[S-1]=S-1;es|=1n<<BigInt(S-1);const ac=new Uint8Array(S);ac[S-1]=1;if(k)ac[off[k-1]+cl[k-1]]=1;const acB=(1n<<BigInt(S-1))|(k?1n<<BigInt(off[k-1]+cl[k-1]):0n);const pe=Array.from({length:S},()=>[]),pf=Array.from({length:S},()=>[]);for(let s=0;s<S;s++){if(et[s]>=0)pe[et[s]].push(s);if(ft[s]>=0)pf[ft[s]].push(s)}return{S,ft,et,ac,cl,pe,pf,id,fm,es,ea,acB}};
const ln=new Int8Array(80),F=new Int32Array(81*130),B=new Int32Array(81*130),FS=Array.from({length:81},()=>[]);let gen=0,cache=new Map();
const fwB=new Array(81),bwB=new Array(81);
const ls=(L,n)=>{budget--;
const key=L.id+ln.subarray(0,n).join('');
const hit=cache.get(key);
if(hit!==undefined){if(hit<0)return-1;for(let i=0;i<hit.length;i++){const e=hit[i];ln[e>>1]=(e&1)+1}return 0}
const fm=L.fm,es=L.es,ea=L.ea;
let cur=1n;fwB[0]=cur;
for(let p=0;p<n;p++){const v=ln[p];let nx=0n;
if(v!=1)nx|=(cur&es)|((cur&ea)<<1n);
if(v!=2)nx|=(cur&fm)<<1n;
cur=nx;fwB[p+1]=cur;if(!cur){cache.set(key,-1);return-1}}
if(!(cur&L.acB)){cache.set(key,-1);return-1}
let bk=L.acB&cur;bwB[n]=bk;
for(let p=n-1;p>=0;p--){const v=ln[p];let pr=0n;
if(v!=1)pr|=(bk&es)|((bk>>1n)&ea);
if(v!=2)pr|=(bk>>1n)&fm;
bk=pr&fwB[p];bwB[p]=bk;if(!bk){cache.set(key,-1);return-1}}
const ch=[];for(let p=0;p<n;p++){if(ln[p])continue;const f=fwB[p],b=bwB[p+1];
const cf=(f&fm&(b>>1n))!=0n,ce=((f&es&b)|((f&ea)&(b>>1n)))!=0n;
if(!cf&&!ce){cache.set(key,-1);return-1}if(cf!=ce){ln[p]=cf?1:2;ch.push(p*2+ln[p]-1)}}
if(cache.size>300000)cache.clear();cache.set(key,ch);return 0};
const prop=()=>{for(;;){let any=0;
for(let y=0;y<H;y++)if(dr[y]){dr[y]=0;any=1;for(let x=0;x<W;x++)ln[x]=G[y*W+x];if(ls(RT[y],W)<0){if(trackConf)for(let x=0;x<W;x++){const c=y*W+x;if(fixes.has(c))confSet.add(c)}return 0}for(let x=0;x<W;x++)if(ln[x]!=G[y*W+x]){G[y*W+x]=ln[x];dc[x]=1;totV[y]=0;totV[H+x]=0;if(trackChg)chg.push(y*W+x)}}
for(let x=0;x<W;x++)if(dc[x]){dc[x]=0;any=1;for(let y=0;y<H;y++)ln[y]=G[y*W+x];if(ls(CT[x],H)<0){if(trackConf)for(let y=0;y<H;y++){const c=y*W+x;if(fixes.has(c))confSet.add(c)}return 0}for(let y=0;y<H;y++)if(ln[y]!=G[y*W+x]){G[y*W+x]=ln[y];dr[y]=1;totV[y]=0;totV[H+x]=0;if(trackChg)chg.push(y*W+x)}}
if(!any)return 1}};
const unk=()=>{let n=0;for(let i=0;i<G.length;i++)if(!G[i])n++;return n};
const ab=i=>Math.abs(bel[i]-.5);
const rst=(s,sd,sc)=>{G.set(s);dr.set(sd);dc.set(sc)};
const ff=new Float64Array(81*130),fb=new Float64Array(81*130),wf=new Float64Array(80),we=new Float64Array(80);
const fS2=new Int16Array(81*200),fN2=new Int16Array(81);
const bpLine=(L,base,stride,n,om,mm,damp)=>{budget-=12;const S=L.S,ft=L.ft,et=L.et,ac=L.ac;gen++;const g=gen;
for(let p=0;p<n;p++){const idx=base+p*stride,g0=G[idx];if(g0==1){wf[p]=1;we[p]=0}else if(g0==2){wf[p]=0;we[p]=1}else{const ef=Math.exp(field[idx]);wf[p]=om[idx]*ef;we[p]=(1-om[idx])/ef}}
fN2[0]=1;fS2[0]=0;F[0]=g;ff[0]=1;
for(let p=0;p<n;p++){let cnt=0;const bs=(p+1)*S,src=p*S,fb=(p+1)*200,fs=p*200;let mx=0;
for(let i=0;i<fN2[p];i++){const s=fS2[fs+i],c=ff[src+s];
if(we[p]>0){const t=et[s];if(t>=0){const ix=bs+t;if(F[ix]!=g){F[ix]=g;ff[ix]=0;fS2[fb+cnt++]=t}ff[ix]+=c*we[p]}}
if(wf[p]>0){const t=ft[s];if(t>=0){const ix=bs+t;if(F[ix]!=g){F[ix]=g;ff[ix]=0;fS2[fb+cnt++]=t}ff[ix]+=c*wf[p]}}}
fN2[p+1]=cnt;
for(let i=0;i<cnt;i++){const v=ff[bs+fS2[fb+i]];if(v>mx)mx=v}
if(mx>0)for(let i=0;i<cnt;i++)ff[bs+fS2[fb+i]]/=mx;
if(!cnt)return}
const nb=n*S;
for(let s=0;s<S;s++)if(ac[s]&&F[nb+s]==g){B[nb+s]=g;fb[nb+s]=1}
for(let p=n-1;p>=0;p--){const bs=(p+1)*S,src=p*S,fs=p*200;let mx=0;
for(let i=0;i<fN2[p];i++){const s=fS2[fs+i];let c=0;
if(we[p]>0){const t=et[s];if(t>=0&&B[bs+t]==g)c+=fb[bs+t]*we[p]}
if(wf[p]>0){const t=ft[s];if(t>=0&&B[bs+t]==g)c+=fb[bs+t]*wf[p]}
if(c){B[src+s]=g;fb[src+s]=c;if(c>mx)mx=c}}
if(mx>0)for(let i=0;i<fN2[p];i++){const s=fS2[fs+i];if(B[src+s]==g)fb[src+s]/=mx}}
for(let p=0;p<n;p++){const idx=base+p*stride;if(G[idx])continue;let nf=0,ne=0;const bs=(p+1)*S,src=p*S,fs=p*200;
for(let i=0;i<fN2[p];i++){const s=fS2[fs+i],c=ff[src+s];
if(ft[s]>=0&&B[bs+ft[s]]==g)nf+=c*fb[bs+ft[s]];
if(et[s]>=0&&B[bs+et[s]]==g)ne+=c*fb[bs+et[s]]}
if(nf+ne>0)mm[idx]=(1-damp)*mm[idx]+damp*(nf/(nf+ne))}};
const updBel=()=>{for(let i=0;i<G.length;i++){if(G[i]==1)bel[i]=1;else if(G[i]==2)bel[i]=0;else{const a=rm[i]*cm[i],b=(1-rm[i])*(1-cm[i]);bel[i]=a+b>0?a/(a+b):.5}}};
const bp=(iters,damp,reinf)=>{for(let it=0;it<iters;it++){for(let y=0;y<H;y++)bpLine(RT[y],y*W,1,W,cm,rm,damp);for(let x=0;x<W;x++)bpLine(CT[x],x,W,H,rm,cm,damp);
if(reinf>0){updBel();for(let i=0;i<G.length;i++)if(!G[i]){let f=field[i]+reinf*(2*bel[i]-1);field[i]=f>3?3:f<-3?-3:f}}}updBel()};
let fixes,base,batches;
const rebuild=()=>{G.set(base);dr.fill(1);dc.fill(1);for(const[c,fv]of fixes)G[c]=fv[0];return prop()};
const loadBatches=k=>{fixes=new Map();for(let b=0;b<k;b++)for(const[c,v,p]of batches[b])fixes.set(c,[v,p])};
const bisectRepair=()=>{for(let round=0;round<24;round++){loadBatches(batches.length);if(rebuild())return unk()?1:2;
let lo=0,hi=batches.length;while(lo<hi){const mid=(lo+hi)>>1;loadBatches(mid+1);if(rebuild())lo=mid+1;else hi=mid}
const bad=batches[lo];batches=batches.slice(0,lo);loadBatches(lo);if(!rebuild())continue;if(!unk())return 2;
if(bad&&bad.length){let fc=bad[0][0],fp=1e9,fv=bad[0][1];for(const[c,v,p]of bad)if(p<fp){fp=p;fc=c;fv=v}
if(!G[fc]){const nv=3-fv;fixes.set(fc,[nv,fp]);batches.push([[fc,nv,fp]]);if(rebuild())return unk()?1:2;continue}}
return 1}return 0};
const restoreConsistent=()=>{
loadBatches(batches.length);
if(rebuild())return unk()?1:2;
const br=bisectRepair();
if(br)return br;
G.set(base);fixes=new Map();batches=[];dr.fill(1);dc.fill(1);
return prop()?1:0};
const decimate=(damp,batch0,noise,reinf,rng,fresh,thr=.49)=>{batch0=Math.min(batch0,96);if(!prop())return 0;if(!unk())return 1;if(fresh){base=G.slice();fixes=new Map();batches=[]}
bp(10,damp,reinf);let batch=batch0,guard=0,lastU=unk(),stall=0;
while(unk()>0&&guard++<1200&&budget>0){const u=unk();if(u==lastU){if(++stall>=16)break}else{stall=0;lastU=u}
const cells=[];for(let i=0;i<G.length;i++)if(!G[i])cells.push(i);
const sc=new Float64Array(G.length);for(const i of cells)sc[i]=ab(i)+rng()*noise;cells.sort((a,b)=>sc[b]-sc[a]);
let take=0;while(take<cells.length&&take<batch&&ab(cells[take])>thr)take++;if(!take)take=1;
const save=G.slice(),sdr=dr.slice(),sdc=dc.slice(),bcells=[];
for(let j=0;j<take;j++){const c=cells[j],v=bel[c]>=.5?1:2;G[c]=v;dr[c/W|0]=1;dc[c%W]=1;bcells.push(c);fixes.set(c,[v,ab(c)])}
const ok=prop();if(ok&&!unk())return 1;
if(ok)batches.push(bcells.map(c=>[c,fixes.get(c)[0],fixes.get(c)[1]]));
if(!ok){rst(save,sdr,sdc);for(const c of bcells)fixes.delete(c);
if(take<=1){const c=cells[0],v=bel[c]>=.5?2:1;G[c]=v;dr[c/W|0]=1;dc[c%W]=1;fixes.set(c,[v,ab(c)]);batches.push([[c,v,ab(c)]]);
if(prop()){if(!unk())return 1}else{const br=restoreConsistent();if(br==2)return 1;if(!br)return 0;bp(10,damp,reinf)}
batch=Math.max(1,batch0/4|0)}else{batch=Math.max(1,batch/2|0);continue}}
bp(3,damp,reinf);batch=Math.min(batch0,batch*2);if(unk()<=320)break}
return !unk()};

const dpC=(L,base,stride,n)=>{budget-=6;gen++;const S=L.S,ft=L.ft,et=L.et,ac=L.ac,g=gen;
fN2[0]=1;fS2[0]=0;F[0]=g;ff[0]=1;
for(let p=0;p<n;p++){const v=G[base+p*stride];let cnt=0;const bs=(p+1)*S,src=p*S,fb=(p+1)*200,fs=p*200;
for(let i=0;i<fN2[p];i++){const s=fS2[fs+i],c=ff[src+s];
if(v!=1){const t=et[s];if(t>=0){const ix=bs+t;if(F[ix]!=g){F[ix]=g;ff[ix]=c;fS2[fb+cnt++]=t}else{const nv=ff[ix]+c;ff[ix]=nv>1e15?1e15:nv}}}
if(v!=2){const t=ft[s];if(t>=0){const ix=bs+t;if(F[ix]!=g){F[ix]=g;ff[ix]=c;fS2[fb+cnt++]=t}else{const nv=ff[ix]+c;ff[ix]=nv>1e15?1e15:nv}}}}
fN2[p+1]=cnt;if(!cnt)return 0}
let tot=0;const nb=n*S;
for(let s=0;s<S;s++)if(ac[s]&&F[nb+s]==g){B[nb+s]=g;fb[nb+s]=1;tot+=ff[nb+s]}
if(!tot)return 0;
for(let p=n-1;p>=0;p--){const v=G[base+p*stride],bs=(p+1)*S,src=p*S,fs=p*200;
for(let i=0;i<fN2[p];i++){const s=fS2[fs+i];let c=0;
if(v!=1){const t=et[s];if(t>=0&&B[bs+t]==g)c+=fb[bs+t]}
if(v!=2){const t=ft[s];if(t>=0&&B[bs+t]==g)c+=fb[bs+t]}
if(c){B[src+s]=g;fb[src+s]=c>1e15?1e15:c}}}
return tot};
const enumPl=(L,base,stride,n,cap)=>{const S=L.S,ft=L.ft,et=L.et,g=gen,out=[],cur=new Int8Array(n);
const rec=(p,s,score)=>{if(out.length>=cap)return;
if(p==n){out.push([score,cur.slice()]);return}
const idx=base+p*stride,v=G[idx],bs=(p+1)*S;
const f1=v!=2&&ft[s]>=0&&B[bs+ft[s]]==g,e1=v!=1&&et[s]>=0&&B[bs+et[s]]==g;
const sf=Math.log(Math.max(bel[idx],1e-9)),se=Math.log(Math.max(1-bel[idx],1e-9));
if(f1&&(!e1||sf>=se)){cur[p]=1;rec(p+1,ft[s],score+sf)}
if(e1){cur[p]=2;rec(p+1,et[s],score+se)}
if(f1&&e1&&sf<se){cur[p]=1;rec(p+1,ft[s],score+sf)}};
rec(0,0,0);out.sort((a,b)=>b[0]-a[0]);return out};
const plBranch=()=>{
let bi=-1,bt=Infinity;
for(let y=0;y<H;y++){let u=0;for(let x=0;x<W;x++)if(!G[y*W+x])u++;if(!u)continue;if(!totV[y]){totA[y]=dpC(RT[y],y*W,1,W);totV[y]=1}if(totA[y]<bt){bt=totA[y];bi=y}}
for(let x=0;x<W;x++){let u=0;for(let y=0;y<H;y++)if(!G[y*W+x])u++;if(!u)continue;if(!totV[H+x]){totA[H+x]=dpC(CT[x],x,W,H);totV[H+x]=1}if(totA[H+x]<bt){bt=totA[H+x];bi=H+x}}
if(bi<0||bt>6000||!bt)return-1;
const isR=bi<H,L=isR?RT[bi]:CT[bi-H],base=isR?bi*W:bi-H,stride=isR?1:W,n=isR?W:H;
const tot=dpC(L,base,stride,n);
if(!tot||tot>6000)return-1;
const pls=enumPl(L,base,stride,n,6000);
const save=G.slice(),sdr=dr.slice(),sdc=dc.slice(),stv=totV.slice();
for(const[,pl]of pls){rst(save,sdr,sdc);totV.set(stv);
for(let p=0;p<n;p++){const idx=base+p*stride;G[idx]=pl[p];dr[idx/W|0]=1;dc[idx%W]=1}
if(dfs())return 1;
if(budget<=0){rst(save,sdr,sdc);totV.set(stv);return 0}}
rst(save,sdr,sdc);totV.set(stv);return 0};
const dfs=()=>{if(budget<=0)return 0;if(!prop())return 0;if(!unk())return 1;
nodes++;if(nodes%150==0)bp(4,.5,0);
if(unk()<=2600){const pb=plBranch();if(pb>=0)return pb}
const cells=[];for(let i=0;i<G.length;i++)if(!G[i])cells.push(i);
cells.sort((a,b)=>ab(b)-ab(a));
const save=G.slice(),sdr=dr.slice(),sdc=dc.slice();let best=-1,bs=-1;
for(let ci=0;ci<cells.length&&ci<48;ci++){const i=cells[ci];if(G[i])continue;const x=i%W,y=i/W|0,ded=[];
for(const v of[1,2]){rst(save,sdr,sdc);G[i]=v;dr[y]=1;dc[x]=1;chg.length=0;trackChg=1;const ok=prop();trackChg=0;if(ok&&!unk())return 1;ded.push(ok?chg.map(c=>c*2+G[c]-1):null)}
rst(save,sdr,sdc);
if(!ded[0]&&!ded[1])return 0;
if(!ded[0]||!ded[1]){G[i]=ded[0]?1:2;dr[y]=1;dc[x]=1;if(dfs())return 1;rst(save,sdr,sdc);return 0}
const sc=(ded[0].length+1)*(ded[1].length+1)+ab(i);if(sc>bs){bs=sc;best=i}
stampGen++;for(const e of ded[1])stamp[e>>1]=stampGen*2+(e&1);let inter=0;for(const e of ded[0]){const c=e>>1;if(stamp[c]==stampGen*2+(e&1)&&!G[c]){G[c]=(e&1)+1;dr[c/W|0]=1;dc[c%W]=1;inter=1}}
if(inter){if(dfs())return 1;rst(save,sdr,sdc);return 0}}
const i=best>=0?best:cells[0],x=i%W,y=i/W|0,v1=bel[i]>=.5?1:2;
for(const v of[v1,3-v1]){G[i]=v;dr[y]=1;dc[x]=1;if(dfs())return 1;rst(save,sdr,sdc)}
return 0};
const mulberry=s=>()=>{s=s+0x6D2B79F5|0;let t=Math.imul(s^s>>>15,1|s);t=t+Math.imul(t^t>>>7,61|t)^t;return((t^t>>>14)>>>0)/4294967296};
const ATT=[[.5,256,0,0],[.7,128,.005,0],[.5,192,.005,.12],[.4,64,.01,0],[.5,128,.01,.25],[.6,256,.02,.06],[.5,64,.005,.35],[.45,96,.04,.1]];
const solvePuzzle=(total,seedOff)=>{let seed=(W*131+H*17)>>>0;for(const L of[...RT,...CT])for(const c of L.cl)seed=(Math.imul(seed,31)+c)>>>0;
let used=0;
for(let a=0;a<8;a++){const att=ATT[(a+seedOff)%8],attBudget=a==7?total-used:Math.floor((total-used)*(a==0?.55:.5));let attLeft=attBudget;
G=new Int8Array(W*H);dr=new Uint8Array(H).fill(1);dc=new Uint8Array(W).fill(1);totV=new Uint8Array(H+W);totA=new Float64Array(H+W);bel=new Float64Array(W*H).fill(.5);rm=new Float64Array(W*H).fill(.5);cm=new Float64Array(W*H).fill(.5);field=new Float64Array(W*H);nodes=0;confSet.clear();
const rng=mulberry((seed^Math.imul(a+seedOff+1,2654435761))>>>0);
if(a%2==1&&attLeft>0&&W*H>3000){const db0=Math.floor(attLeft*.85);budget=db0;prop();bp(10,att[0],att[3]);const dfsOk2=dfs();attLeft-=db0-Math.max(0,budget);if(dfsOk2)return[1,used+attBudget-attLeft];G=new Int8Array(W*H);dr=new Uint8Array(H).fill(1);dc=new Uint8Array(W).fill(1);bel.fill(.5);rm.fill(.5);cm.fill(.5);field.fill(0);nodes=0;confSet.clear();if(attLeft<=0){used+=attBudget-attLeft;continue}}
budget=Math.floor(attLeft*.6);const decOk=decimate(att[0],att[1],att[2],att[3],rng,1,[.3,.49,.3,.49,.35,.3,.49,.4][(a+seedOff)%8]);attLeft-=Math.floor(attLeft*.6)-Math.max(0,budget);
if(decOk)return[1,used+attBudget-attLeft];
for(let repair=0;repair<40&&attLeft>0;repair++){
const rc=restoreConsistent();if(rc==2)return[1,used+attBudget-attLeft];if(!rc)break;
budget=Math.max(20000,Math.floor(attLeft*.3));const db=budget;
confSet.clear();trackConf=1;const dfsOk=dfs();trackConf=0;attLeft-=db-Math.max(0,budget);
if(dfsOk)return[1,used+attBudget-attLeft];
if(attLeft<=0)break;
let suspects=[...confSet].filter(c=>fixes.has(c));
if(!suspects.length)suspects=[...fixes.entries()].filter(([c])=>G[c]).map(([c])=>c);
if(!suspects.length)break;
suspects.sort((x,y)=>fixes.get(x)[1]-fixes.get(y)[1]);
const flipC=suspects[0],flipV=3-fixes.get(flipC)[0];
for(const c of suspects.slice(0,5))fixes.delete(c);
if(rebuild()){if(!unk())return[1,used+attBudget-attLeft]}
else{const br=bisectRepair();if(br==2)return[1,used+attBudget-attLeft];if(!br)break}
if(!G[flipC]){fixes.set(flipC,[flipV,0]);batches.push([[flipC,flipV,0]]);G[flipC]=flipV;dr[flipC/W|0]=1;dc[flipC%W]=1;
if(prop()){if(!unk())return[1,used+attBudget-attLeft]}
else{const br=bisectRepair();if(br==2)return[1,used+attBudget-attLeft];if(!br)break}}
budget=Math.max(20000,Math.floor(attLeft*.3));const db2=budget;
const dOk=decimate(att[0],att[1],att[2],att[3],rng,0,[.3,.49,.3,.49,.35,.3,.49,.4][(a+seedOff)%8]);attLeft-=db2-Math.max(0,budget);
if(dOk)return[1,used+attBudget-attLeft]}
used+=attBudget-attLeft;if(used>=total)break}
return[0,used]};
const puzzles=fs.readdirSync(I).sort().map(id=>{const tx=fs.readFileSync(I+'/'+id+'/puzzle.txt','utf8').trim().split('\n');const[w,h]=tx[0].split(' ').map(Number);return{id,tx,w,h}});
puzzles.sort((a,b)=>a.w*a.h-b.w*b.h);
let glob=4000000;const results=new Map();
const runPuzzle=(pz,total,seedOff)=>{W=pz.w;H=pz.h;const cl=l=>l.trim()=='0'?[]:l.trim().split(/\s+/).map(Number);
RT=pz.tx.slice(1,1+H).map((l,y)=>mk(cl(l),'r'+y));CT=pz.tx.slice(1+H,1+H+W).map((l,x)=>mk(cl(l),'c'+x));cache=new Map();
const[ok,usedActual]=solvePuzzle(total,seedOff);results.set(pz.id,{ok,G:G.slice(),W,H});return usedActual};
for(let pi=0;pi<puzzles.length;pi++){const pz=puzzles[pi];let reserve=0;for(let q=pi+1;q<puzzles.length;q++)reserve+=puzzles[q].w*puzzles[q].h*150;
const total=Math.min(pz.w*pz.h*500,Math.max(pz.w*pz.h*150,glob-reserve));glob-=runPuzzle(pz,total,0)}
for(let round=0;round<4&&glob>0;round++){const unsolved=puzzles.filter(pz=>!results.get(pz.id).ok);if(!unsolved.length)break;
const share=Math.floor(glob/unsolved.length);if(share<=0)break;
for(const pz of unsolved){if(glob<=0)break;glob-=runPuzzle(pz,Math.min(share,glob),8+round*5)}}
for(const pz of puzzles){const r=results.get(pz.id);fs.mkdirSync(O+'/'+pz.id,{recursive:true});let out='';for(let y=0;y<r.H;y++){for(let x=0;x<r.W;x++)out+=r.G[y*r.W+x]==1?'#':'.';out+='\n'}
fs.writeFileSync(O+'/'+pz.id+'/solution.txt',out)}
