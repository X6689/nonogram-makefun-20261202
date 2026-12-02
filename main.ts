import { readdirSync, readFileSync, mkdirSync, writeFileSync } from 'node:fs';
const input=process.env.MAKEFUN_INPUT_DIR||'/input', output=process.env.MAKEFUN_OUTPUT_DIR||'/output';
function solve(W,H,C){
 const N=W*H,K=W+H,M=Math.max(W,H)+5,L=[];
 for(let l=0;l<K;l++){
  const m=l<H?W:H,v=Int32Array.from({length:m},(_,i)=>l<H?l*W+i:i*W+l-H);
  // State index counts the cells of the shortest allowed pattern. Extra white cells loop at the marked gaps.
  let steps=[],lo=[];
  for(let j=0;j<C[l].length;j++){
   if(j)steps.push(0);
   lo.push(steps.length);
   for(let k=0;k<C[l][j];k++)steps.push(1);
  }
  lo.push(steps.length);
  const s=steps.length, stride=s+2, gap=new Uint8Array(s+1),ones=new Uint8Array(s+1);
  for(const g of lo)gap[g]=1;
  ones.set(steps);
  L.push({v,m,s,stride,gap,ones});
 }
 const F=new Float64Array(M*M), B=new Float64Array(M*M), X=new Float64Array(M);
 const r=new Float64Array(N),c=new Float64Array(N);
 const diag=!!process.env.DIAG;
 function line(l,board,pending,trust=.65,weighted=true){
  const {v,m,s,stride,gap,ones}=L[l], src=l<H?c:r,dest=l<H?r:c;
  // Project a row/column factor. Compute zero probabilities exactly; clamp only finite messages.
  F.fill(0,0,(m+1)*stride);F[0]=1;
  B.fill(0,0,(m+1)*stride);B[m*stride+s]=1;
  for(let i=0;i<m;i++){
   const a=v[i],z=board[a], w=X[i]=weighted?Math.exp(Math.min(7,Math.max(-7,src[a]))):1;
   const o=i*stride,d=o+stride,low=Math.max(0,s-m+i),hi=Math.min(i,s);
   if(z!==2){
    for(let j=low;j<=hi;j++)if(gap[j])F[d+j]=F[o+j];
    for(let j=low;j<=hi && j<s;j++)if(!ones[j])F[d+j+1]+=F[o+j];
   }
   if(z!==1){for(let j=low;j<=hi && j<s;j++)if(ones[j])F[d+j+1]+=w*F[o+j]}
  }
  if(!F[m*stride+s])return false;
  for(let i=m-1;i>=0;i--){
   const a=v[i],z=board[a],w=X[i],o=i*stride,d=o+stride,low=Math.max(0,s-m+i),hi=Math.min(i,s);
   let zz=0,bb=0;
   for(let j=low;j<=hi;j++){
    const white=z===2?0:(gap[j]?B[d+j]:0)+(ones[j]||j===s?0:B[d+j+1]);
    const black=z===1||!ones[j]?0:B[d+j+1];
    B[o+j]=white+w*black;
    if(!z){zz+=F[o+j]*white;bb+=F[o+j]*black;}
   }
   if(!z){
    if(!bb||!zz){
     board[a]=bb?2:1;
     if(pending)pending[l<H?H+(a%W):a/W|0]=1;
    }else{
     const proposed=Math.min(16,Math.max(-16,Math.log(bb/zz)));
     dest[a]+=trust*(proposed-dest[a]);
    }
   }
  }
  return true;
 }
 const queue=new Uint8Array(K);
 function prop(board,l1,l2){
  if(l1===undefined)queue.fill(1);
  else {queue.fill(0);queue[l1]=queue[l2]=1;}
  let did;
  do{
   did=false;
   for(let l=0;l<K;l++)if(queue[l]){queue[l]=0;did=true;if(!line(l,board,queue,0,false))return false;}
  }while(did);
  return true;
 }
 let best=new Uint8Array(N),bestn=0,count=0;
 function bp(board,sweeps){
  for(let j=0;j<sweeps;j++){
   for(let l=0;l<K;l++){
    if(!line(l,board,null,.58,true))return false;
   }
  }
  return true;
 }
 let state=0x1abf0467;
 function rand(){state^=state<<13;state^=state>>>17;state^=state<<5;return(state>>>0)/4294967296;}
 let nodes=0;
 function branch(board,cap,depth=0,rev=0){
  if(++nodes>cap)return null;
  let total=0;
  if(!bp(board,depth?3:35))return null;
  let at=-1,measure=-1;
  for(let i=0;i<N;i++)if(!board[i]){
   total++;
   const p=Math.abs(r[i]+c[i]);
   const t=p+rev*rand()*.5;
   if(t>measure){at=i;measure=t;}
  }
  if(N-total>bestn){bestn=N-total;best=board.slice();}
  if(!total)return board;
  const i=at,q=board.slice();q[i]=r[i]+c[i]>0?2:1;
  if(prop(q,(i/W)|0,H+i%W)){
   let ans=branch(q,cap,depth+1,rev);if(ans)return ans;
  }
  if(nodes>=cap)return null;
  board[i]=3-q[i];
  if(!prop(board,(i/W)|0,H+i%W))return null;
  r.fill(0);c.fill(0);
  return branch(board,cap,depth+1,rev);
 }
 // Bit-parallel automaton support propagation; three limbs cover ordinary large puzzles.
 const board=new Uint8Array(N), trail=new Int32Array(N), todo=new Int32Array(K+5),inq=new Uint8Array(K),tr=new Int32Array(N);
 let t=0,qt=0,qh=0;
 const cellrow=Int16Array.from({length:N},(_,i)=>i/W|0),cellcol=Int16Array.from({length:N},(_,i)=>H+i%W);
 for(const l of L){
  l.g=[0,0,0];l.b=[0,0,0];l.e=[0,0,0];
  for(let i=0;i<=l.s;i++){
   const lane=i>>>5,bit=1<<(i&31);
   if(l.gap[i])l.g[lane]|=bit;
   if(i<l.s){if(l.ones[i])l.b[lane]|=bit;else l.e[lane]|=bit;}
  }
 }
 const ff=new Int32Array(M*3+6);
 function queue1(k){if(!inq[k]){inq[k]=1;todo[qt++]=k;if(qt===K+4)qt=0;}}
 function put(i,z){board[i]=z;tr[i]=t;trail[t++]=i;}
 function fast(k){
  const {v,m,s,g,b,e}=L[k];
  let x=1,y=0,z=0;
  for(let i=0;i<m;i++){
   let p=i*3;ff[p]=x;ff[p+1]=y;ff[p+2]=z;
   let v0=board[v[i]],u,vv,w;
   let wx=~(v0===2?-1:0), bx=~(v0===1?-1:0);
   u=x&((e[0]&wx)|(b[0]&bx));vv=y&((e[1]&wx)|(b[1]&bx));w=z&((e[2]&wx)|(b[2]&bx));
   x=(x&g[0]&wx)|(u<<1);y=(y&g[1]&wx)|(vv<<1)|(u>>>31);z=(z&g[2]&wx)|(w<<1)|(vv>>>31);
   if(!(x|y|z))return false;
  }
  let end=1<<(s&31),lane=s>>>5;
  if(!(end&(lane===0?x:lane===1?y:z)))return false;
  x=lane===0?end:0;y=lane===1?end:0;z=lane===2?end:0;
  for(let i=m-1;i>=0;i--){
   const at=v[i],q=board[at],p=3*i;
   const u=x>>>1|y<<31,vv=y>>>1|z<<31,w=z>>>1;
   const w0=x&g[0]|u&e[0],w1=y&g[1]|vv&e[1],w2=z&g[2]|w&e[2];
   const b0=u&b[0],b1=vv&b[1],b2=w&b[2];
   if(!q){
    const no=w0&ff[p]|w1&ff[p+1]|w2&ff[p+2],yes=b0&ff[p]|b1&ff[p+1]|b2&ff[p+2];
    if(!no||!yes){put(at,yes?2:1);queue1(k<H?cellcol[at]:cellrow[at]);}
   }
   const wm=q===2?0:-1,bm=q===1?0:-1;
   x=w0&wm|b0&bm;y=w1&wm|b1&bm;z=w2&wm|b2&bm;
  }
  return true;
 }
 function processQ(){
  while(qh!==qt){
   const k=todo[qh++];if(qh===K+4)qh=0;
   inq[k]=0;
   if(!fast(k)){inq.fill(0);qt=qh=0;return false;}
  }
  return true;
 }
 function unit(i,b){
  put(i,b);queue1(cellrow[i]);queue1(cellcol[i]);return processQ();
 }
 function undo(old){while(t>old)board[trail[--t]]=0;}
 const weights=new Float32Array(N);
 let nnode=0,nprobe=0,failBudget=0;
 function fastdfs(depth,cap,limit){
  if(++nnode>cap)return false;
  if(t===N)return true;
  let remaining=N-t;
  const old=t;
  let pick=-1,bestv=0,bestvalue=-1;
  let indices=[];
  for(let i=0;i<N;i++)if(!board[i]){
   const p=cellcol[i]-H, q=cellrow[i],j=Math.min(p,W-p-1,q,H-q-1);
   let adj=(p>0&&board[i-1]?1:0)+(p<W-1&&board[i+1]?1:0)+(q>0&&board[i-W]?1:0)+(q<H-1&&board[i+W]?1:0);
   let val=adj*3-j*.12+weights[i]*.55+rand()*.25;
   indices.push([val,i]);
  }
  indices.sort((a,b)=>b[0]-a[0]);
  let made=0,num=0;
  for(const [,i] of indices){
   if(board[i])continue;
   let orig=t;
   const ok1=unit(i,1),n1=t-orig, store=ok1?trail.slice(orig+1,t):null, bits=ok1?Uint8Array.from(store,a=>board[a]):null;undo(orig);
   nprobe++;
   if(!ok1){if(!unit(i,2))return false;made+=t-orig;continue;}
   const ok2=unit(i,2),n2=t-orig;nprobe++;
   if(!ok2){
    undo(orig);if(!unit(i,1))return false;made+=t-orig;continue;
   }
   // Assign anything implied under both values of this cell.
   let joint=[];
   for(let j=0;j<store.length;j++)if(board[store[j]]===bits[j])joint.push(j);
   undo(orig);
   for(const j of joint)if(!board[store[j]]){if(!unit(store[j],bits[j]))return false;}
   if(t>orig){made+=t-orig;continue;}
   let imp=Math.log2(n1+1)*Math.log2(n2+1), value=imp+Math.min(n1,n2)*.14;
   weights[i]=imp;
   if(value>bestvalue){bestvalue=value;pick=i;bestv=n1<n2?1:2;}
   if(++num>limit)break;
  }
  if(t>bestn){bestn=t;best=board.slice();}
  if(t===N)return true;
  if(made>=Math.min(10,remaining*.04)||pick<0||board[pick]){
   if(t>old)return fastdfs(depth,cap,limit);
   if(pick<0||board[pick]){for(let i=0;i<N;i++)if(!board[i]){pick=i;bestv=1;break;}}
  }
  const base=t, chosen=pick, val=bestv;
  if(unit(chosen,val)&&fastdfs(depth+1,cap,limit))return true;
  undo(base);if(nnode>=cap)return false;
  return unit(chosen,3-val)&&fastdfs(depth+1,cap,limit);
 }
 function runFast(){
  for(let l=0;l<K;l++)queue1(l);
  if(!processQ())return null;
  let ok=fastdfs(0,400,120);
  if(diag)console.error('fast',W,H,ok,nnode,nprobe,bestn,N);
  return ok?board:best;
 }

 if(M<96)return runFast();
 const base=new Uint8Array(N);
 if(!prop(base))return best;
 let ans=branch(base.slice(),Number(process.env.CAP)||120);
 if(diag)console.error(W,H,bestn,N,nodes);
 return ans||best;
}
for(const id of readdirSync(input).sort()){
 const lines=readFileSync(input+'/'+id+'/puzzle.txt','utf8').trimEnd().split(/\r?\n/);
 const [w,h]=lines.shift().trim().split(/\s+/).map(Number);
 const cl=lines.map(x=>x.trim().split(/\s+/).map(Number).filter(v=>v>0));
 const t=Date.now(), b=solve(w,h,cl);
 mkdirSync(output+'/'+id,{recursive:true});
 writeFileSync(output+'/'+id+'/solution.txt',Array.from({length:h},(_,y)=>Array.from(b.subarray(y*w,(y+1)*w),v=>v===2?'#':'.').join('')).join('\n')+'\n');
 if(process.env.DIAG)console.error(id,(Date.now()-t)/1000);
}
