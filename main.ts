import{mkdirSync,readdirSync,readFileSync,writeFileSync}from'node:fs';
const I=process.env.MAKEFUN_INPUT_DIR??'/input',O=process.env.MAKEFUN_OUTPUT_DIR??'/output',fl=Math.floor,T=Math.trunc;
const E=c=>({e:c}),isE=v=>v&&typeof v=='object'&&v.e!==undefined;
const DIV=E('#DIV/0!'),VAL=E('#VALUE!'),REF=E('#REF!'),NAM=E('#NAME?'),NA=E('#N/A'),NUM=E('#NUM!'),CIR=E('#CIRC!');
const fin=x=>{if(!isFinite(x))throw NUM;return x};
function dfc(y,m,d){y-=m<=2?1:0;const e=fl(y/400),o=y-e*400;return e*146097+o*365+fl(o/4)-fl(o/100)+fl((153*((m+9)%12)+2)/5)+d-719469}
function cfd(z){z+=719468;const e=fl(z/146097),o=z-e*146097,n=fl((o-fl(o/1460)+fl(o/36524)-fl(o/146096))/365),y=n+e*400,d=o-(365*n+fl(n/4)-fl(n/100)),p=fl((5*d+2)/153),r=d-fl((153*p+2)/5)+1,m=p<10?p+3:p-9;return[y+(m<=2?1:0),m,r]}
const ds=(y,m,d)=>{const t=y*12+m-1,a=fl(t/12),b=t-a*12+1,g=dfc(a,b,1)+d-1;return g+25568+(g>=-25508?1:0)};
function N(v){if(typeof v=='number')return v;if(typeof v=='boolean')return+v;if(v===null)return 0;let s=v.trim(),p=1;if(s.endsWith('%')){s=s.slice(0,-1);p=100}const n=+s;if(!s||n!==n)throw VAL;return n/p}
function S(v){if(typeof v=='string')return v;if(v===null)return'';if(typeof v=='boolean')return v?'TRUE':'FALSE';return''+(+v.toPrecision(15))}
function J(v){if(typeof v=='boolean')return v;if(typeof v=='number')return v!==0;if(v===null)return false;return{true:true,false:false}[v.toLowerCase()]??(()=>{throw VAL})()}
const R={number:0,string:1,boolean:2};
function cv(a,b){const x=typeof a,y=typeof b;if(x!==y)return R[x]-R[y];if(x==='number')return a-b;if(x==='string'){const u=a.toLowerCase(),v=b.toLowerCase();return u<v?-1:u>v?1:0}return+a-+b}
function cp(o,a,b){if(a===null)a=z(b);if(b===null)b=z(a);const c=cv(a,b);return o==='='?c===0:o==='<>'?c!==0:o==='<'?c<0:o==='>'?c>0:o==='<='?c<=0:c>=0}
const z=v=>typeof v==='number'?0:typeof v==='string'?'':false;
const TOK=/\s*(?:(\d+(?:\.\d+)?)|("(?:[^"]|"")*")|(\$?[A-Z]\$?\d+(?::\$?[A-Z]\$?\d+)?)|([A-Za-z]+)|(<>|<=|>=|[-+*/^&=<>%(),]))/y;
const at=s=>[s.charCodeAt(0)-64,+s.slice(1)];
function parse(src){const ts=[];let m;TOK.lastIndex=0;while(TOK.lastIndex<src.length&&(m=TOK.exec(src)))ts.push(m);let i=0;const op=v=>ts[i]&&ts[i][5]===v;const bin=(nx,ops)=>()=>{let a=nx();while(ts[i]&&ops.includes(ts[i][5]))a=[7,ts[i++][5],a,nx()];return a};
const prim=()=>{const t=ts[i++];if(!t)throw VAL;if(t[1])return[0,+t[1]];if(t[2])return[0,t[2].slice(1,-1).replaceAll('""','"')];if(t[3]){const[p,q=p]=t[3].replaceAll('$','').split(':').map(at),r={c1:Math.min(p[0],q[0]),r1:Math.min(p[1],q[1]),c2:Math.max(p[0],q[0]),r2:Math.max(p[1],q[1])};return[3,r,p===q]}if(t[4]){const w=t[4].toUpperCase(),a=[];if(!op('('))return w==='TRUE'?[0,true]:w==='FALSE'?[0,false]:[1,NAM];for(i++;!op(')');op(',')&&i++)a.push(cmp());i++;return[6,w,a]}const e=cmp();i++;return[2,0,e]};
const un=()=>op('-')||op('+')?[5,ts[i++][5],un()]:prim();
const pct=()=>{let a=un();for(;op('%');i++)a=[4,0,a];return a};
const cmp=bin(bin(bin(bin(bin(pct,['^']),['*','/']),['+','-']),['&']),['=','<>','<','>','<=','>=']);
return cmp()}
function workbook(text){const cells=new Map(),order=[];
const get=(c,r)=>{const x=cells.get(r*32+c);if(!x)return null;if(x.busy)throw CIR;if(!('v' in x)){x.busy=1;try{x.v=ev(x.ast)}catch(e){x.v=e}x.busy=0}const v=x.v;if(isE(v))throw v;return v};
const rect=n=>n[0]===3?n[1]:null;
const all=q=>{const o=[];for(let r=q.r1;r<=q.r2;r++)for(let c=q.c1;c<=q.c2;c++){let v;try{v=get(c,r)}catch(e){v=e}o.push(v)}return o};
const sum=x=>x.reduce((s,y)=>s+y,0);
const nums=a=>{const o=[];for(const n of a){if(n[0]===3){for(const v of all(n[1])){if(isE(v))throw v;if(typeof v==='number')o.push(v)}}else o.push(N(ev(n)))}return o};
const look=(v,l,t)=>{let f=-1;for(let k=0;k<l.length;k++){const x=l[k];if(x===null||isE(x)||typeof x!==typeof v)continue;const c=cv(v,x);if(!t){if(!c)return k}else if(t>0?c<0:c>0)break;else f=k}return f};
const Z=n=>T(N(ev(n)));
const part=(a,k)=>{if(a.length!==1)throw VAL;const s=fl(N(ev(a[0])));if(s<61||s>2958465)throw NUM;return cfd(s-25569)[k]};
const side=(a,l)=>{if(a.length<1||a.length>2)throw VAL;let n=1;if(a.length===2)n=Z(a[1]);if(n<0)throw VAL;const t=S(ev(a[0]));return l?t.slice(0,n):n===0?'':t.slice(-n)};
const ext=(a,h)=>{const x=nums(a);return x.length?x.reduce((m,y)=>h?y>m?y:m:y<m?y:m):0};
const each=(n,fn)=>{if(n[0]===3){for(const v of all(n[1]))fn(v)}else fn(ev(n))};
const F={
SUM:a=>fin(sum(nums(a))),
AVERAGE:a=>{const x=nums(a);if(!x.length)throw DIV;return fin(sum(x)/x.length)},
MIN:a=>ext(a,0),MAX:a=>ext(a,1),
COUNT:a=>{let c=0;for(const n of a){if(n[0]===3){for(const v of all(n[1]))if(typeof v==='number')c++}else{let v;try{v=ev(n)}catch(e){continue}if(typeof v==='number'||typeof v==='boolean')c++;else if(typeof v==='string'){try{N(v);c++}catch(e){}}}}return c},
IF:a=>{if(a.length<2||a.length>3)throw VAL;return J(ev(a[0]))?ev(a[1]):a.length===3?ev(a[2]):false},
VLOOKUP:a=>{if(a.length<3||a.length>4)throw VAL;const v=ev(a[0]);if(v===null)throw NA;const q=rect(a[1]);if(!q)throw VAL;const c=Z(a[2]);const ap=a.length<4?true:J(ev(a[3]));if(c<1)throw VAL;if(c>q.c2-q.c1+1)throw REF;const k=look(v,all({c1:q.c1,r1:q.r1,c2:q.c1,r2:q.r2}),ap?1:0);if(k<0)throw NA;return get(q.c1+c-1,q.r1+k)},
INDEX:a=>{if(a.length<2||a.length>3)throw VAL;const q=rect(a[0]);if(!q)throw VAL;const h=q.r2-q.r1+1,w=q.c2-q.c1+1,x=Z(a[1]),p=a.length===2?(h===1&&w>1?[1,x]:[x,1]):[x,Z(a[2])],r=p[0],c=p[1];if(r<1||c<1)throw VAL;if(r>h||c>w)throw REF;return get(q.c1+c-1,q.r1+r-1)},
MATCH:a=>{if(a.length<2||a.length>3)throw VAL;const v=ev(a[0]);if(v===null)throw NA;const q=rect(a[1]);if(!q)throw VAL;let t=1;if(a.length===3)t=Math.sign(Z(a[2]));if(q.r2>q.r1&&q.c2>q.c1)throw NA;const k=look(v,all(q),t);if(k<0)throw NA;return k+1},
CONCAT:a=>{if(!a.length)throw VAL;let s='';for(const n of a)each(n,v=>{if(isE(v))throw v;s+=S(v)});return s},
LEFT:a=>side(a,1),RIGHT:a=>side(a,0),LEN:a=>{if(a.length!==1)throw VAL;return S(ev(a[0])).length},
DATE:a=>{if(a.length!==3)throw VAL;const y=Z(a[0]),m=Z(a[1]),d=Z(a[2]);if(y<1900||y>9999)throw NUM;const s=ds(y,m,d);if(s<61||s>2958465)throw NUM;return s},
YEAR:a=>part(a,0),MONTH:a=>part(a,1),DAY:a=>part(a,2)};
function ev(n){const[k,a,b,c]=n;if(!k)return a;if(k===1)throw a;if(k===2)return ev(b);if(k===3){if(!b)throw VAL;return get(a.c1,a.r1)}if(k===4)return N(ev(b))/100;if(k===5)return a==='+'?ev(b):-N(ev(b));if(k===6){if(!F[a])throw NAM;return F[a](b)}const x=ev(b),y=ev(c);if(a==='&')return S(x)+S(y);if('=<>'.includes(a[0]))return cp(a,x,y);const u=N(x),v=N(y);if(a==='/')return v?fin(u/v):DIV;if(a==='^'){if(!u)return!v?NUM:v<0?DIV:0;const p=u**v;if(p!==p)throw NUM;return fin(p)}return fin({'+':u+v,'-':u-v,'*':u*v}[a])}
for(const line of text.split('\n')){if(!line)continue;const t=line.indexOf('\t'),ref=line.slice(0,t),s=line.slice(t+1),[c,r]=at(ref),x={};if(s[0]==='='){x.ast=parse(s.slice(1));order.push(ref)}else x.v=s[0]==="'"?s.slice(1):s==='TRUE'?true:s==='FALSE'?false:/^-?\d+(\.\d+)?$/.test(s)?+s:s;cells.set(r*32+c,x)}
const fmt=v=>v===null?'0':isE(v)?v.e:typeof v==='number'?''+v:typeof v==='boolean'?v?'TRUE':'FALSE':JSON.stringify(v);
return order.map(ref=>{const[c,r]=at(ref);let v;try{v=get(c,r)}catch(e){v=e}return ref+'\t'+fmt(v)+'\n'}).join('')}
for(const id of readdirSync(I).sort()){mkdirSync(O+'/'+id,{recursive:true});writeFileSync(O+'/'+id+'/values.txt',workbook(readFileSync(I+'/'+id+'/workbook.txt','utf8')))}
