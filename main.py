import os,json,urllib.request as u
U=os.environ.get('MAKEFUN_ENV_URL','http://127.0.0.1:8080')
def P(p,d):return json.load(u.urlopen(u.Request(U+p,data=json.dumps(d).encode())))
R=range(32);Q=range(4);E=range(8)
S=[[-1]*4 for _ in R];J=[[-1]*4 for _ in R];M=[[-1]*32 for _ in R]
for a in R:
 r=a>>2;f=(a&3)*2+(r&1)
 for d in Q:
  dr=1-d//2*2;df=d%2*2-1;x=r+dr;y=f+df
  if x in E and y in E:S[a][d]=x*4+(y>>1)
  x+=dr;y+=df
  if x in E and y in E:v=x*4+(y>>1);J[a][d]=v;M[a][v]=S[a][d]
A=[];C=[]
for q in R:
 r=q>>2;f=(q&3)*2+(r&1);A+=[100+6*r+(8 if 3<=f<=4 else 4 if 2<=f<=5 else 0)];C+=[130+8*(min(f,7-f)+min(r,7-r))]
T=A,C,[-A[31-q] for q in R],[-C[31-q] for q in R]
def cr(s,l):return(s==0 and l>27)or(s==1 and l<4)
def ev(B):
 s=m=n=0
 for i,x in enumerate(B):
  t=T[i]
  while x:
   y=x&-x;s+=t[y.bit_length()-1];x^=y;n+=1;m+=(100,130,-100,-130)[i]
 return s+m*(24-n)//96
def cp(pa):return len(pa)>2 or M[pa[0]][pa[1]]>=0
def gen(B,s):
 om,ok,em,ek=B[2*s],B[2*s+1],B[2-2*s],B[3-2*s];O=om|ok;out=[]
 def rec(q,kg,om,ok,em,ek,pa):
  oc=om|ok|em|ek;f=0
  for d in Q:
   if not kg and d//2!=s:continue
   m=S[q][d];l=J[q][d]
   if m<0 or l<0 or not(em|ek)>>m&1 or oc>>l&1:continue
   f=1;nm,nk=(em&~(1<<m),ek) if em>>m&1 else(em,ek&~(1<<m))
   if not kg and cr(s,l):out.append(pa+(l,))
   else:rec(l,kg,om,ok,nm,nk,pa+(l,))
  if not f and len(pa)>1:out.append(pa)
 p=O
 while p:
  y=p&-p;q=y.bit_length()-1;p^=y
  rec(q,(ok>>q)&1,om&~y,ok&~y,em,ek,(q,))
 if out:return out
 oc=B[0]|B[1]|B[2]|B[3];p=O
 while p:
  y=p&-p;q=y.bit_length()-1;p^=y
  kg=(ok>>q)&1
  for d in Q:
   if not kg and d//2!=s:continue
   l=S[q][d]
   if l>=0 and not oc>>l&1:out.append((q,l))
 return out
def make(B,s,pa):
 a,z=pa[0],pa[-1];om=B[2*s]&~(1<<a);ok=B[2*s+1]&~(1<<a)
 if(B[2*s+1]>>a)&1 or cr(s,z):ok|=1<<z
 else:om|=1<<z
 em,ek=B[2-2*s],B[3-2*s]
 for x,y in zip(pa,pa[1:]):
  m=M[x][y]
  if m>=0:em&=~(1<<m);ek&=~(1<<m)
 return(om,ok,em,ek) if s==0 else(em,ek,om,ok)
def vk(B,s,pa):
 v=0
 for x,y in zip(pa,pa[1:]):
  m=M[x][y]
  if m>=0:v+=130 if B[3-2*s]>>m&1 else 100
 return v
N=0;TT={};KI=[0]*16;HI={}
def ok_(B,s,pa,pl):
 v=vk(B,s,pa)
 if v:
  if cr(s,pa[-1]):v+=60
  return v*16
 return 8000 if KI[pl]==pa else HI.get((pa[0],pa[-1]),0)
def qs(B,s,a,b,pl,np):
 if np>=40:return 0
 ms=gen(B,s)
 if not ms:return -99999+pl
 if not cp(ms[0]):return ev(B) if s==0 else -ev(B)
 ms.sort(key=lambda p:-vk(B,s,p))
 for pa in ms:
  v=-qs(make(B,s,pa),1-s,-b,-a,pl+1,0)
  if v>a:a=v
  if a>=b:break
 return a
def sr(B,s,a,b,d,pl,np):
 global N
 N+=1
 if N>14000:raise RuntimeError
 if np>=40:return 0
 if d<=0:return qs(B,s,a,b,pl,np)
 ao=a;k=(B,s,d);e=TT.get(k)
 if e:
  v,f=e
  if f==0:return v
  if f==1 and v>=b:return v
  if f==2 and v<=a:return v
 ms=gen(B,s)
 if not ms:return -99999+pl
 ms.sort(key=lambda p:-ok_(B,s,p,pl))
 be=-999999
 for pa in ms:
  v=-sr(make(B,s,pa),1-s,-b,-a,d-1,pl+1,0 if cp(pa) else np+1)
  if v>be:be=v
  if v>a:a=v
  if a>=b:
   if not cp(pa):KI[pl]=pa;HI[(pa[0],pa[-1])]=HI.get((pa[0],pa[-1]),0)+d*d
   break
 if len(TT)>1e6:TT.clear()
 TT[k]=(be,1 if be>=b else 2 if be<=ao else 0)
 return be
def choose(B,s,np):
 global N
 ms=gen(B,s)
 if len(ms)==1:return ms[0]
 e=ev(B) if s==0 else -ev(B)
 ms.sort(key=lambda p:-ok_(B,s,p,0))
 if np>=32 and e<-20:ms.sort(key=lambda p:cp(p))
 best=ms[0]
 N=0
 for d in range(1,15):
  try:
   cur=None;cb=-9**9;a=-9**9
   for pa in ms:
    v=-sr(make(B,s,pa),1-s,-10**9,-a,d-1,1,0 if cp(pa) else np+1)
    if v>cb:cb=v;cur=pa
    if v>a:a=v
   best=cur
  except RuntimeError:break
 return best
def nm(q):
 r=q>>2;return chr(97+(q&3)*2+(r&1))+str(r+1)
def parse(p):
 t=p.split();B=[0]*4
 for i,c in enumerate(t[0]):
  if c!='.':B['bBwW'.index(c)]|=1<<i
 return B,0 if t[1]=='b' else 1,int(t[2])
while 1:
 g=P('/game',{})
 if g.get('status')=='done':break
 while g.get('status')=='your_move':
  B,s,np=parse(g['position']);lg=g.get('legal_moves') or [];ms=gen(B,s)
  pa=choose(B,s,np) if ms[1:] else(ms[0] if ms else 0)
  mv=''.join(nm(q) for q in pa) if pa else lg[0]
  if mv not in lg:mv=lg[0]
  g=P('/move',{'game':g['game'],'move':mv})
