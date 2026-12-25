// Exact Poisson sprinkling, interval counting and chain reconstruction.
// Points are double[5]. Geometries (R = curvature radius):
//  0 Minkowski           (t,x..)                      d=3,4
//  1 de Sitter           (eta,x..), g=(R/eta)^2 flat  d=3,4
//  2 R x S^2 (d=3), R^{1,1} x S^2 (d=4)   (t,n1,n2,n3,z)
//  3 vacuum plane wave   (u,v,x,y), ds2=-2dudv-(x^2-y^2)/R^2 du^2+dx^2+dy^2   d=4
//  4 bumpy conformally flat, no symmetry, Omega^2 = 1+0.4 sin(2t+x+y)cos(3x-2y+z)
#include <cmath>
#include <cstdint>
#include <cstdlib>
#include <cstring>
#include <vector>
#include <algorithm>
#include <omp.h>
using namespace std;
struct P{double a[5];};
struct Rng{ uint64_t s[4];
 static uint64_t sm(uint64_t&x){uint64_t z=(x+=0x9e3779b97f4a7c15ull);z=(z^(z>>30))*0xbf58476d1ce4e5b9ull;z=(z^(z>>27))*0x94d049bb133111ebull;return z^(z>>31);}
 Rng(uint64_t seed){for(auto&v:s)v=sm(seed);}
 static uint64_t rl(uint64_t x,int k){return(x<<k)|(x>>(64-k));}
 uint64_t next(){uint64_t r=rl(s[1]*5,7)*9,t=s[1]<<17;s[2]^=s[0];s[3]^=s[1];s[1]^=s[2];s[0]^=s[3];s[2]^=t;s[3]=rl(s[3],45);return r;}
 double u(){return((next()>>11)+0.5)*0x1p-53;}
 double g(){return sqrt(-2*log(u()))*cos(2*M_PI*u());}
 long pois(double m){ // exact: inversion for small m, else split by gamma-free halving
  long k=0; while(m>30){ // PTRS (Hormann 1993) transformed rejection
    double sm=sqrt(m),b=0.931+2.53*sm,a=-0.059+0.02483*b,ia=1.1239+1.1328/(b-3.4),vr=0.9277-3.6224/(b-2);
    for(;;){double U=u()-0.5,V=u(),us=0.5-fabs(U);double kk=floor((2*a/us+b)*U+m+0.43);
      if(us>=0.07&&V<=vr)return k+(long)kk; if(kk<0||(us<0.013&&V>us))continue;
      if(log(V)+log(ia)-log(a/(us*us)+b)<=-m+kk*log(m)-lgamma(kk+1))return k+(long)kk;}}
  double L=exp(-m),p=u();while(p>L){k++;p*=u();}return k;}
};
static double cd(int d){return d==3?M_PI/12:M_PI/24;}
struct Geo{ int id,d; double R;
 inline double om2(const double*a)const{return 1+0.4*sin(2*a[0]+a[1]+a[2])*cos(3*a[1]-2*a[2]+(d==4?a[3]:0));}
 // causal order p<=q
 inline bool le(const P&p,const P&q)const{
  const double*a=p.a,*b=q.a;
  if(id==2){double t=b[0]-a[0];if(t<0)return false;double z=b[4]-a[4],r=t*t-z*z;if(r<0)return false;
   double x=b[1]-a[1],y=b[2]-a[2],w=b[3]-a[3],c=(x*x+y*y+w*w)*R*R; if(c>r)return false; // chord<=arc
   double th=2*R*asin(min(1.0,sqrt(c)/(2*R)));return th*th<=r;}
  if(id==3)return sq(p,q)>=0;
  double t=b[0]-a[0];if(t<0)return false;double s=t*t;for(int i=1;i<d;i++){double x=b[i]-a[i];s-=x*x;}return s>=0;}
 // squared proper time for plane wave
 inline double sq(const P&p,const P&q)const{const double*a=p.a,*b=q.a;double u=b[0]-a[0];
  if(u<0)return -1; if(u<1e-13)return (u==0&&a[1]==b[1]&&a[2]==b[2]&&a[3]==b[3])?0:-1; double k=u/R; if(k>=M_PI)return 1e300;
  // cc=1-cos k, sn=sin k, ch=cosh k-1, sh=sinh k ; Taylor for small k (error < 1e-16)
  double cc,sn,ch,sh; if(k<0.5){double z=k*k,z2=z*z;
    double e0=z/2*(1+z2/360*(1+z2/5040)),o0=z2/24*(1+z2/1680*(1+z2/11880)); ch=e0+o0;cc=e0-o0;
    double e1=k*(1+z2/120*(1+z2/3024*(1+z2/17160))),o1=k*z/6*(1+z2/840*(1+z2/7920)); sh=e1+o1;sn=e1-o1;}
  else{cc=1-cos(k);sn=sin(k);ch=cosh(k)-1;sh=sinh(k);}
  double X=a[2]-b[2],Y=a[3]-b[3];
  double A=(X*X-(a[2]*a[2]+b[2]*b[2])*cc)/(R*sn)+(Y*Y+(a[3]*a[3]+b[3]*b[3])*ch)/(R*sh);
  return u*(2*(b[1]-a[1])-A);}
 // metric at m applied to chart vectors
 double ip(const P&m,const double*v,const double*w)const{
  if(id==3)return -(v[0]*w[1]+v[1]*w[0])-(m.a[2]*m.a[2]-m.a[3]*m.a[3])/(R*R)*v[0]*w[0]+v[2]*w[2]+v[3]*w[3];
  double s=-v[0]*w[0];for(int i=1;i<d;i++)s+=v[i]*w[i];
  if(id==1)s*=R*R/(m.a[0]*m.a[0]); if(id==4)s*=om2(m.a); return s;}
};
// Sampler for J(p,q): uniform in a flat double cone (margin mg) in the frame of p->q, thinned by sqrt|g|.
struct Dia{ Geo G; P p,q,m; double E[4][4],S1[3],S2[3],h,vol,wmax,mg,x0,y0,x1,y1;
 Dia(const Geo&G_,const P&p_,const P&q_,double mg_):G(G_),p(p_),q(q_),mg(mg_){int d=G.d;double w[4];
  if(G.id==2){ m.a[0]=(p.a[0]+q.a[0])/2;m.a[4]=(p.a[4]+q.a[4])/2;double nn=0,c=0;
   for(int i=1;i<4;i++){m.a[i]=p.a[i]+q.a[i];nn+=m.a[i]*m.a[i];double x=q.a[i]-p.a[i];c+=x*x;}
   nn=sqrt(nn);for(int i=1;i<4;i++)m.a[i]/=nn;
   double v[3],l=0,dt=0;for(int i=0;i<3;i++)dt+=(q.a[i+1]-p.a[i+1])*m.a[i+1];
   for(int i=0;i<3;i++){v[i]=q.a[i+1]-p.a[i+1]-dt*m.a[i+1];l+=v[i]*v[i];}l=sqrt(l);
   if(l<1e-12){int k=fabs(m.a[1])<0.6?0:1;double e[3]={0,0,0};e[k]=1;double D=m.a[k+1];l=0;for(int i=0;i<3;i++){v[i]=e[i]-D*m.a[i+1];l+=v[i]*v[i];}l=sqrt(l);}
   for(int i=0;i<3;i++)S1[i]=v[i]/l; const double*n=m.a+1;
   S2[0]=n[1]*S1[2]-n[2]*S1[1];S2[1]=n[2]*S1[0]-n[0]*S1[2];S2[2]=n[0]*S1[1]-n[1]*S1[0];
   w[0]=q.a[0]-p.a[0];w[1]=2*G.R*asin(min(1.0,sqrt(c)/2));w[2]=0;w[3]=q.a[4]-p.a[4];}
  else if(G.id==3){ // isometric copy with the geodesic p->q on the axis xi=0 (plane waves are homogeneous on wavefronts)
   double U=q.a[0]-p.a[0],k=U/G.R;x0=p.a[2];y0=p.a[3];x1=(q.a[2]-x0*cos(k))/(G.R*sin(k));y1=(q.a[3]-y0*cosh(k))/(G.R*sinh(k)); // x1,y1 initial slopes
   w[0]=U;w[1]=G.sq(p,q)/(2*U);w[2]=w[3]=0;for(int i=0;i<4;i++)m.a[i]=w[i]/2;}
  else for(int i=0;i<d;i++){m.a[i]=(p.a[i]+q.a[i])/2;w[i]=q.a[i]-p.a[i];}
  // Gram-Schmidt in the chart metric at m
  double L=sqrt(-G.ip(m,w,w));for(int i=0;i<d;i++)E[0][i]=w[i]/L;
  int k=1;
  // spacelike seeds; for the plane wave use (1,-1,..) as third direction
  for(int c=1;c<=d&&k<d;c++){double e[4]={0,0,0,0};
   if(G.id==3){if(c==1){e[0]=1;e[1]=-1;}else e[c]=1;}else e[c]=1; if(c==d)break;
   double x=G.ip(m,e,E[0]);for(int i=0;i<d;i++)e[i]+=x*E[0][i];
   for(int j=1;j<k;j++){x=G.ip(m,e,E[j]);for(int i=0;i<d;i++)e[i]-=x*E[j][i];}
   x=sqrt(G.ip(m,e,e));for(int i=0;i<d;i++)E[k][i]=e[i]/x;k++;}
  h=L/2*(1+mg); // metric volume (at m) of the cone 
  vol=cd(d)*pow(2*h,d); wmax=1;
  if(G.id==1){double e=fabs(m.a[0]),D=0;for(int k=1;k<d;k++)D+=E[k][0]*E[k][0];D=h*max(fabs(E[0][0]),sqrt(D));wmax=pow(e/(e-D),d);}
  if(G.id==4)wmax=pow(1.4/G.om2(m.a),d/2.0);
 }
 inline double draw(Rng&r,P&x)const{ // returns weight<=1*wmax ; ext = cone coordinate
  int d=G.d;double y[4],u=r.u(),R_=h*(d==3?cbrt(u):sqrt(sqrt(u)));y[0]=h-R_;uint64_t b=r.next();if(b&1)y[0]=-y[0];
  double ph=2*M_PI*r.u(),c,s;sincos(ph,&s,&c);
  if(d==3){double q=R_*sqrt(r.u());y[1]=q*c;y[2]=q*s;y[3]=0;}
  else{double q=R_*cbrt(r.u()),z=2*r.u()-1,f=q*sqrt(1-z*z);y[1]=f*c;y[2]=f*s;y[3]=q*z;}
  double v[4]={0,0,0,0};for(int k=0;k<d;k++)for(int i=0;i<d;i++)v[i]+=y[k]*E[k][i];
  ext=(fabs(y[0])+sqrt(y[1]*y[1]+y[2]*y[2]+y[3]*y[3]))/h;
  if(G.id==2){x.a[0]=m.a[0]+v[0];x.a[4]=m.a[4]+(d==4?v[3]:0);double q=sqrt(v[1]*v[1]+v[2]*v[2])/G.R,si=q>1e-9?sin(q)/q:1,co=cos(q);
   for(int i=0;i<3;i++)x.a[i+1]=co*m.a[i+1]+si/G.R*(v[1]*S1[i]+v[2]*S2[i]);return si;}
  for(int i=0;i<d;i++)x.a[i]=m.a[i]+v[i]; x.a[4]=0;
  if(G.id==1){double z=m.a[0]/x.a[0];return d==3?fabs(z*z*z):z*z*z*z;}
  if(G.id==3){double R=G.R,k=x.a[0]/R,c,s,e=exp(k),C=(e+1/e)/2,S=(e-1/e)/2;sincos(k,&s,&c);
   double X=x0*c+x1*R*s,Y=y0*C+y1*R*S,Xd=-x0/R*s+x1*c,Yd=y0/R*S+y1*C;
   x.a[1]+=p.a[1]+Xd*x.a[2]+Yd*x.a[3]+0.5*(X*Xd-x0*x1+Y*Yd-y0*y1);x.a[0]+=p.a[0];x.a[2]+=X;x.a[3]+=Y;return 1;}
  if(G.id==4){double z=G.om2(x.a)/G.om2(m.a);return d==4?z*z:z*sqrt(z);}
  return 1;}
 static thread_local double ext;
};
thread_local double Dia::ext=0;
// exact margins: conformally flat charts need none; others grow until no accepted point touches the edge
static bool exact0(const Geo&G){return G.id==0||G.id==1||G.id==4;}
static void sample(const Geo&G,const P&p,const P&q,double rho,Rng&r,vector<P>&out,double mg=-1){
 if(mg<0)mg=exact0(G)?0:0.03;
 for(;;mg=2*mg+0.02){Dia D(G,p,q,mg);out.clear();long n=r.pois(rho*D.vol*D.wmax);P x;double mx=0;
  for(long i=0;i<n;i++){double w=D.draw(r,x);if(D.wmax>1||G.id==2){if(r.u()*D.wmax>w)continue;}
   if(G.le(p,x)&&G.le(x,q)){out.push_back(x);mx=max(mx,Dia::ext);}}
  if(exact0(G)||mx<1-0.3*mg/(1+mg))return;}}
// points of J(p,q) minus the small diamonds A,B (tips given); counts only
static long countfresh(const Geo&G,const P&p,const P&q,const P*A,const P*B,double rho,Rng&r0){
 double mg=exact0(G)?0:0.03;
 for(;;mg=2*mg+0.02){Dia D(G,p,q,mg);long n=r0.pois(rho*D.vol*D.wmax),c=0;double mx=0;uint64_t sd=r0.next();
  long B_=1<<16,nb=(n+B_-1)/B_;
  #pragma omp parallel for reduction(+:c) reduction(max:mx) schedule(dynamic,4) if(nb>8)
  for(long b=0;b<nb;b++){Rng r(sd+b*0x9e3779b97f4a7c15ull*3);P x;long e=min(n,(b+1)*B_);
   for(long i=b*B_;i<e;i++){double w=D.draw(r,x);if(D.wmax>1||G.id==2){if(r.u()*D.wmax>w)continue;}
    if(!G.le(p,x)||!G.le(x,q))continue;mx=max(mx,Dia::ext);
    if(A&&G.le(A[0],x)&&G.le(x,A[1]))continue; if(B&&G.le(B[0],x)&&G.le(x,B[1]))continue;c++;}}
  if(exact0(G)||mx<1-0.3*mg/(1+mg))return c;}}
extern "C"{
// nd small diamonds (tips dia[2k],dia[2k+1]); a "fixed" one has equal tips = a planted element.
// steps (i,j): T += (N/(rho c_d))^(1/d) with N = elements strictly between z_i and z_j. Returns T, -1 if a small diamond is empty.
double chain(int id,int d,double R,double rho,int nd,const double*dia,int ns,const int*st,uint64_t seed,double*wout){
 Geo G{id,d,R};Rng r(seed);const P*D=(const P*)dia;vector<vector<P>>S(nd);vector<P>z(nd);vector<char>fx(nd);
 for(int k=0;k<nd;k++){fx[k]=!memcmp(&D[2*k],&D[2*k+1],sizeof(P));
  if(fx[k]){z[k]=D[2*k];continue;} sample(G,D[2*k],D[2*k+1],rho,r,S[k]);if(S[k].empty())return -1;z[k]=S[k][r.next()%S[k].size()];}
 double T=0;for(int s=0;s<ns;s++){int i=st[2*s],j=st[2*s+1];
  long c=countfresh(G,z[i],z[j],fx[i]?0:&D[2*i],fx[j]?0:&D[2*j],rho,r);
  for(int k:{i,j})for(auto&x:S[k])if(G.le(z[i],x)&&G.le(x,z[j])&&memcmp(&x,&z[i],sizeof(P))&&memcmp(&x,&z[j],sizeof(P)))c++;
  double w=pow(c/(rho*cd(d)),1.0/d);if(wout)wout[s]=w;T+=w;}
 return T;}
long sprinkle(int id,int d,double R,const double*p,const double*q,double rho,uint64_t seed,double*out,long cap,double mg){
 Geo G{id,d,R};Rng r(seed);vector<P>v;sample(G,*(P*)p,*(P*)q,rho,r,v,mg);if((long)v.size()>cap)return -(long)v.size();
 memcpy(out,v.data(),v.size()*sizeof(P));return v.size();}
int leq(int id,int d,double R,const double*p,const double*q){return Geo{id,d,R}.le(*(P*)p,*(P*)q);}
// Order-and-number-only reconstruction. pts sorted by a time function. For each source and each scale ell
// T = longest chain with every step's volume time (N/rho c_d)^(1/d) in [ell,2ell); direct volume time if no chain.
// T has shape [nsrc][nell][n]; NaN when unrelated.
void dp(int id,int d,double R,long n,const double*pts,double rho,int nsrc,const int*src,int nell,const double*ell,float*T){
 Geo G{id,d,R};const P*X=(const P*)pts;long W=(n+511)/512*8;
 uint64_t*F=(uint64_t*)aligned_alloc(64,n*W*8),*Q=(uint64_t*)aligned_alloc(64,n*W*8);
 #pragma omp parallel for schedule(dynamic,64)
 for(long i=0;i<n;i++){uint64_t*f=F+i*W;memset(f,0,W*8);memset(Q+i*W,0,W*8);for(long j=i+1;j<n;j++)if(G.le(X[i],X[j]))f[j>>6]|=1ull<<(j&63);}
 #pragma omp parallel for schedule(dynamic,1)
 for(long J=0;J<W;J+=16)for(long i=0;i<n;i++){const uint64_t*f=F+i*W;for(long w=J;w<min(W,J+16);w++){uint64_t m=f[w];
   while(m){long j=w*64+__builtin_ctzll(m);m&=m-1;Q[j*W+(i>>6)]|=1ull<<(i&63);}}}
 int K=nsrc*nell;vector<float>best(n*K,-1);vector<float>dir(n*nsrc,NAN);
 vector<char>is(n,0);for(int s=0;s<nsrc;s++)is[src[s]]=1;
 double c=1/(rho*cd(d)),em=0;for(int e=0;e<nell;e++)em=max(em,ell[e]);long Nmax=(long)(pow(2*em,d)/c)+2;vector<float>wt(n+1);for(long k=0;k<=n;k++)wt[k]=pow(k*c,1.0/d);
 for(int s=0;s<nsrc;s++)for(int e=0;e<nell;e++)best[(long)src[s]*K+s*nell+e]=0;
 vector<char>any(n,0);for(int s=0;s<nsrc;s++)any[src[s]]=1;
 auto relax=[&](long x,long y,float*by){ // one step x -> y
  const uint64_t*f=F+x*W,*b=Q+y*W;long N=0,k1=(y>>6)+1;
  for(long k=x>>6;k<k1;k+=64){long e=min(k+64,k1);for(long j=k;j<e;j++)N+=__builtin_popcountll(f[j]&b[j]);if(N>Nmax&&!is[x])break;} // too big for any scale
  float v=wt[N];const float*bx=&best[x*K];
  if(is[x])for(int s=0;s<nsrc;s++)if(src[s]==x)dir[y*nsrc+s]=v;
  for(int e=0;e<nell;e++)if(v>=ell[e]&&v<2*ell[e])for(int s=0;s<nsrc;s++){float o=bx[s*nell+e];if(o>=0&&o+v>by[s*nell+e])by[s*nell+e]=o+v;}};
 // pull form, 64 targets at a time so that each row is fetched once per block
 for(long w=0;w*64<n;w++){long y0=w*64,y1=min(n,y0+64);
  #pragma omp parallel
  {vector<float>loc(64*K,-1);
   #pragma omp for schedule(dynamic,64) nowait
   for(long x=0;x<y0;x++){if(!any[x])continue;uint64_t m=F[x*W+w];while(m){long y=y0+__builtin_ctzll(m);m&=m-1;relax(x,y,&loc[(y-y0)*K]);}}
   #pragma omp critical
   for(long y=y0;y<y1;y++)for(int k=0;k<K;k++)best[y*K+k]=max(best[y*K+k],loc[(y-y0)*K+k]);}
  for(long y=y0;y<y1;y++){for(long x=y0;x<y;x++)if(any[x]&&(F[x*W+w]>>(y&63)&1))relax(x,y,&best[y*K]);
   for(int k=0;k<K;k++)any[y]|=best[y*K+k]>=0;}}
 for(int s=0;s<nsrc;s++)for(int e=0;e<nell;e++)for(long y=0;y<n;y++){float b=best[y*K+s*nell+e],D=dir[y*nsrc+s];
  T[((long)s*nell+e)*n+y]=b>0?b:D;}
 free(F);free(Q);}
// Chains in one stored sprinkling: small diamonds as in chain(), steps between consecutive ones.
double chain_in(int id,int d,double R,double rho,long n,const double*pts,int nd,const double*dia,uint64_t seed){
 Geo G{id,d,R};const P*X=(const P*)pts,*D=(const P*)dia;vector<vector<int>>S(nd);vector<P>z(nd);Rng r(seed);
 for(int k=0;k<nd;k++){if(!memcmp(&D[2*k],&D[2*k+1],sizeof(P)))z[k]=D[2*k];}
 #pragma omp parallel
 {vector<vector<int>>L(nd);
  #pragma omp for
  for(long i=0;i<n;i++)for(int k=0;k<nd;k++)if(G.le(D[2*k],X[i])&&G.le(X[i],D[2*k+1]))L[k].push_back(i);
  #pragma omp critical
  for(int k=0;k<nd;k++)S[k].insert(S[k].end(),L[k].begin(),L[k].end());}
 for(int k=0;k<nd;k++){if(!memcmp(&D[2*k],&D[2*k+1],sizeof(P)))continue;if(S[k].empty())return -1;sort(S[k].begin(),S[k].end());z[k]=X[S[k][r.next()%S[k].size()]];}
 vector<long>c(nd,0);long*cp=c.data();
 #pragma omp parallel for reduction(+:cp[:nd])
 for(long i=0;i<n;i++){if(!G.le(z[0],X[i])||!G.le(X[i],z[nd-1]))continue;for(int k=0;k+1<nd;k++)if(G.le(z[k],X[i])&&G.le(X[i],z[k+1])&&memcmp(&X[i],&z[k],40)&&memcmp(&X[i],&z[k+1],40))cp[k]++;}
 double T=0;for(int k=0;k+1<nd;k++)T+=pow(c[k]/(rho*cd(d)),1.0/d);return T;}
}
