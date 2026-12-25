/* Exact lattice counts in causal diamonds.  L = {(s*t, x)} : t integer, x in Z^n, n = d-1 (2 or 3), s = sqrt(D).
   count(n, s, p, q): number of points of L in the closed diamond J(p,q).  Coordinates (time, space). */
#include <math.h>
static int ball_iv(double c,double R2,double*lo,double*hi){ if(R2<0)return 0; double r=sqrt(R2); *lo=fmax(*lo,c-r); *hi=fmin(*hi,c+r); return *lo<=*hi; }
long count(int n,double s,const double*p,const double*q){
  long N=0;
  for(long k=(long)ceil(p[0]/s);k*s<=q[0];k++){
    double A=k*s-p[0],B=q[0]-k*s,A2=A*A,B2=B*B;
    double lo=-1e300,hi=1e300; if(!ball_iv(p[1],A2,&lo,&hi)||!ball_iv(q[1],B2,&lo,&hi))continue;
    for(long x=(long)ceil(lo);x<=hi;x++){
      double a=A2-(x-p[1])*(x-p[1]),b=B2-(x-q[1])*(x-q[1]);
      double l=-1e300,h=1e300; if(!ball_iv(p[2],a,&l,&h)||!ball_iv(q[2],b,&l,&h))continue;
      if(n==2){N+=(long)(floor(h)-ceil(l))+1;continue;}
      for(long y=(long)ceil(l);y<=h;y++){
        double aa=a-(y-p[2])*(y-p[2]),bb=b-(y-q[2])*(y-q[2]);
        double L=-1e300,H=1e300; if(!ball_iv(p[3],aa,&L,&H)||!ball_iv(q[3],bb,&L,&H))continue;
        N+=(long)(floor(H)-ceil(L))+1;
      }}}
  return N;
}
