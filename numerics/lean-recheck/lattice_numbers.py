import math, numpy as np
c={2:0.5,3:math.pi/12,4:math.pi/24}
# check c_d = volume{|x|<=min(t,1-t)} = omega_{d-1} 2^{1-d}/d
om={1:2,2:math.pi,3:4*math.pi/3}
for d in c: assert abs(c[d]-om[d-1]*2**(1-d)/d)<1e-12
print("flat, r0=H, kappa=1: need 13 sqrt(H s)<H i.e. s<H/169")
for d in (2,3,4):
    N=6*169**d
    print(d,'rho H^d/Lambda > %.4g'%(N/c[d]),' expected number of elements in full diamond /Lambda > %.4g'%N,
      ' for 10%% error: rho H^d/L > %.3g, N/L > %.3g'%(N*100**d/c[d],N*100**d))
def dimC(a,b): return 9*(2e6*a+2e6*b+6*(2e6*a)**a+6*(2e6*b)**b)
for d in (2,3,4): print('dimension: dimConst(%d,%d)=%.3g, N/Lambda >= 6*dimConst^d = %.3g'%(d,d,dimC(d,d),6*dimC(d,d)**d))
# Hammersley set: exact min Lambda for Faithful in the flat square
def vdc(i,m): return int(format(i,'0%db'%m)[::-1],2)
def ext(m):
    N=2**m; v=np.array([vdc(i,m) for i in range(N)])
    # closed boxes: lower ends at points (tight) -> over-count ; open boxes -> under-count
    P=np.zeros((N+1,N+1),int)
    G=np.zeros((N,N),int); G[np.arange(N),v]=1
    P[1:,1:]=G.cumsum(0).cumsum(1)
    # coordinates (i+1/2)/N,(v+1/2)/N
    best=0;Lam=1.0
    def need(n,mu): # minimal L with |n-mu|<=sqrt(L mu)+L
        dlt=np.abs(n-mu); r=(-np.sqrt(mu)+np.sqrt(mu+4*dlt))/2
        return (r*r).max()
    for a in range(N):
        for b in range(a,N):
            row=P[b+1]-P[a]
            # tight closed box columns [c,e]
            cc=row[None,1:]-row[:-1,None]     # [c][e]
            L=np.arange(N)[None,:]-np.arange(N)[:,None]
            mask=L>=0
            mu=(b-a)*L/N
            Lam=max(Lam,need(cc[mask],mu[mask])); best=max(best,(cc-mu)[mask].max())
        # open boxes between lines a..b exclusive, ends may be boundary of square
    # open boxes: strips strictly between index a and b (a=-1 or b=N: boundary, coordinate 0 or 1)
    xs=np.concatenate([[0],(np.arange(N)+.5),[N]])
    for a in range(-1,N):
        for b in range(a+1,N+1):
            row=P[b]-P[a+1]  # points a+1..b-1
            r2=np.concatenate([[0],row]) # prefix index
            # columns strictly between c and e
            lo=row  # row[j]= # with v<j
            C=np.arange(-1,N); Eo=np.arange(0,N+1)
            cnt=lo[Eo][None,:]-lo[C+1][:,None]
            L=xs[Eo+1][None,:]-xs[C+1][:,None]
            mask=Eo[None,:]>C[:,None]
            mu=(xs[b+1]-xs[a+1])*L/N
            Lam=max(Lam,need(cnt[mask],mu[mask])); best=max(best,(mu-cnt)[mask].max())
    return N,best,Lam
for m in range(2,8):
    N,b,L=ext(m); print('Hammersley N=%d max|#-N area|=%.3f  4(m/3+13/9)=%.2f  minimal Lambda=%.3f'%(N,b,4*(m/3+13/9),L))
for m in (22,23,26,30):
    L=4*(m/3+13/9);N=2**m;s=math.sqrt(6*L/N)
    print('m',m,'N=%d Lambda=%.1f N/Lambda=%.4g bound/H=%.3f'%(N,L,N/L,13*math.sqrt(s)))
