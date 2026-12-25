"""Test of (G2) in d=4 on R x R x S^2, which is NOT conformally flat (Weyl != 0).
Static product R x N, N = R x S^2: V(p,q)=int_N (T-d(o,y)-d(y,x))_+ dvol(y), tau=sqrt(T^2-d(o,x)^2), c_4=pi/24.
chi = angle between the spatial direction of the boost and S^2."""
import numpy as np
xg,wg=np.polynomial.legendre.leggauss(16)
def V(T,b,chi,nth=24,nph=24,nseg=4):
    tau=b*T; a=T*np.sqrt(1-b*b); A,B=T/2,tau/2; c,s=np.cos(chi),np.sin(chi)
    ct,wt=np.polynomial.legendre.leggauss(nth); ph=(np.arange(nph)+.5)*2*np.pi/nph
    CT,PH=np.meshgrid(ct,ph,indexing='ij'); W=np.repeat(wt[:,None],nph,1)*2*np.pi/nph; ST=np.sqrt(1-CT**2)
    def d(f,z,ps): return np.sqrt(z*z+4*np.arcsin(np.sqrt(np.sin(ps/2)**2+np.cos(ps)*np.sin(f/2)**2))**2)
    def F(R):
        X=A*R*CT; w=B*R*ST*np.cos(PH); ps=B*R*ST*np.sin(PH)
        def dd(X): return d(X*c-w*s, X*s+w*c, ps)
        return T-dd(X+a/2)-dd(X-a/2), ps
    lo=np.full(CT.shape,.4); hi=np.full(CT.shape,2.)
    for _ in range(52):
        m=(lo+hi)/2; pos=F(m)[0]>0; lo=np.where(pos,m,lo); hi=np.where(pos,hi,m)
    R1=(lo+hi)/2; tot=0
    for k in range(nseg):
        for x,w in zip(xg,wg):
            R=R1*(k+(x+1)/2)/nseg; f,ps=F(R)
            tot+=np.sum(W*w*R1/(2*nseg)*f*R*R*np.cos(ps))
    return tot*A*B*B,tau
print("  chi    T    tau/T   err/T^2   err/tau^2   (change when quadrature is refined)")
for chi in (0,.7,np.pi/2):
    for T in (.4,.1):
        for b in (.999999,.3,.1,.03,.01):
            v,t=V(T,b,chi); v2,_=V(T,b,chi,40,40,8)
            e,e2=v/(np.pi/24*t**4)-1,v2/(np.pi/24*t**4)-1
            print("%5.2f %5.2f %7.2f %10.5f %11.4f   %.1e"%(chi,T,b,e2/T**2,e2/t**2,abs(e-e2)/T**2))
