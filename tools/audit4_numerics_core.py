import mpmath as mp
mp.mp.dps=50
a=1/mp.mpf("137.035999084"); pi=mp.pi
cos2=mp.cos(pi/10)**2
c=mp.mpf(299792458); G=mp.mpf("6.67430e-11")
def scale(hb,evkg):
    MPl=mp.sqrt(hb*c/G)/(evkg*10**6)
    Ms=MPl/mp.sqrt(8*pi)
    return Ms, mp.mpf(1000)/15*Ms*a**11, mp.mpf(1000)/15*Ms*a**11*(1+a*cos2*(1-10*a))
Ms,m0b,m0=scale(mp.mpf("1.054571817e-34"),mp.mpf("1.78266192e-36"))
_,_,m0x=scale(mp.mpf("6.62607015e-34")/(2*pi),mp.mpf("1.602176634e-19")/c**2)
print("Ms",Ms,"a11",a**11,"m0bare",m0b,"m0",m0,"m0exact",m0x)
print("frad",1+a*cos2*(1-10*a),"1-10a",1-10*a)
rel=mp.mpf("0.00015")/(2*mp.mpf("6.67430")); sm0=rel*m0
print("rel",rel,"sm0",sm0)
xi=a*(1-pi*a*cos2); api=a/(2*pi)
A=api*(1+xi*mp.log(10)/(2*pi)*(1-mp.mpf(1)/207)); B=api*xi
R=mp.findroot(lambda r:207/(1+A-B*mp.log(r))-r,207); de=A-B*mp.log(R)
AF=mp.sqrt(mp.mpf(3)/4)/(xi*R); nu=10*xi; C=pi/(2*nu); KF=mp.mpf(3)/2*xi; pz=10*(mp.sqrt(a)+a/2)
print("xi",xi,"R*",R,"de",de,"AF",AF,"C",C,"nu",nu,"KF",KF,"phiZak",pz)
me,mmu=mp.mpf("0.51099895"),mp.mpf("105.6583745")
print("1/R*-me/mmu",1/R-me/mmu, "with 755:",1/R-me/mp.mpf("105.6583755"))
print("AF measured", mp.sqrt(0.75)/(xi*mmu/me), "diff", AF-mp.sqrt(0.75)/(xi*mmu/me), mp.sqrt(0.75)/(xi*mp.mpf('105.6583755')/me)-AF)
def dv(n): return nu/pi*(n*mp.atan(C/n)-207*mp.atan(C/207))
def df(n,ph=pz,kf=KF,af=AF): return af*(mp.sin(kf*n+ph)-mp.sin(kf*207+ph))
def dfree(n,boson=False): return dv(n)+df(n)-(3/(8*pi) if boson else 0)
def dpn(n): return -2/pi*mp.atan(mp.mpf(10)/n)*(1+a*(10+pi))
rows=[("e",1,0,"0.51099895","1.5e-10"),("mu",207,0,"105.6583745","2.4e-6"),("tau",3481,0,"1776.93","0.09"),
("u",5,0,"2.16","0.07"),("d",9,0,"4.70","0.07"),("s",183,0,"93.5","0.8"),("c",1247,"br","1273","4.6"),
("b",8195,0,"4183","7"),("t",338091,0,"172570","290"),("W",157455,1,"80369.2","13.3"),("Z",178651,1,"91188","2"),("H",245109,1,"125110","110")]
sth=api**2*m0
chi=0; res=[]
for nm,N,k,x,s in rows:
    x=mp.mpf(x); s=mp.mpf(s)
    if k=="br": d=0; mp_=2*N*m0; Nt=2*N
    else:
        d = de if N==1 else (dpn(N) if N==5 else dfree(N,k==1)); mp_=m0*abs(N+d); Nt=N
    D=s**2+(sth**2 if N==1 else 0); v=sm0*Nt; vx=rel*mp_
    z=(mp_-x)/mp.sqrt(D+v**2); chi+=z**2
    res.append((mp_-x,D,v,vx))
    print(f"{nm:3s} N={Nt:7d} d={mp.nstr(d,8):>12s} m={mp.nstr(mp_,12):>18s} z={mp.nstr(z,6)}")
print("chi2diag",chi)
def cov(idx):
    u=[r/mp.sqrt(D) for r,D,v,vx in res]; rh=[(v if idx==0 else vx)/mp.sqrt(D) for r,D,v,vx in res]
    return sum(x*x for x in u)-sum(x*y for x,y in zip(u,rh))**2/(1+sum(x*x for x in rh))
print("chi2cov lead",cov(0),"exact",cov(1), "sqrt",mp.sqrt(cov(0)))
# 2025
for nm,N,k,x,s in [("mu",207,0,"105.6583755","2.3e-6"),("t",338091,0,"172560","310"),("H",245109,1,"125200","110")]:
    d=0 if N==207 else dfree(N,k==1); mm=m0*abs(N+d); z=(mm-mp.mpf(x))/mp.sqrt(mp.mpf(s)**2+(sm0*N)**2); print("2025",nm,z, mm-mp.mpf(x))
# up quark
aa=2/pi*(1+a*(10+pi)); q1=5-aa*mp.atan(2); qs=mp.findroot(lambda q:q-(5-aa*mp.atan(10/q)),4.2)
print("q1",q1,"q*",qs,"dm",m0*(q1-qs),"bound",(aa/10)/(1-aa/10)*(5-q1))
# circulant
ph=mp.mpf(2)/9; lam=[1+mp.sqrt(2)*mp.cos(ph+2*pi*k/3) for k in range(3)]; lam.sort()
print("lam",lam,"(mu/e)^2",(lam[1]/lam[0])**2,"(tau/e)^2",(lam[2]/lam[0])**2)
print("corr mu",(lam[1]/lam[0])**2*(1+de),"corr tau",(lam[2]/lam[0])**2*(1+de),"tau slip",dfree(3481),"minus",(lam[2]/lam[0])**2*(1+de)-dfree(3481))
for RR in [200,210]:
    dd=A-B*mp.log(RR); print(" R",RR,(lam[1]/lam[0])**2*(1+dd),(lam[2]/lam[0])**2*(1+dd))
b=mp.sqrt(207); x=2*(1+b)+mp.sqrt(3*(1+b*b)+12*b); print("koide x^2",x**2)
Q=lambda m:sum(m)/sum(mp.sqrt(t) for t in m)**2
print("Q(1,207,3481)-2/3",Q([1,207,3481])-mp.mpf(2)/3)
ml=[m0*(1+de),207*m0,m0*(3481+dfree(3481))]; print("model Q-2/3",Q(ml)-mp.mpf(2)/3)
# neutrino
s_=api**2*m0/(33*(1+de))*10**6; print("s eV",s_, s_*(mp.sqrt(2)-1),s_*(mp.sqrt(2)+1),(s_*(mp.sqrt(2)-1))**2,(s_*(mp.sqrt(2)+1))**2, 2*mp.sqrt(2)*s_)
print("cM-^2",(a*(1+mp.sqrt(2))/(2*pi*33*(1+de)))**2)
# ghosts
for N in [3,7,11,13,17]: print("ghost",N,m0*(N+dfree(N)), m0*(N+dfree(N,True)))
print("N33",dv(33),df(33),-3/(8*pi),m0*(33+dfree(33,True)),m0*(33+dfree(33,True))-5*m0/16)
# 6.6 alternatives
for w,lab in [(1,"c=pi"),(0,"c=0")]:
    xi2=a*(1-w*pi*a); A2=api*(1+xi2*mp.log(10)/(2*pi)*(1-mp.mpf(1)/207)); B2=api*xi2
    R2=mp.findroot(lambda r:207/(1+A2-B2*mp.log(r))-r,207); AF2=mp.sqrt(0.75)/(xi2*R2); nu2=10*xi2; C2=pi/(2*nu2); KF2=1.5*xi2
    f=lambda n,bos: nu2/pi*(n*mp.atan(C2/n)-207*mp.atan(C2/207))+AF2*(mp.sin(KF2*n+pz)-mp.sin(KF2*207+pz))-(3/(8*pi) if bos else 0)
    print(lab,"s",f(183,0),"b",f(8195,0),"W",f(157455,1))
print("mmu/m0",mmu/m0, mp.mpf("105.6583755")/m0)
# null BF
d2=2*m0
for i,(nm,N,k,x,s) in enumerate(rows[:5]):
    r,D,v,vx=res[i]; se=mp.sqrt(D+v**2); z=r/se; print("BF",nm,d2/(mp.sqrt(2*pi)*se)*mp.exp(-z**2/2))
print("Theta dev",2*mp.exp(-2*pi**2/4))
