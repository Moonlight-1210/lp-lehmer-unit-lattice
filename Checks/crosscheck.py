"""Extra exact checks for the printed formulas. Requires SymPy. Run without -O."""
import sympy as sp
if not __debug__:
    raise RuntimeError("Requires assertions")
x,y,s,z,u,v,X = sp.symbols("x y s z u v X", real=True)
N = sp.Symbol("N", positive=True)
r=sp.sqrt(2)
c=r/(3+r)
l=5/(6+2*r)
Q=sp.Rational
count=0
def eq(a,b=0):
    global count
    assert sp.simplify(a-b)==0, (a,b)
    count+=1
print("SymPy",sp.__version__)
# A non-torsion unit in Q(zeta_8) whose fourth powers have multiplicity two.
A=1+r
sq=[sp.I*A**2,-sp.I*A**2,sp.I*(r-1)**2,-sp.I*(r-1)**2]
P2=sp.prod(1-b*X for b in sq)
P4=sp.prod(1-b**2*X for b in sq)
eq(sp.expand(P2),1+34*X**2+X**4)
eq(sp.expand(P4),(1+34*X+X**2)**2)
assert sp.gcd(sp.expand(P2),sp.expand(P4),X)==1
print("P2, P4, and the even-multiplicity branch example checked")
# Finite places of Q(i). At p=2, (1+i) has e=2, f=1. At p=3, (3i) has e=1, f=2.
for q,e,f in [(2,2,1),(3,1,2)]:
    a=sp.log(q)/e
    ideal_log=-f*sp.log(q)
    eq(ideal_log/(e*f),-a)
    eq(2*a+ideal_log)
    for p in range(1,5):
        # m_p^p with d=2. There are two archimedean and ef=2 weighted finite contributions.
        eq(2**(p-1)*(2*a**p+e*f*(-ideal_log/(e*f))**p),2*(2*a)**p)
print("Ramified and inert test cases checked for p=1,2,3,4")
eq(1/c,sp.sqrt(8)+1-1/r)
eq(c**2/2,1/(3+r)**2)
eq(((8*s-(3+r)*s*s)/(8*(3+r))).subs(s,4/(3+r)),c*c)
maj=2*s*s+2*(1-z)*s*x+(1+z*z)*x*x
eq(maj-(s+x)**2,(s-z*x)**2)
eq(maj-(s+x)**2-(s-x)**2,(1-z)*x*(2*s-(1+z)*x))
D1=Q(1,5)-2*x**2
D2=4*(1-x)**2/15-6*x**2/5
a1=sp.Integer(1)
a2=4*(1-x)/3
G1=(s+2*x)**2+(s-2*x)**2+(s+4*x)**2+(s-4*x)**2
G2=G1-(s-4*x)**2
for a,G,D in ((a1,G1,D1),(a2,G2,D2)):
    eq(sp.diff(8*s-G,s).subs(s,a))
    eq(((8*s-G)/20).subs(s,a),D)
eq((D1-D2).subs(x,Q(1,4)))
eq(D2.subs(x,c))
vert=4*y/(15-14*y)
phi=4*y*(1-Q(6,5)*y)/(15-14*y)
eq(vert.subs(y,Q(1,2)),Q(1,4))
eq(vert.subs(y,l),c)
eq(sp.diff(x*x+y*D2,x).subs(x,vert))
eq(x*x+y*D2-phi,(15-14*y)*(x-vert)**2/15)
eq(phi.subs(y,Q(1,2)),Q(1,10))
eq(phi.subs(y,l),c**2)
n=N-1
q=1/((n/N)**2-(1+u)/N-v/sp.sqrt(N))
w=q/(2*N)
eq(2*(n/N)*n*w-1-2*w*(u+sp.sqrt(N)*v),q/N)
print("Paired estimates, optimizer, transitions and all-scale slack checked")
for tag,val in [('c_*',c),('c_*^2',c**2),('lambda_*',l),('ell_*',-2*sp.log(l)),('relative gain in c',sp.sqrt(10)*c-1)]:
    print(tag,sp.N(val,16))
print("PASS", count, "symbolic equalities plus gcd check")
