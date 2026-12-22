# Step 4.4c — Exact critical asymptotics (working proof)

December 21, 2026. Sol, builder. Review condition EXPOSED.
Maintainer authorization: granted. Source candidate: PR #271,
7739bc48bf3d5da50c5e40e4b9f1034ca0a4010c.
This is an analytical proof and proposed formalization route, not a
kernel-accepted Lean result. Accepted base: d5a3d1bf259319bd023cff9d48d739778793eab2.
PRs #272 and #271 were merged by the maintainer. Four Lean declarations are proof candidates.

## Target (Astra:S4.4-03)

At the fixed constants (alpha,beta,gamma,delta,eta)=(8,1,8,4,1),
lambda=1, for each fixed real s>=0, consider the non-return path
starting at (q(0)^2,1/2+q(0),1/2-q(0)) with q(t)=1/(10+4*(t+s)).
Prove the three limits

    t*(E(t)-1/2) -> 1,
    t*(1/2-A(t)) -> 1,
    exists K>0 such that t^16*C(t) -> K.

The conclusions apply to every trajectory satisfying the same IsPath
hypotheses as Threshold.equal_critical_vanature. In conjunction with
the paired-path existence result, there is such a trajectory for each s.
No universal equal-coupling classification or empirical inference is made.

## Reuse established results

Let x=E-1/2, y=1/2-A, H=x+y=E-A, Z=y-x, and V=H+y^2.
Write c=C and d0=10+4*s. By the cube and moving-region results,

    0<c<=q^2, q<=x,y<=1/2, 0<H<=1, c<=d0^2*q^4,
    V>=H>0, V'<=-V^2/8, c,x,y,V -> 0.

Also c<=E, hence max(E-c,0)=E-c and the scalar equations reduce to

    P=(2+4*y)*x^2
    c'=c*(-8*H-8*A*c)
    x'=y-x-P
    y'=x-y-c
    H'=-P-c
    Z'=-2*Z+P-c.

## Ordering and relative deviation

Initially Z=0. Since P>=2*x^2>=2*q^2>=c, D=-Z satisfies
D'=-2*D+c-P<=-2*D. Applying Return.decay gives D<=0. Thus

    0<=Z<=H, y'=-Z-c<=-Z.

The ratio R=Z/H therefore lies in [0,1]. Differentiating,

    R'=-2*R+(1+R)*P/H+(R-1)*c/H
       <=-2*R+2*P/H
       <=-2*R+8*H,

because 0<=y<=1/2 and x<=H. Return.vanishing_input with k=2 and
b=8*H gives R->0 without any rate assumption. In particular

    x/H=(1-R)/2 -> 1/2, y/H=(1+R)/2 -> 1/2.

## Leading coefficient

The quartic bound and H>=2*q imply c<=d0^2*H^4/16, so c/H^2->0.
The reciprocal G=1/H is differentiable and

    G'=(P+c)/H^2=(2+4*y)*(x/H)^2+c/H^2 -> 1/2.

For every epsilon>0 choose T>=0 beyond which |G'-1/2|<=epsilon.
Apply the derivative comparison or mean-value theorem on [T,t]:

    |G(t)-t/2| <= |G(T)-T/2|+epsilon*(t-T).

Dividing by t and taking t->infinity then epsilon->0 gives G(t)/t->1/2.
Since H>0, t*H(t)->2. Multiplication by the two relative deviations
gives t*x(t)->1 and t*y(t)->1.

## Positive finite asymptotic coefficient (alternative to big-O integration)

At every finite forward time c,H>0. Define

    F=log(c)-16*log(H).

The logarithmic derivative is

    F'=-8*H-8*A*c+16*(P+c)/H
       =-16*Z+8*Z^2/H+64*y*x^2/H+16*c/H-8*A*c.

For 0<=Z<=H<=1, 0<=x,y<=H and 0<=A<=1,

    Z^2/H<=Z; y*x^2/H<=H^2; A*c<=c/H;
    c/H<=d0^2*H^3/16<=d0^2*H^2/16.

The triangle inequality gives the explicit derivative bound

    |F'| <= 24*Z+B*H^2,   B=64+(3/2)*d0^2.

Set M=24*y+8*B*V. Then M>=0, M->0 and

    M'<=-24*Z-B*V^2<=-24*Z-B*H^2<=-|F'|.

Thus F-M is nondecreasing and F+M is nonincreasing on the forward
half-line. They bound one another: F-M<=F+M. The two monotone functions
are bounded by the initial values of the other, so each tends to a
finite real limit by completeness. Since their difference 2*M tends
to zero, both limits are the same L. Squeezing gives F->L.

This proof avoids a separate logarithmic asymptotic expansion,
improper integration, and a pointwise O(t^-2) estimate for x-y.
It also produces the explicit finite-time bracket |F(t)-L|<=M(t).

Exponentiation gives c/H^16=exp(F)->exp(L)>0. Hence

    t^16*c=(t*H)^16*(c/H^16) -> 2^16*exp(L) = K>0.

The factor K is finite and strictly positive. It may depend on the
chosen start/path; uniqueness in the cube gives dependence only on
the fixed shift in this specified family. No equality of K between
distinct shifts follows.

## Lean candidate decomposition

1. Establish normalized rate identities and sign of Z (Return.decay).
2. Establish normalized ratio decay using Return.vanishing_input.
3. General derivative-to-average limit lemma (eventual derivative
   bounds, shifted affine comparisons via Return.decay with rate zero).
4. General bounded-derivative-envelope limit lemma: if M>=0,
   M->0, and M'<=-|F'|, conclude exists L, Tendsto F atTop (nhds L);
   use monotonicity on Ici 0 and completeness.
5. Instantiate these lemmas with the existing region, quartic,
   dissipation and vector convergence results in equal_critical_asymptotics; derive the three
   explicit Tendsto goals and positive coefficient.

Keep numerical checks separate. Require local and GitHub tests, scoped
axiom audits, and independent review before marking any of these
candidate results mechanically verified.

Finite rational examinations: 4,050 states checked; scalar mirrors are separate. These do not certify Lean compilation or numerical integration accuracy. No model equations or canonical status changed.
