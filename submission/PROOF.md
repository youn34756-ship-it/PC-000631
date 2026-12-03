# A proposed nonconstructive disproof of PC-000631

**Research status.** This is a complete paper-proof candidate, written to make the mathematical dependencies auditable. It is not an externally verified solution, and no Lean proof or checker verdict is claimed. The argument does not use a fitted value of the amplitude, a fluctuation hydrodynamic-limit theorem, or a numerical extrapolation. Its conclusion, if the proof survives independent review, is nonconstructive: it rules out a common inverse-kernel amplitude at all distinct interior points, but does not specify an individual pair of points where convergence fails. All the analytic steps used in the argument are given below; the most important new steps are Sections 5--8. The accompanying numerical checks test finite-dimensional identities, not the infinite-volume conclusion.

## 1. Statement and setup

It suffices to take the admissible parameters $K=\lambda=\gamma=1$ and $T_L=2,T_R=1$. We retain a notation $\gamma$ in identities where convenient; in the proof of the counterexample it equals 1, as do $K$ and $\lambda$. The conjecture asks for $c>0$ with

$$\lim_{N\to\infty}N\operatorname{Cov}(e_{\lfloor Nx\rfloor},e_{\lfloor Ny\rfloor})=cL^{-1}(x,y)\qquad(0<x,y<1,\ x\ne y).\tag{1}$$

The energy is the one-sided energy in the question, $e_i=(p_i^2+r_i^2)/2$, $r_i=\sqrt K(q_{i+1}-q_i)$, with $q_0=q_{N+1}=0$ and $r_0$ included in the physical state. The physical Euclidean energy space $\mathcal V_N$ is the subspace of $\mathbb R^{N+1}_r\oplus\mathbb R^N_p$ with $\sum_{i=0}^N r_i=0$; its identity is denoted $I$, its dimension is $2N$. Let $\Pi_N$ be the orthogonal projection onto this space. The symmetric matrix $B_i$ is the compression by $\Pi_N$ of the projection onto $p_i,r_i$. Thus $e_i=Y^TB_iY/2$, $0\le B_i\le I$, $\operatorname{tr}B_i\le2$, and $\sum_{i=1}^N B_i\le I$. All matrix traces, norms and adjoints below are in the physical energy space, unless an ambient embedding is explicitly used.

Write $A$ for the skew Hamiltonian matrix, in stretch and momentum blocks $A=\begin{pmatrix}0&C\\-C^T&0\end{pmatrix}$, where $C$ is the signed incidence matrix, scaled by $\sqrt K$. In particular $C^TC=K L_D$ with $L_D$ the $N$-site Dirichlet discrete Laplacian. The choice of sign of $C$ has no effect on the proof. The boundary damping is $R=\lambda(b_1b_1^T+b_Nb_N^T)$, where $b_i$ is the momentum unit vector. Put $F=A-R$ and let $v_i=(b_i-b_{i+1})/\sqrt2$, $J_i=I-2v_iv_i^T$ for $1\le i<N$. Set

$$\mathcal P_i H=J_iHJ_i^T,\quad D_i=\mathcal P_i-I,\qquad \mathcal B H=FH+HF^T+\gamma\sum_iD_iH.\tag{2}$$

The $I$ in $D_i$ denotes the identity superoperator. Inner products on real symmetric matrices are Frobenius inner products. Throughout, constants in bounds may depend on fixed mechanical parameters, but not $N$.

### 1.1 Gaussian mixture, stability and moment identities

Given the Poisson swap history, the stationary state is a centered Gaussian with random covariance $\Sigma=I+W$, where $W$ is the response to the left bath of unit strength. In general bath temperatures this covariance is $T_R I+(T_L-T_R)W$. To see existence and the bounds, let $U(t,s)$ be the pathwise homogeneous linear propagator, using $F$ between swaps and $J_i$ at swaps. Each factor is a contraction. For each fixed finite $N$, $\|e^{F}\|<1$: equality for a nonzero initial vector would imply vanishing boundary momenta throughout the unit interval, and the fixed-end Hamilton equations then successively imply all momenta vanish and the displacements are linear with both endpoint displacements zero. Unit intervals with no jumps occur with positive independent probability, so the backward propagator tends to zero almost surely, and its expected powers decay exponentially for fixed $N$. The left and right covariance integrals $W=2\lambda\int_{-\infty}^0 U(0,s)b_1b_1^TU(0,s)^Tds$ and its right counterpart sum to $I$ by the dissipative identity (differentiate $U(0,s)U(0,s)^T$ in $s$; at jumps its product is continuous). Hence $0\le W\le I$. Independent Gaussian bath noise gives the asserted mixture. The response evolves as a stationary piecewise deterministic process with drift $FW+WF^T+2\lambda b_1b_1^T$ and jumps $W\mapsto\mathcal P_i W$. Its mean $M=EW$ and centered value $Z=W-M$ satisfy

$$\mathcal B M=-2\lambda b_1b_1^T,\qquad \Delta_i=D_i M.$$

Define the real symmetric matrix map $\mathcal T(H)=E[ZHZ]$. It is Frobenius-self-adjoint, preserves positive semidefinite matrices, and has Frobenius operator norm at most one because $\|Z\|_{\rm op}\le1$. Taking the stationary expectation of the evolution of $ZHZ$ yields the exact identity

$$\mathcal B\mathcal T+\mathcal T\mathcal B^*+\gamma\sum_iD_i\mathcal T D_i=-\mathcal S,\qquad \mathcal S(H)=\gamma\sum_i\Delta_iH\Delta_i.\tag{3}$$

Indeed the continuous terms have the first two drift actions, with the constant centered-drift terms vanishing since $EZ=0$; the jump contribution to $\mathcal T(H)$ is $\mathcal P_i\mathcal T(\mathcal P_iH)-\mathcal T(H)+\Delta_iH\Delta_i$. Expanding $\mathcal P_i=I+D_i$ proves (3), including the synchronous term.

The covariance of quadratic forms is, exactly,

$$\operatorname{Cov}(Y^THY,Y^TGY)=2\operatorname{tr}(H(I+M)G(I+M))+2\langle G,\mathcal T(H)\rangle+\operatorname{Cov}(\operatorname{tr}(HW),\operatorname{tr}(GW)).\tag{4}$$

This follows from conditional Gaussian Wick contraction and total covariance. The later argument must control the last term; it is not discarded a priori.

## 2. Exact reciprocal network and its continuum form

Introduce channels $a=0,\ldots,N$: $u_0=b_1,u_N=b_N,u_i=v_i$ internally, $c_0=c_N=\lambda$, $c_i=2\gamma$ internally. Put $R_d=\sum_a c_au_au_a^T$ and $F_d=A-R_d$. The deterministic damped chain is stable: $R_d$ is positive definite on the momentum subspace, and the cross block $C$ is invertible between momentum and the physical stretch subspace. A vector with no energy loss would therefore be zero. Define positive Gramians

$$X_a=2c_a\int_0^\infty e^{tF_d}u_au_a^Te^{tF_d^T}dt,\qquad G_a=2c_a\int_0^\infty e^{tF_d^T}u_au_a^Te^{tF_d}dt.$$

Each family sums to $I$. Momentum reversal conjugates $F_d$ to $F_d^T$ and changes the sign of every $u_a$. Thus

$$P_{ab}=u_a^T X_bu_a=u_a^TG_bu_a,\quad g_{ab}=c_aP_{ab}=c_bP_{ba},\quad \sum_bP_{ab}=1.$$

The reciprocal network is connected (neighboring channel vectors have nonzero inner product, so their conductance is positive). Let $\theta_0=1,\theta_N=0$, and $\theta_i=\sum_bP_{ib}\theta_b$ internally. Expanding the reflection in (2) gives $M=\sum_b\theta_bX_b$. Define

$$\mathscr D_N(f)=\frac12\sum_{a,b}g_{ab}(f_a-f_b)^2.$$

The network equation is the Euler equation of this energy at fixed endpoints. The normalized current $j_N=\lambda(1-b_1^TMb_1)$ is its minimum, $j_N=\mathscr D_N(\theta)$. In fact for any vector $f$, $X_f=\sum f_aX_a$ obeys

$$\mathscr D_N(f)=\sum_a c_a\|(X_f-f_aI)u_a\|^2.\tag{5}$$

To check (5), take the trace of $X_f$ times its deterministic Lyapunov equation and use $u_a^TX_fu_a=(P f)_a$. For $G_f=\sum f_aG_a$ the same equality holds by momentum reversal. We also use the compression/Jensen bound

$$\|(G_f-f_aI)u_a\|^2\le\sum_b P_{ab}(f_b-f_a)^2,\tag{6}$$

and its analogue for $X_f$. For example the map $h\mapsto(G_b^{1/2}h)_b$ is an isometry, and $G_f$ is its compression of diagonal scalar multiplication by $f_b$.

Put $w_a=(M-\theta_a I)u_a$; internally $u_a^Tw_a=0$. There $\Delta_a=-2(u_aw_a^T+w_au_a^T)$, $\|\Delta_a\|_F^2=8\|w_a\|^2$. It follows in particular that

$$S_N:=\gamma\sum_i\|\Delta_i\|_F^2\le4j_N.\tag{7}$$

### 2.1 Matched friction estimates (only this case is needed)

Take $\lambda=\gamma$ so the deterministic momentum damping is $\gamma L_D$. Set $\ell=N+1$, $a(z)=K+\gamma z$, $k(z)=2\operatorname{arsinh}(z/(2\sqrt{a(z)}))$, $r(z)=e^{-k(z)}$, continued from positive real $z$ to $z=i\omega$; for $\omega>0$ the branch has $|r|<1$. The transfer function between momentum channels is the restriction of $z(z^2+a(z)L_D)^{-1}$. Its scalar Dirichlet image formula is

$$H^{p}_{ij}(z)=\frac{r^{|i-j|}-r^{i+j}-r^{2\ell-i-j}+r^{2\ell-|i-j|}}{\sqrt{z^2+4a}(1-r^{2\ell})}.$$

It follows by solving the scalar difference resolvent with zero values at $0,\ell$ (or verifying the formula in the resolvent equation). For internal bonds $i<j$, taking differences at both ends and using $(1-r)^2/r=z^2/a$ gives

$$H_{ij}(z)=-\frac{z^2}{2a\sqrt{z^2+4a}}\frac{r^{j-i}(1+r^{2i+1})(1+r^{2\ell-2j-1})}{1-r^{2\ell}}.$$

For a left bath and internal bond $j$ the numerator prefactor and powers instead are

$$H_{0j}(z)=\frac{(1-r^2)(1-r)}{\sqrt2\sqrt{z^2+4a}}\frac{r^{j-1}(1+r^{2\ell-2j-1})}{1-r^{2\ell}},$$

and for the two baths,

$$H_{0N}(z)=\frac{(1-r^2)^2}{\sqrt{z^2+4a}}\frac{r^{N-1}}{1-r^{2\ell}}.$$

The signs from choosing a bond orientation are immaterial. The right bath formula follows by reflection. Parseval gives $P_{ab}=c_b\pi^{-1}\int_{\mathbb R}|H_{ab}(i\omega)|^2d\omega$. We record explicit estimates because the limit of the network minimizer and the Poisson correctors below require both bounds:

$$c_1|a-b|^{-5/2}\le g_{ab}\le c_2|a-b|^{-5/2},\qquad a\ne b.\tag{8}$$

Proof: at small positive $\omega$, $k(i\omega)=i\omega/\sqrt K+\gamma\omega^2/(2K^{3/2})+O(\omega^3)$, $\operatorname{Re}k$ is comparable to $\omega^2$, and $d\operatorname{Im}k/d\omega$ is bounded above and below by positive constants. Each prefactor has squared size comparable to $\omega^4$. The propagation length in the direct factor is $d=|a-b|$ up to one. For the upper bound, use $|1-r^{2\ell}|\ge1-e^{-c\ell\omega^2}$ and bound the at most two image factors by 2. The integrand is bounded by $C(\omega^4+\ell^{-2})e^{-c'd\omega^2}$; its integral is $O(d^{-5/2})$ since $d\le\ell$. Away from zero, $|r|$ has supremum strictly below 1, and $|r|=O(|\omega|^{-1})$ at infinity; the $d=1$ integrand is integrable (the bath prefactors decay, and the internal prefactor is multiplied by $r^d$). This part is bounded geometrically in $d$. For the lower bound at large $d$, restrict to $[1/\sqrt d,2/\sqrt d]$. There the direct exponential is bounded below. For any integer $m\ge1$, the set on which $m\operatorname{Im}k$ is within $\eta$ of $\pi+2\pi\mathbb Z$ has relative length at most $C\eta$, uniformly in $m,d$: if this set is nonempty, $m/\sqrt d\ge c>0$; there are at most $C(1+m/\sqrt d)$ arcs, each of length at most $C\eta/m$. Outside the union of at most two such sets, each $|1+r^m|\ge\sin\eta$ (minimize over the radial factor $|r|^m\in[0,1]$), and the retained set has length at least $c/\sqrt d$ by taking $\eta$ small. The denominator is at most 2, so integration of $c\omega^4$ proves the lower bound. For bounded $d$, use a fixed small positive-frequency interval, on which $|1+r^m|\ge1-|r|$ and the other factors are bounded below. This proves (8) including the bath edges.

For distinct interior $x,y$ with $x+y\ne1$, putting $a=\lfloor Nx\rfloor,b=\lfloor Ny\rfloor$ gives

$$N^{5/2}g_{ab}\longrightarrow B(x,y)=\frac{3K^{3/4}}{16\sqrt{\pi\gamma}}\sum_{j\in\mathbb Z}\big(|x-y+2j|^{-5/2}+|x+y+2j|^{-5/2}\big).\tag{9}$$

For completeness: expand the image numerator/denominator into paths of lengths $|a-b|,2\ell-|a-b|,a+b+1,2\ell-a-b-1$ plus multiples of $2\ell$. Rescale $\omega=s/\sqrt N$. For fixed $s>0$ the image sum may be uniformly truncated on compact $s$ intervals away from zero. Distinct limiting path lengths have oscillating relative phases with frequency proportional to $\sqrt N$, so cross integrals vanish by Riemann--Lebesgue, using $\operatorname{Im}k(i s/\sqrt N)=s/\sqrt{KN}+O(N^{-3/2})$ on such intervals. The scaled squared integrand is bounded near zero and infinity on the small-frequency region by $C(s^4+1)e^{-c\delta s^2}$ with $\delta>0$ a lower bound on the normalized direct length. The remaining frequencies are exponentially suppressed in $N$. Each squared path contributes the Gaussian integral of $s^4e^{-\ell'\gamma s^2/K^{3/2}}/(16K^3)$, giving the coefficient in (9). Equal reflected lengths on $x+y=1$ can give extra coherent terms; no limit there is needed for this proof. This exceptional line has Lebesgue measure zero.

Let $\kappa_0=K^{3/4}/(2\sqrt{2\gamma})$ and let $Q$ be the Neumann fractional quadratic form in the question. The even 2-periodic extension, or testing each cosine mode using $\int_0^\infty (1-\cos s)s^{-5/2}ds=4\sqrt\pi/(3\sqrt2)$, gives

$$\frac12\int_{[0,1]^2} B(x,y)(f(x)-f(y))^2dxdy=\kappa_0 Q(f).\tag{10}$$

In particular $Q$ is equivalent, up to constants, to the $H^{3/4}$ seminorm on the interval (constants have zero energy). Its trace-zero restriction is exactly the positive self-adjoint operator $L$ in the question.

### 2.2 Variational convergence and the source marginal

For Lipschitz $f$ sampled at $a/N$, $\sqrt N\mathscr D_N(f)\to\kappa_0 Q(f)$: restrict first to pairs away from the diagonal and endpoints and use (8)--(9) and dominated convergence on the associated grid cells. The near-diagonal portion with $|a-b|\le\delta N$ is at most $C\sqrt\delta$ using $|f_a-f_b|\le C|a-b|/N$. Bath-incident terms are $O(N^{-1})$ after rescaling, by summing $d^{-1/2}$. The remaining boundary strips away from the diagonal have vanishing limiting mass as their width goes to zero.

For an arbitrary grid vector $f$, its linear interpolant $\widetilde f$ satisfies

$$[\widetilde f]_{H^{3/4}}^2\le C\sqrt N\sum_{a<b}\frac{(f_a-f_b)^2}{|a-b|^{5/2}}\le C'\sqrt N\mathscr D_N(f).\tag{11}$$

On each same/neighboring cell the estimate follows by integrating the linear slopes with the kernel $|x-y|^{-5/2}$; it costs at most $C\sqrt N$ times the sum of squared adjacent increments. On separated cells Jensen's inequality for the four endpoint differences and comparability of distances proves the remaining bound. The one-dimensional embedding $H^{3/4}\hookrightarrow C^\alpha$ for $\alpha<1/4$ and fixed endpoint values imply compactness in the uniform norm for bounded rescaled energy. The seminorm controls the full norm after fixing one endpoint (equivalently use the absolutely convergent cosine expansion and weighted Cauchy--Schwarz to bound oscillations). For uniformly convergent interpolants, restricting to interior pairs a positive distance apart and then exhausting these pairs by monotone convergence gives the liminf bound $\liminf\sqrt N\mathscr D_N(f_N)\ge\kappa_0Q(f)$. Recovery sequences are given by sampling smooth functions, then approximating a given form-domain function in the form norm with its cosine truncations and an affine endpoint correction. Trace continuity makes the correction tend to zero; the approximation is uniform. These facts give the needed minimizer convergence, without assuming a dynamical hydrodynamic theorem.

Apply this to the fixed endpoint minimizer $\theta$. Its interpolants converge uniformly to the unique form minimizer with values 1,0:

$$t(x)=\frac12+\frac1{2S}\sum_{m\ {\rm odd}}\frac{\cos(m\pi x)}{(m\pi)^{3/2}},\qquad S=\sum_{m\ {\rm odd}}(m\pi)^{-3/2}.$$

Indeed the endpoint difference is $2\sqrt2\sum_{m\ {\rm odd}}\langle f,\sqrt2\cos(m\pi\cdot)\rangle=1$; Cauchy--Schwarz gives $Q\ge1/(8S)$ with equality at the displayed $t$. The energy convergence yields $\sqrt N j_N\to j_*:=\kappa_0/(8S)>0$. These temperature and current formulas have prior literature precedents.

Define $q_{ab}=c_aw_a^TG_bw_a\ge0$ and $d_a=\sum_b g_{ab}(\theta_a-\theta_b)^2$. Then

$$\sum_b(q_{ab}+q_{ba})=d_a,\qquad \sum_{a,b}q_{ab}=j_N.\tag{12}$$

For the identity, write $E=\sum c_a\theta_au_au_a^T$, $E_2=\sum c_a\theta_a^2u_au_a^T$. The Lyapunov equation $F_dM+MF_d^T=-2E$ gives

$$\sum_a c_aw_aw_a^T=MR_dM-ME-EM+E_2=(F_dM^2+M^2F_d^T)/2+E_2.$$

Contracting with $G_b$ and its adjoint Lyapunov equation yields $\sum_a q_{ab}=c_b(\sum_aP_{ba}\theta_a^2-u_b^TM^2u_b)$. The other marginal is $\sum_bq_{ab}=c_a\|w_a\|^2$. Adding proves (12). Let

$$\nu_N=\frac{\sqrt N}{2}\sum_{a,b}(q_{ab}+q_{ba})\,\delta_{(a/N,b/N)}.$$

Every subsequential weak limit $\nu$ is a finite nonnegative symmetric measure, of mass $j_*$. Its two marginals are both

$$\nu(dx,[0,1])=\tfrac12 e_{\rm src}(x)dx,\qquad e_{\rm src}(x)=\int_0^1 B(x,y)(t(x)-t(y))^2dy.\tag{13}$$

To justify this, the directed energy measures $\sqrt N\sum_{a,b}g_{ab}(\theta_a-\theta_b)^2\delta_{(a/N,b/N)}$ converge on interior regions bounded away from the diagonal by uniform convergence and (8)--(9). Their total mass is $2\sqrt N j_N\to\int e_{\rm src}$, so nonnegativity and exhaustion leave no residual mass at boundaries or the diagonal. Projection gives (13). In particular all bath-incident terms of the rescaled network energy vanish; by (6) $\sqrt N\sum_{a=0,N}c_a\|w_a\|^2\to0$.

The density in (13) is not constant. The odd-mode Riemann sum, using $\int_0^\infty (1-\cos s)s^{-3/2}ds=\sqrt{2\pi}$, gives

$$1-t(x)\sim\frac{\sqrt x}{2\sqrt{2\pi}S}\quad (x\downarrow0).$$

This Riemann sum is justified by the integrable small-argument bound $O(s^{1/2})$ and large-argument bound $O(s^{-3/2})$. Uniformly for $2x\le y\le3x$ and small $x$, the difference $|t(x)-t(y)|\ge c\sqrt x$. With $B(x,y)\ge c'|x-y|^{-5/2}$, this implies $e_{\rm src}(x)\ge c''x^{-1/2}$. On every compact interior interval the density is bounded: the cosine series for $t$ has derivative given by a uniformly convergent sine series there by Dirichlet's test, so the near-diagonal singularity is canceled by the square of a Lipschitz difference, while the separated contribution is bounded. Thus $e_{\rm src}\in L^1$, locally bounded on $(0,1)$, and nonconstant almost everywhere.

## 3. Uniform covariance bound and vanishing of the conditional-mean covariance operator

This section is needed to remove the synchronous term in (3); mere smallness of the deterministic source would not suffice.

For a real symmetric test matrix $H$, let $H_s=e^{s\mathcal B^*}H$. The compensated-Poisson variation-of-constants formula for $Z$ and the martingale isometry give

$$\operatorname{Var}(\operatorname{tr}(HW))=\gamma\sum_i\int_0^\infty E[(\operatorname{tr}(W D_i H_s))^2]ds.\tag{14}$$

Here $\mathcal B$ is stable for finite $N$ by the propagator argument of Section 1.1. The integrands are evaluated at a stationary pre-jump value. In particular the contribution from an initial time tending to minus infinity vanishes. If $D_i H=-2(v_i h^T+h v_i^T)$, $h=(I-v_iv_i^T)H v_i$, its only possibly nonzero eigenvalues are opposite and $\|D_iH\|_F^2=8\|h\|^2$. For $0\le W\le I$, the absolute trace $|\operatorname{tr}(WD_iH)|$ is at most the positive eigenvalue, so its square is at most $\|D_iH\|_F^2/2$. Also

$$\frac{d}{ds}\|H_s\|_F^2=-4\operatorname{tr}(R H_s^2)-\gamma\sum_i\|D_iH_s\|_F^2.$$

Consequently

$$\operatorname{Var}(\operatorname{tr}(HW))\le\tfrac12\|H\|_F^2,\qquad \operatorname{Var}(Y^THY)\le (2T_{\max}^2+1/2)\|H\|_F^2.\tag{15}$$

The second bound follows by total variance and the conditional Gaussian formula, with unit contrast. All linear unit projections have moments bounded uniformly in $N$ and the direction, to every fixed order, since their conditional variances are in $[1,2]$.

We strengthen the first bound to

$$\operatorname{Var}(\operatorname{tr}(HW))\le\epsilon_N\|H\|_F^2,\qquad \epsilon_N\to0.\tag{16}$$

The needed intermediate estimate is

$$\eta_N:=\max_i\sup_{\|h\|\le1}E[(v_i^TZh)^2]\longrightarrow0.\tag{17}$$

Here is a proof that is uniform even for nonlocal $h$.

**Exchange symmetry in local moment limits.** The stationary density is a mixture of nondegenerate Gaussians with uniformly bounded covariance and inverse covariance on the physical space. Thus for each finite $N$ the following entropy calculation is justified by Gaussian tails and differentiating under the mixture. The Hamiltonian drift is divergence-free; each bath contributes the nonnegative dissipation $\lambda T_b\int(\partial_{p_b}\log\rho+p_b/T_b)^2\rho$. At stationarity their sum plus the swap entropy dissipation

$$\frac\gamma2\sum_i\int(\rho(J_i y)-\rho(y))(\log\rho(J_i y)-\log\rho(y))dy$$

is the heat current times $(1/T_R-1/T_L)$, hence $j_N/2$ for temperatures 2,1. This is obtained by integrating the generator against $\log\rho$ and using the endpoint mean energy balance $\lambda(T_L-Ep_1^2)=\lambda(Ep_N^2-T_R)=j_N$. In particular each adjacent swap changes the law by total variation $O(\sqrt{j_N})$, by the relative-entropy Pinsker inequality. Since $j_N\to0$, any fixed finite product of nearby swaps has the same asymptotic invariance. The uniform higher moment bounds imply that expectations of products of up to four unit linear projections are changed by $o(1)$ for such permutations, uniformly over the unit directions, by truncation or Cauchy--Schwarz applied to the difference of laws.

Along any sequence of bulk centers tending away from both ends, pass to a diagonal subsequence on the countably many local second and fourth coordinate moments. The limiting moment functional is invariant under all finite permutations of momenta. It annihilates the Hamiltonian derivation on every finite-support polynomial of degree at most four: stationarity gives this because the finitely many affected swap contributions tend to zero and the boundaries do not act there. It also annihilates the derivations conjugated by the finite permutations. These statements involve only local polynomials and the finite-range infinite-chain Hamiltonian matrix, not an assumed infinite-volume equilibrium state.

For any normalized momentum difference $v$, put $J_v=I-2vv^T$. The identity $A-J_v A J_v=2((Av)v^T-v(Av)^T)$ implies invariance under the finite-rank rotation generator $T_v=(Av)v^T-v(Av)^T$. Invariance under two such derivations implies invariance under their commutator (apply both derivations to polynomials of the same degree). For disjoint adjacent pairs $v=(b_i-b_{i+1})/\sqrt2$, $w=(b_{i+2}-b_{i+3})/\sqrt2$, we have $\langle Av,Aw\rangle=K/2\ne0$, and

$$[T_v,T_w]=-\langle Av,Aw\rangle(vw^T-wv^T).$$

Conjugating this pure momentum rotation by arbitrary finite momentum permutations yields invariance under rotations in the span of any two disjoint normalized pair differences. Thus for any fixed collection of $m$ disjoint pairs containing a prescribed pair, the limiting moments of their orthonormal linear projections are rotation invariant in that $m$-dimensional span. This follows by exponentiating the finite-dimensional derivations on degree-at-most-four polynomials.

Let $R_m^2$ be the sum of squares of those $m$ projections. By (15), $\operatorname{Var}(R_m^2)\le C m$ (also in the limit). Let $\tau$ be their common second moment. Rotation invariance gives $E[(v^TY)^4]=3E[R_m^4]/(m(m+2))$ in the limit. Since $E[R_m^4]=m^2\tau^2+O(m)$ with constant independent of $m$, letting $m\to\infty$ proves $E[(v^TY)^4]=3\tau^2$. But for a centered Gaussian mixture the difference of this fourth moment from three times its second moment squared is exactly $3\operatorname{Var}(v^TWv)$. Thus every fixed local pair difference has vanishing conditional-variance fluctuation, along the original sequence (otherwise select a contradicting moment subsequence). For disjoint pair differences $v,w$, their normalized sum has the same limiting moments by rotation, hence also this concentration. For overlapping differences, one of $v\pm w$ is itself a normalized pair difference (unless they agree up to sign). Polarization therefore gives $E[(v^TZw)^2]\to0$ for any two fixed local pair differences.

**Nonlocal direction.** Along any such bulk sequence of indices take a fixed $2m$-site contiguous momentum block containing the pair $v_i$, with $m$ disjoint pairs $v_1,\ldots,v_m$ in it and $v_1=v_i$. Decompose any unit $h=h_0+h_1$ into its projection onto the block's zero-sum momentum subspace and its orthogonal complement. For fixed $m$, the first part satisfies $\sup_{\|h_0\|\le1}E[(v_1^TZh_0)^2]\to0$ by the just-proved polarization on a finite spanning set of pair differences. All permutations within the block fix $h_1$. The approximate symmetry and the conditional Gaussian formula

$$E[(v_a^TY)^2(h_1^TY)^2]=E[(v_a^T\Sigma v_a)(h_1^T\Sigma h_1)]+2E[(v_a^T\Sigma h_1)^2]$$

show that the second terms on the right are asymptotically equal for all $a$, uniformly for unit $h_1$: the first terms differ by $o(1)$ because $v_a^T\Sigma v_a$ concentrate at their asymptotically common means and $h_1^T\Sigma h_1\le2$. The symmetry error is uniform by the preceding higher-moment bound. Since $v_a^Th_1=0$, these cross terms use $v_a^T W h_1$. Also $\sum_a E[(v_a^T W h_1)^2]\le1$, by orthonormality and $\|W\|_{\rm op}\le1$. Hence the limsup of $\sup_{\|h_1\|\le1}E[(v_1^TZh_1)^2]$ is at most $1/m$. Cauchy--Schwarz with the first part and then $m\to\infty$ gives (17) along bulk sequences. If a sequence of indices satisfies $i/N\to0$ or 1, the uniform network temperature convergence gives $\theta_i\to1$ or 0, respectively. Since $EZ^2\le M-M^2$ (from $W^2\le W$),

$$E[(v_i^TZh)^2]\le v_i^T(EZ^2)v_i\le\theta_i(1-\theta_i)$$

for any unit $h$. Every maximizing subsequence has a further subsequence either with an interior macroscopic center or one of these boundary limits. This proves (17).

Finally, in the rank-two formula in (14), $\operatorname{tr}(WD_iH_s)=-4 v_i^T W h$ with $h\perp v_i$. The expectation of its square is at most $16(\eta_N+\|w_i\|^2)\|h\|^2$, using $E Z=0$ and $M v_i=\theta_i v_i+w_i$. By (5), $\max_i\|w_i\|^2\le j_N/(2\gamma)$. Using the dissipation identity after (14) proves (16) with $\epsilon_N=2\eta_N+j_N/\gamma$.

## 4. Poisson correctors: exact drift with the required continuum limit

For each continuous real $h$ on $[0,1]$, let $f_N$ solve the discrete Dirichlet network Poisson problem

$$N^{3/2}\sum_b g_{ab}(f_{N,a}-f_{N,b})=h(a/N),\quad 1\le a<N,\qquad f_{N,0}=f_{N,N}=0.\tag{18}$$

It minimizes $\sqrt N\mathscr D_N(f)-2N^{-1}\sum_{a=1}^{N-1}h(a/N)f_a$. Testing its equation with $f_N$ and using (11) and the trace-zero Poincare/embedding estimate gives $\sqrt N\mathscr D_N(f_N)\le C_h$ and $\sup_N\|f_N\|_\infty<\infty$. The compactness, liminf and recovery arguments of Section 2.2 show that its interpolant converges uniformly to the unique minimizer of $\kappa_0 Q(f)-2\int hf$ on the trace-zero form domain, i.e.

$$f=(\kappa_0 L)^{-1}h.\tag{19}$$

This is a static variational statement, not convergence of the full microscopic semigroup.

Let $G_{f_N}=\sum_a f_{N,a}G_a$ and $H_{N,f}=G_{f_N}/(2\sqrt N)$. Define $U_{N,h}=N^{-1/2}\sum_{a=1}^{N-1}h(a/N)v_av_a^T$. Expanding the swap reflection in the adjoint generator, the exact Gramian equation gives

$$\mathcal B^* G_{f_N}=2\sum_{a=1}^{N-1}c_a[(P f_N)_a-f_{N,a}]v_av_a^T=-2N^{-3/2}\sum_{a=1}^{N-1}h(a/N)v_av_a^T.$$

Consequently

$$N^{3/2}\mathcal B^*H_{N,f}=-U_{N,h}.\tag{20}$$

The endpoint Gramian terms vanish because the two endpoint values of $f_N$ are zero. No approximation of the drift in this identity is used.

For continuous $f$ define the local multiplication $F_{N,f}=\sum_{i=1}^N f(i/N)B_i$, and $E_{N,f}=F_{N,f}/(2\sqrt N)$, so that $Y^T E_{N,f}Y$ is the normalized weighted energy. The correctors satisfy

$$\frac1{\sqrt N}\|G_{f_N}-F_{N,f}\|_F\to0,\qquad \gamma\sum_i\|D_i H_{N,f}\|_F^2=O(N^{-3/2}).\tag{21}$$

Here are details of the replacement in Frobenius norm. More generally suppose $a_N$ converges uniformly to a continuous $a$ (by interpolation) and $\mathscr D_N(a_N)=O(N^{-1/2})$. Let $G=G_{a_N}$, $\xi_b=(G-a_{N,b}I)u_b$. Equation (5) for $G$ (or (6)) gives $\sum c_b\|\xi_b\|^2=O(N^{-1/2})$; $\|G\|_{\rm op}\le\sup\|a_N\|_\infty$. From its adjoint Lyapunov equation $[A,G]=-\sum_b c_b(u_b\xi_b^T+\xi_bu_b^T)$. Since $\|\sum c_bu_bu_b^T\|_{\rm op}$ is bounded, its Frobenius norm is $O(N^{-1/4})$ by the product bound $\|UV^T\|_F\le\|U\|_{\rm op}\|V\|_F$. The sign reverses for $X_{a_N}$ but the same bound holds. Replace $F_{N,a}$ temporarily by the compressed diagonal multiplication on all stretches including $r_0$ (a bounded rank-one difference); its commutator with $A$ has operator norm $O(\omega_a(1/N))$ because the incidence matrix is local and the physical projection commutes with $A$. For $D=G-F_{N,a}$ it follows that $\|[A,D]\|_F=o(\sqrt N)$ and $\sum_i\|D v_i\|^2=o(N)$, using the uniform convergence of $a_N$ and neighboring samples. The spectrum of $\sum_i v_iv_i^T=\tfrac12 L_{\rm free}$ on momentum space has at most $O(N\sqrt\delta+1)$ eigenvalues below $\delta>0$. Splitting high and low modes, using the operator norm bound on $D$ for the low modes and the previous sum bound divided by $\delta$ for high modes, gives $\|D P_p\|_F=o(\sqrt N)$ (first $N\to\infty$, then $\delta\downarrow0$). Here $P_p$ denotes the momentum projection. Now $D C=D A P_p$ on momentum space has norm $o(\sqrt N)$ by the commutator and the preceding estimate. Since $C^TC=K L_D$ has the same low-mode counting estimate, splitting the singular values of $C$ gives $\|D P_r\|_F=o(\sqrt N)$ on the physical stretch space. The omitted $r_0$ rank-one correction has no effect. This proves the first part of (21) and also

$$N^{-1/2}\|M-F_{N,t}\|_F\to0.\tag{22}$$

For the second part of (21) use $\|D_iG\|_F^2=8\|(I-v_iv_i^T)Gv_i\|^2\le8\|(G-f_{N,i}I)v_i\|^2$ and (5), then divide by $4N$.

## 5. A trace equipartition lemma for the lifted drift

The exact drift (20) is a sum of projections onto momentum differences, not the energy test itself. We prove that this distinction vanishes in the covariance pairing, instead of assuming it.

**Lemma.** Suppose real symmetric matrices $X_N$ satisfy $\sup_N\|X_N\|_{\rm op}<\infty$ and $\|\mathcal B X_N\|_F=o(\sqrt N)$. Then for any continuous $h$,

$$\frac1N\operatorname{tr}\left[\left(\sum_{i=1}^{N-1}h(i/N)v_iv_i^T-\tfrac12F_{N,h}\right)X_N\right]\longrightarrow0.\tag{23}$$

**Proof.** The Frobenius dissipation identity gives $\langle X_N,\mathcal B X_N\rangle=-2\operatorname{tr}(R X_N^2)-\frac\gamma2\sum_i\|D_iX_N\|_F^2$, so $\sum_i\|D_iX_N\|_F^2=o(N)$. We use the elementary bound $\sum_i\|D_iY\|_F^2\le8\sum_i\|Yv_i\|^2\le C\|Y\|_F^2$ for symmetric $Y$. By self-adjointness of $D_i$, this also bounds $\|\sum_iD_iY_i\|_F$ by $C^{1/2}(\sum_i\|Y_i\|_F^2)^{1/2}$. Thus $\|\sum_iD_iX_N\|_F=o(\sqrt N)$. Since $R$ has bounded rank, $\|RX_N+X_NR\|_F=O(1)$. Equation (2) implies $\|[A,X_N]\|_F=o(\sqrt N)$.

Write $X_N=\begin{pmatrix}U&Z'\\(Z')^T&V\end{pmatrix}$. For each fixed $m$, the sum over bulk $i$ of $|V_{i,i+1}-V_{i,i+j}|^2$ is $o(N)$ for $1\le j\le m$: telescope along the row and note that each difference between columns $b,b+1$ with $i\notin\{b,b+1\}$ is an entry of $D_bX_N$, so Cauchy--Schwarz and the fixed number of steps give the claim. Since $\sum_{i,j}|V_{ij}|^2\le C^2 N$, averaging over $j=1,\ldots,m$ gives $\limsup N^{-1}\sum_i|V_{i,i+1}|^2\le2C^2/m$ (the last $m$ rows contribute $O(m/N)$). Letting $m\to\infty$ proves that this nearest-neighbor off-diagonal contribution vanishes. From $v_i^TX_Nv_i=(V_{ii}+V_{i+1,i+1})/2-V_{i,i+1}$ and uniform continuity of $h$, the normalized trace of the momentum-difference lift is therefore asymptotic to $N^{-1}\operatorname{tr}(F^p_h V)$.

The cross block of the Hamiltonian commutator gives $CV-UC=o(\sqrt N)$ in Frobenius norm. Put $K_\delta=(C^TC+\delta I)^{-1}$ for fixed $\delta>0$. Let $F^p_h,F^r_h$ denote the momentum and physical stretch compressed multiplications (include $r_0$ temporarily). Contract the cross-block equality with $K_\delta C^T F^r_h$, whose Frobenius norm is $O_\delta(\sqrt N)$, to get

$$N^{-1}\big(\operatorname{tr}(K_\delta C^TF^r_h C V)-\operatorname{tr}(F^r_h U C K_\delta C^T)\big)=o(1).$$

Locality of $C$ implies $\|F^r_h C-C F^p_h\|_{\rm op}\to0$. Thus the first trace can replace $C^TF^r_h C$ by $C^TC F^p_h$ at normalized error $o(1)$ for fixed $\delta$. The traces of $I-K_\delta C^TC$ and $I-C K_\delta C^T$ on their respective spaces are at most $C(N\sqrt\delta+1)$ by the discrete Dirichlet spectrum (sum $\delta/(\delta+4K\sin^2(k\pi/(2(N+1))))$). As all other factors are bounded in operator norm, replacing these regularized products by identities costs $O(\sqrt\delta)+o(1)$ in normalized trace. Now $\delta\downarrow0$ gives equality of the limiting momentum and stretch weighted traces. Removing the single $r_0$ term costs $O(1/N)$. This proves (23). $\square$

We apply this lemma to $X_N=\mathcal T(G_{g_N})$, for a second Poisson test $g=(\kappa_0 L)^{-1}k$. In fact $\|X_N\|_{\rm op}\le\|G_{g_N}\|_{\rm op}=O(1)$ and (3) yields

$$\|\mathcal B X_N\|_F\le\|\mathcal T(\mathcal B^*G_{g_N})\|_F+\|\mathcal S(G_{g_N})\|_F+\gamma\|\sum_i D_i\mathcal T D_iG_{g_N}\|_F.$$

The three terms are respectively $O(N^{-1})$, $O(N^{-1/2})$ and $O(N^{-1/4})$: use (20) and the bounded operator norm of the unscaled weighted lift for the first, $\|\mathcal S(G)\|_1\le\|G\|_{\rm op}S_N$ for the second, and the adjoint sum bound in the lemma with $\sum\|D_iG\|_F^2=O(N^{-1/2})$ from (21) for the third. (Here $\|\cdot\|_1$ is the trace norm.) Thus the lemma applies. In particular,

$$\langle U_{N,h}-E_{N,h},\mathcal T(H_{N,g})\rangle=o(1).\tag{24}$$

This is the needed replacement of the lifted drift in the true fourth-order stationary equation.

## 6. The weak macroscopic covariance equation

The contribution of $\mathcal T$ to normalized local-energy covariance is the nonnegative symmetric measure

$$\mu_N=\frac1{2N}\sum_{i,j=1}^N\operatorname{tr}(B_j\mathcal T(B_i))\delta_{(i/N,j/N)}.$$

The coefficient equals an expected squared Frobenius norm and is nonnegative. Its marginals are at most $N^{-1}\sum_i\delta_{i/N}$ since $\sum_jB_j\le I$ and $EZ^2\le I$. Choose a subsequence along which $\mu_N\rightharpoonup\mu$ and $\nu_N\rightharpoonup\nu$. These finite nonnegative measures have no boundary atoms by their marginal bounds (13) and the Lebesgue bound for $\mu$. For continuous $f,g$, by definition $\int f(x)g(y)\,d\mu_N=2\langle E_{N,g},\mathcal T(E_{N,f})\rangle$. This bilinear form is bounded on $L^2$ in the limit, by Cauchy--Schwarz with the marginals.

For disjointly supported continuous $f,g$, the full normalized weighted-energy covariance from (4) converges along this subsequence to $\mu(f,g)$. Indeed (22) makes the Wick contraction asymptotic to the corresponding contraction of diagonal multiplication, which is zero for disjoint supports. More explicitly, embed the physical space in the full stretch/momentum coordinates; compressions by $\Pi_N$ differ from uncompressed diagonal multiplication by bounded rank corrections, and (22) gives an $o(\sqrt N)$ Frobenius error after embedding, including the missing constant-stretch direction. In the contraction divided by $N$ these errors tend to zero by Cauchy--Schwarz and the uniform operator bounds. The conditional-mean term vanishes by (16) and polarization, since $\|E_{N,f}\|_F=O(1)$. The same uniform bound (15) controls the full weighted-energy covariance by $C\|f\|_{\ell^2_N}\|g\|_{\ell^2_N}$, where $\|f\|_{\ell^2_N}^2=N^{-1}\sum_i f_i^2$; this will allow replacing sampling conventions in Section 8.

Take the Poisson tests $f=(\kappa_0 L)^{-1}h$, $g=(\kappa_0 L)^{-1}k$. Pair (3) with $H_{N,g},H_{N,f}$ and multiply by $N^{3/2}$. The synchronous term tends to zero. To check this without any decorrelation assumption, (16) gives $E[(u^TZv)^2]\le\epsilon_N$ for any real unit vectors $u,v$ by using the symmetric test $(uv^T+vu^T)/2$. For rank-at-most-two symmetric $D_i H_{N,f},D_i H_{N,g}$, diagonalize both matrices to deduce

$$|\langle D_i H_{N,g},\mathcal T(D_i H_{N,f})\rangle|\le 2\epsilon_N\|D_i H_{N,g}\|_F\|D_i H_{N,f}\|_F.$$

Cauchy--Schwarz in $i$ and (21) therefore make the rescaled synchronous term $O(\epsilon_N)=o(1)$.

The rescaled deterministic source is

$$\begin{aligned}A_N(f,g)&=N^{3/2}\langle H_{N,g},\mathcal S(H_{N,f})\rangle\\
&=\sqrt N\gamma\sum_{i=1}^{N-1}\big[(v_i^TG_{f_N}v_i)(w_i^TG_{g_N}w_i)+(v_i^TG_{g_N}v_i)(w_i^TG_{f_N}w_i)\\
&\hspace{45mm}+2(v_i^TG_{f_N}w_i)(v_i^TG_{g_N}w_i)\big].\end{aligned}$$

By (5)--(6) and (18), $\max_i\|(G_{f_N}-f_{N,i}I)v_i\|=o(1)$, similarly for $g_N$. Use $v_i\perp w_i$ and $\sqrt N\sum_i\|w_i\|^2=O(1)$ to replace the two $v_i^T G v_i$ factors by $f_{N,i},g_{N,i}$ and drop the mixed term with total error $o(1)$. Since $c_i=2\gamma$ internally, the result is $\sqrt N\sum_{i,b}q_{ib}(f_{N,i}g_{N,b}+g_{N,i}f_{N,b})/2$ up to $o(1)$. Add the endpoint rows with error $o(1)$ by the vanishing endpoint energy established after (13). Uniform convergence of the Poisson tests now gives

$$A_N(f,g)\to\nu(f,g).$$

Finally (20) identifies the two rescaled drift terms exactly, and (24), Frobenius replacement (21), and $\|\mathcal T\|_{F\to F}\le1$ identify their limits. In full detail the stationarity equation after multiplying by $N^{3/2}$ is

$$\langle U_{N,k},\mathcal T(H_{N,f})\rangle+\langle H_{N,g},\mathcal T(U_{N,h})\rangle=A_N(f,g)+o(1).$$

The left side tends to $(\mu(f,k)+\mu(h,g))/2$. Therefore

$$\boxed{\mu(\kappa_0 Lf,g)+\mu(f,\kappa_0 Lg)=2\nu(f,g)}\tag{25}$$

for all Poisson-resolvent tests from continuous $h,k$. The equality uses neither a preassigned continuum noise nor a dynamical convergence theorem for four moments. The exact nonconstant source marginal (13) survives in this weak equation.

## 7. Continuity of the limiting covariance kernel

The form $Q$ on $H^{3/4}(0,1)$ has the positive jump-kernel representation (10). Let $L_0$ be the unrestricted Neumann fractional operator and $L$ the operator restricted to zero traces at both endpoints. The latter is strictly positive by the trace-zero Poincare inequality, has compact resolvent by Sobolev compactness, and admits an orthonormal real eigenbasis $\phi_n$ with eigenvalues $\ell_n>0$. Its eigenfunctions are continuous and vanish at the endpoints. The spectral span is dense in the trace-zero form norm and therefore approximates every compactly supported smooth function uniformly.

Write $p_s(x,y)$ for the heat kernel of $e^{-sL}$. It is nonnegative and is dominated by the heat kernel $p_s^0$ of $e^{-sL_0}$. Here are sufficient details to avoid assuming a particular boundary-process interpretation. The jump-kernel form is Markovian, and the positive/negative-part test in the resolvent equation gives positive resolvents of both operators. For the same nonnegative forcing let $u$ be the trace-zero resolvent and $v$ the unrestricted resolvent at a positive spectral shift. The function $(u-v)_+$ belongs to the trace-zero form domain because $u$ has zero trace and $v\ge0$. Subtract the two variational equations and test against it. The inequality $Q(u-v,(u-v)_+)\ge Q((u-v)_+)$ (from the pointwise monotonicity of positive parts in the jump representation) implies $(u-v)_+=0$. The domination of semigroups follows by the resolvent product formula. The positive semigroup is sub-Markovian, also by comparison to $L_0$.

For any $s>0$, $e^{-sL/2}:L^2\to H^{3/4}$ is bounded by the spectral theorem and the form-norm equivalence. Sobolev embedding into $C^\alpha$, $\alpha<1/4$, shows that each evaluation of this operator is represented by an $L^2$ vector, depending continuously in $L^2$ on the evaluation point. The inner product of two such vectors gives a jointly continuous kernel $p_s$ for $e^{-sL}$. The corresponding unrestricted kernel is continuous by its absolutely convergent cosine series. Positivity and domination of operators thus give $0\le p_s(x,y)\le p_s^0(x,y)$ pointwise by testing against nonnegative functions and continuity.

We use two elementary bounds for $0<s\le1$:

$$\sup_{x,y} p_s(x,y)\le C s^{-2/3},\qquad \sup_{x\in I,\ |x-y|\ge d}p_s(x,y)\le C_{I,d}\quad(d>0),\tag{26}$$

for compact interior intervals $I$. Indeed let $k_s(z)=\tfrac12\sum_{m\in\mathbb Z}e^{-s(\pi|m|)^{3/2}}e^{im\pi z}$ be the periodic kernel. The cosine expansion gives $p_s^0(x,y)=k_s(x-y)+k_s(x+y)$. Summing the absolute coefficients, or comparing to their integral, gives the first bound. Away from $2\mathbb Z$, summation by parts gives $|k_s(z)|\le C/|1-e^{i\pi z}|$ uniformly in $s$ since the total variation of the coefficients over the integer line is 2. For $x\in I$ and $|x-y|\ge d$, both arguments stay a fixed distance from $2\mathbb Z$, giving the second bound. For $s\ge1$ there is a uniform bound $p_s(x,y)\le C e^{-\ell_1(s-1)}$, by factoring the semigroup through $e^{-L/2}$ and using its uniformly bounded $L^2$ evaluation vectors.

Every eigenfunction is a permissible Poisson test in (25): use the continuous right-hand side $h=\kappa_0\ell_n\phi_n$. Thus

$$\kappa_0(\ell_m+\ell_n)\mu(\phi_m,\phi_n)=2\nu(\phi_m,\phi_n).\tag{27}$$

This determines $\mu$ as a measure, and gives the following representation on the open square:

$$\boxed{\mathcal C(x,y)=\frac{2}{\kappa_0}\int_0^\infty\int_{[0,1]^2}p_s(x,a)p_s(y,b)\,\nu(da,db)\,ds.}\tag{28}$$

To verify all assertions, first define the nonnegative kernel by this integral. Its integral on the square is finite, by sub-Markovianity for small $s$ and the exponential bound for large $s$. It satisfies (27) by Fubini and the heat evolution of eigenfunctions. (Fubini for signed eigenfunctions is justified by their boundedness and the same total-integral estimate.) The span of the eigenfunctions is uniformly dense in the compactly supported continuous tests after first approximating by smooth compactly supported tests; the form-norm density gives uniform convergence for each such smooth test. Products of these tests determine finite measures in the interior square (for example by uniform approximation on compact rectangles). Both $\mu$ and the integral kernel measure assign zero mass to the boundary, so (27) proves $\mu(dx,dy)=\mathcal C(x,y)dxdy$.

The kernel in (28) is jointly continuous at every interior pair, including the diagonal. Fix compact interior intervals containing $x,y$. The first marginal of $\nu$ is the locally bounded integrable density $e_{\rm src}/2$ in (13). Consequently $\int p_s(x,a)\nu(da,[0,1])$ is uniformly bounded for $0<s\le1$ and for $x$ in the first compact interval: split $a$ into a slightly enlarged compact interval, where the density is bounded and the kernel has integral at most one, and its complement, where the separated bound in (26) applies. Multiplying this bound by $\sup_b p_s(y,b)$ shows that the time integrand in (28) is $O(s^{-2/3})$ uniformly on compact interior rectangles. This is integrable at zero. Large time is controlled exponentially; at each positive time the integrand is continuous by the kernel continuity and finiteness of $\nu$. Dominated convergence proves the asserted joint continuity. The kernel $L^{-1}(x,y)=\int_0^\infty p_s(x,y)ds$ is itself continuous (the uniform bound $s^{-2/3}$ and the large-time bound suffice). No diagonal singular mass is left in $\mu$.

## 8. From the conjecture's pointwise limit to contradiction

One cannot simply exchange the limit in (1) with a double integral. Pointwise convergence of grid values can coexist with concentrated moving peaks. We avoid that unjustified step by a Baire-category argument using the continuity just proved.

Fix the subsequence on which $\mu_N,\nu_N$ converge. Suppose (1) is true, with a fixed $c$. On the open off-diagonal square remove all rational coordinate lines, giving the space

$$\Omega=\{(x,y):0<x,y<1,\ x\ne y,\ x\notin\mathbb Q,\ y\notin\mathbb Q\}.$$

It is a $G_\delta$ subset of a complete metric space (and is itself completely metrizable), hence is a Baire space. For each $N$ define the grid function $k_N(x,y)=N\operatorname{Cov}(e_{\lfloor Nx\rfloor},e_{\lfloor Ny\rfloor})$. For the finitely many initial sizes where a floor index is zero set $e_0=0$ as a convention; this has no effect on any fixed interior limit. Each $k_N$ is continuous when restricted to $\Omega$, since grid discontinuities lie on rational coordinate lines. The assumed pointwise limit implies that every point of $\Omega$ has bounded $|k_N|$ along the chosen subsequence. The closed sets (relative to $\Omega$)

$$A_m=\bigcap_{N\ {\rm in\ subsequence}}\{(x,y)\in\Omega:|k_N(x,y)|\le m\},\quad m\in\mathbb N,$$

cover $\Omega$. By Baire, the union of their relative interiors is dense in $\Omega$: apply Baire on any nonempty relative open subset. Each relative interior contains relative intersections with open rectangles away from the diagonal. In any such rectangle the sequence is uniformly bounded off the rational lines, which are Lebesgue null. Choose arbitrary smooth tests $f,g$ compactly supported in its two interval sides, chosen disjoint. Dominated convergence there and the assumed limit (1) give

$$\lim_N\int\int f(x)g(y)k_N(x,y)dxdy=c\int\int f(x)g(y)L^{-1}(x,y)dxdy.$$

On the other hand, the left side is the normalized weighted-energy covariance in Section 6, up to an $o(1)$ sampling error. In fact the integral uses cell averages of $f,g$ instead of their samples at $i/N,j/N$, and the normalized $\ell^2_N$ distances between those weights tend to zero by uniform continuity. The uniform quadratic-form variance bound (15) proves the error estimate by Cauchy--Schwarz. The absent endpoint cell is irrelevant since the supports are interior. Hence the same limit is $\mu(f,g)=\int f(x)g(y)\mathcal C(x,y)dxdy$ by Section 6. Since both kernels are continuous, this proves $\mathcal C(x,y)=cL^{-1}(x,y)$ throughout each such open rectangle. Their union is dense in the off-diagonal square (the irrational-coordinate space is dense there). Continuity now yields equality at every interior off-diagonal point and, by continuity or by the zero Lebesgue measure of the diagonal, equality of the two kernel measures. In particular, (27) becomes

$$\nu(\phi_m,\phi_n)=\kappa_0 c\,\delta_{mn}.$$

The products of the eigenfunctions determine the interior measure as above, and $\nu$ has no boundary mass. We obtain

$$\nu(dx,dy)=\kappa_0 c\,dx\,\delta_x(dy).\tag{29}$$

But (13) says the first marginal of this same measure is $e_{\rm src}(x)dx/2$, which is nonconstant and is bounded below by a positive multiple of $x^{-1/2}$ near zero. This contradicts (29). Consequently the universal inverse-kernel pointwise limit (1) is impossible if all the steps of this argument hold.

This proof is nonconstructive: for the single fixed admissible parameter choice, no one amplitude works for all distinct interior pairs. It is not a claim that every individual pair has a limit, nor a claim about the uniqueness of $\nu$, nor an explicit formula for the actual stationary long-range kernel. It does not infer failure just from a raw nonuniform microscopic source. The steps linking that source to the actual stationary measure are the Poisson corrector (18)--(21), the lifted-drift trace replacement (23)--(24), the controlled synchronous term, the continuous limit kernel, and the Baire argument. These are the main points for an independent proof audit.

## 9. Reproduction, status, and references

Run `OPENBLAS_NUM_THREADS=1 python audit.py` in this directory (NumPy and SciPy). It solves the finite network, then independently builds the stationary covariance of all symmetric quadratic response coordinates for small chains. It checks the exact matrix map equation, exact scaled Poisson-test balance, source marginal identity and corrected-test drift, and computes larger-chain diagnostics for the corrected tests and their source projection. The maximum residuals and convergence diagnostics are in `audit_log.txt` and `audit_results.csv`. These are floating-point checks of finite identities only. No finite numerical calculation is used to conclude the contradiction. A factor of $1/\sqrt N$ was caught and corrected in the audit program's initial test of the scaled balance; the formula in Sections 4 and 6 includes it. The stored log is from the corrected run.

This argument uses standard facts about fractional Sobolev embedding, compact self-adjoint forms, Pinsker's inequality, Baire category, finite-dimensional Lie derivations, and martingale isometries. It does not yet have an independent mathematician's verification, a comprehensive priority search, or a Lean formalization. In particular the novel limiting argument should be audited before publication or a claim of a solved benchmark.

- Aritra Kundu, Cedric Bernardin, Keji Saito, Anupam Kundu and Abhishek Dhar, *Fractional diffusion equation description of an open anomalous heat conduction set-up*, arXiv:1808.10870, Section 4.4, Eq. (57) in v1. Original inverse-kernel conjecture: https://arxiv.org/abs/1808.10870 .
- OpenRSI Physics Commons PC-631, official catalog statement: https://openrsi.foundation/openrsi-physics/#commons/p/PC-631 .
- Yohtaro Soga, partial result and supplementary kernel construction, Physics Commons issue #17: https://github.com/OpenRSI-Foundation/physics-commons/issues/17 . This prior submission explicitly leaves the microscopic covariance limit open. It overlaps with the Gaussian-mixture and temperature-reduction ideas; no priority claim is made for those ideas or the mean temperature/current formulas.
- Bernardin, Kannan, Lebowitz and Lukkarinen, *Harmonic systems with bulk noises*, arXiv:1110.5432, for related Gaussian-mixture and reservoir methods in velocity-flip models. https://arxiv.org/abs/1110.5432 .
