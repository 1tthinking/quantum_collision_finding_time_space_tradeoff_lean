# Cube-root space at optimal query time by real matrix estimates

Let $p$ be the average success probability of a quantum algorithm finding a collision of a uniform function $[N]\to[N]$. We use the XOR query model of Kewen's `right.tex`, including coherent skips and discarded work. For fixed $p_0,A>0$, a nonnegative integer $a$ and $L=1+\log(2N)$, the conclusion is

$$
 p\ge p_0,\quad T\le A N^{1/3} L^a
 \quad\Longrightarrow\quad
 T=\Omega(N^{1/3}),\qquad S=\Omega\big(N^{1/3}/\log^{O(1)}(2N)\big).
$$

The budgets can vary independently. When $S=T$ is an assumption, the ordinary estimate $Np\le 2T^3$ already suffices for $T\ge1$. The rest of this note addresses the independent-budget question.

This is a **mathematical proof using the recording, sampling and circuit reductions in the paper**. It replaces the analytic strip, contour shift and Fourier cutoff with a single real kernel. The last section describes the extent of the Lean verification. We write $\|\cdot\|_2$ for the Hilbert–Schmidt norm and $\|\cdot\|$ for the operator norm. All implicit logarithmic factors below are powers of $L=1+\log(2N)$.

## 1. The two changes of state

We recall precisely which parts of the paper are used. Set $b=\lceil\sqrt T\rceil$, $\varepsilon^9=(S+b)/T$, $\rho_0=\varepsilon^3$, $m_0=\rho_0 T$ and $K_0=\varepsilon^{-2}$. We can assume $1\le T\le N$ and $\varepsilon<1/2$. The complementary large-$\varepsilon$ case follows from $S+b\ge 2^{-9}T$ and the query bound.

For each interval of $b$ queries, hide addresses independently at a random density in $[\rho_0,2\rho_0]$. Use the paper's matrix $X$ of the initial state, final state and uniformly weighted tagged queries. Work and new discards are rows. Hidden table assignments and old discards are columns. Denote its version with visible entry $k$ replaced by $y$ by $X^{k,y}$. Write $Y_{iy}$ for extraction of the old record $y$ at hidden address $i$. All these matrices include the uniform table weights.

We use three results of `right.tex`.

1. The response lemma gives $Np\lesssim 1+T^2\max J$, where $J$ is the sum of the squared interval responses divided by $b^2$. The bound $J\le 4T$ follows just by counting records.
2. The old-record lemma gives right multipliers $R_{iy}$ with $\|R_{iy}\|^2=O(K_0/N)$ and $\|\sum_i R_{iy}R_{iy}^*\|=O(K_0m_0/N)$ for each $y$. The expected total squared fitting error $\sum_{i,y}\|Y_{iy}-XR_{iy}\|_2^2$ is $\widetilde O(\varepsilon m_0)$. The expected total wrong-sign mass at hidden queries away from $i$ is $\widetilde O(\rho_0/\varepsilon)$. Section 2 below supplies a real-variable replacement for the local transition used in this lemma.
3. For a fresh uniform $y$, put $R=XX^*$, $A_k=X^{k,y}(X^{k,y})^*$ and $M_k=(R+A_k)/2$. Pinch the rows by hidden query sector and sign, pooling the remainder. Write $\mathcal P$ for the pinching. Set $\chi_k=D(R\Vert M_k)+D(A_k\Vert M_k)$ and $d_k=\chi_k-\chi_k^{\mathcal P}$, where the superscript pinches both arguments. The information budget in the paper gives
   $$
   \mathbb E\sum_k\chi_k=\widetilde O(\varepsilon^6 T),
   \qquad \mathbb E\sum_k d_k=\widetilde O(1).
   $$

The key issue is that a single substitute $X'$ must work for every visible $k$. Sections 3–5 prove this for arbitrary noncommuting states, without assuming a joint operator bound on the individual changes.

## 2. An elementary choice of local transition

Here $P=YY^*$, $Q=u^2XX^*$, $u>0$, and $\operatorname{ran}Y\subseteq\operatorname{ran}X$. Maximize over $F$ the real quadratic form

$$
 2\operatorname{Re}\operatorname{Tr}(FP)-\|F\sqrt P\|_2^2-s\|\sqrt Q F\|_2^2 .
$$

A maximizer solves $sQF_s+F_sP=P$. The gap for any candidate $F$ equals $\|(F-F_s)\sqrt P\|_2^2+s\|\sqrt Q(F-F_s)\|_2^2$. In the two eigenbases the maximum has scalar terms $p^2/(sq+p)$ weighted by squared overlaps. Subtract $\operatorname{Tr}(P)/(1+s)$ and integrate against $ds/s$. The answer is $D(P\Vert Q)$ by scalar integration. Zero modes use the support convention.

For $1\le s\le2$ use the output $(1+s)(I-F_s)Y/s$ and average in $s$. This is $XR(u)$ for a bounded right multiplier. Indeed, in the $XX^*,P$ eigenbases take $W_t$ with entries equal to the basis overlaps divided by $t\lambda+p$, using zero on joint zero modes. The multiplier before averaging is $(1+s)u^2 X^*W_{su^2}Y$. The matrix $D_t=X^*W_tY$ satisfies $tX^*XD_t+D_tY^*Y=X^*Y$. Test this identity on a left and right singular vector pair of $D_t$ to get $2\sqrt t\|D_t\|\le1$. Consequently $\|R(u)\|=O(u)$. Substituting $v=u\sqrt s$ expresses the average as the integral of $(1+v^2/u^2)\,2vD_{v^2}$ on $[u,\sqrt2u]$. The bounded integrand and the integral of the weight derivative give a uniform Lipschitz bound. Set $R(0)=0$.

With equal traces, the scalar candidate $I/(1+s)$ produces $Y$. With pinching, restricting the candidate to block diagonal matrices gives precisely the separate fits. With a column partition, restricting the separate candidates to be equal gives the pooled fit. In all three cases, Jensen's inequality and the gap formula bound the squared output change by a constant times the integrated score gap. These gaps are respectively relative entropy, the loss under pinching and the loss under forgetting a block label. Common tag blocks are preserved by the spectral formula. These are all the properties used by the old-record argument, with an absolute factor in the clipping caps.

## 3. One kernel controls both sides of a change

For $x,y>0$ define the continuous kernels

$$
 K(x,y)=\frac{2xy\log(x/y)}{x^2-y^2},\qquad
 H(x,y)=(x/y+y/x)K(x,y)-2.
$$

Their diagonal values are $1$ and $0$. With measure $ds/s$ on $(0,\infty)$, $K$ is the Gram kernel of $x\sqrt s/(s+x^2)$ and $H$ is the squared distance between the functions $x^2/(s+x^2)$ and $y^2/(s+y^2)$. Both formulas follow by integrating rational functions. Write $e_x$ for any real vectors with Gram kernel $K$. Scaling all indices by a common positive number or inverting them preserves the Gram matrix.

Two identities suffice.

$$
 H(x,y)+2-2(y/x)K(x,y)=2\log(x/y),\qquad
 H(x,y)=2(1-K(x,y))+2H(\sqrt x,\sqrt y).
$$

The second identity implies that for $\sum_i a_i=0$,

$$
 \left\|\sum_i e_{x_i}\otimes a_i\right\|^2
 \le -\tfrac12\sum_{i,j}H(x_i,x_j)\operatorname{Re}\langle a_i,a_j\rangle .
$$

Indeed, a squared distance gives a nonpositive quadratic form on centered coefficients, by expanding the square.

**Pinching estimate.** For a state $S$ put $s=\mathcal P S$. Use spectral projections $F_\lambda$ of $S$ and $E_\alpha$ of $s$, using whole eigenspaces so that the $E_\alpha$ respect the blocks. For each pair use $x=\sqrt{\lambda/\alpha}$ and form vector-valued matrices

$$
 D_S=\sum e_x E_\alpha F_\lambda,\qquad
 L_S=\sum x e_x F_\lambda E_\alpha .
$$

We take adjoints componentwise in real feature coordinates. Then $D_S\sqrt S=\sqrt s L_S^*$. For positive definite states $P,Q$, with $p=\mathcal P P$ and $q=\mathcal P Q$, we claim

$$
 \|(D_P-D_Q)\sqrt P\|_2^2+\|(L_P-L_Q)\sqrt p\|_2^2
 \le D(P\Vert Q)-D(p\Vert q).                                      \tag{1}
$$

For the first term the coefficients are centered because the two sums of projection products are both $I$. Apply the preceding bound. In each self term with kernel $H$, equal left projections force the same $\alpha$. Homogeneity removes $\alpha$ from the kernel. Summing $E_\alpha$ then forces equal right projections, so $H$ gives zero.

For each self term with $L_S$ and kernel $K$, the trace forces equal full eigenvalues $\lambda$. The factor $xy$ is $\lambda/\sqrt{\alpha\beta}$. Homogeneity of $K$ allows the sum over $\lambda$ to give $S$. All remaining factors are block diagonal, so $S$ can be replaced under the trace by $s$. Orthogonality now gives the self term $\operatorname{Tr}p$.

For a mixed pair, let the primed projections be those for $Q,q$ with eigenvalues $\mu,\beta$ and $y=\sqrt{\mu/\beta}$. The mixed coefficient for $D$ is

$$
 c=\lambda\operatorname{Re}\operatorname{Tr}(F_\lambda E_\alpha E'_\beta F'_\mu).
$$

The coefficient for $L$ is $(y/x)c$ since $xy\alpha=\lambda y/x$. Also $\sum c=\operatorname{Tr}P$. The bound on the two terms is therefore $\sum c[H+2-2(y/x)K]=\sum 2c\log(x/y)$. Expand the logarithm and sum each unused spectral resolution. This gives exactly the right side of (1).

## 4. A simultaneous correction for all partners

Suppress $k$ for the moment and write $C=\sqrt R$, $A=A_k$, $M=M_k$. Use $r,a,m$ for their pinched versions in the same order $R,A,M$. Define

$$
 U=\sqrt A\,M^{-1/2}-I,\qquad V=\sqrt a\,m^{-1/2}-I.
$$

Both have norm at most $3$ since $A\le 2M$ and $a\le 2m$. Also $\|UC\|_2^2+\|V\sqrt r\|_2^2=O(\chi_k)$ by $\|\sqrt P-\sqrt Q\|_2^2\le D(P\Vert Q)$ for equal traces, applied before and after pinching. This last inequality follows from the scalar inequality with the squared overlaps of the eigenbases.

For a scalar or vector function $h$, write $V[h]$ for $V$ with its $(\mu,\lambda)$ block in the $m,r$ spectral bases multiplied by $h(\sqrt{\mu/\lambda})$. Use the $M,R$ bases for $U[h]$. We first prove

$$
 \|V[e]C-U[e]C\|_2^2+
 \|\sqrt M V[e/x]-U[e]C\|_2^2=O(d_k).                         \tag{2}
$$

Here $e/x$ means the function $x\mapsto e_x/x$. The identity $D_S\sqrt S=\sqrt s L_S^*$ gives

$$
 (V D_M-D_M U)\sqrt M
   =(D_A-D_M)\sqrt A-((L_A-L_M)\sqrt a)^*.
$$

Its adjoint is $(L_M V-U L_M)\sqrt m$ by $U\sqrt M=\sqrt M U^*$ and the corresponding identity for $V$. Apply (1) with $(P,Q)=(A,M)$. Multiplying on the right by $M^{-1/2}C$ or $m^{-1/2}\sqrt r$ costs at most $\sqrt2$. Apply (1) with $(R,M)$ to replace $D_M$ immediately after $V$ by $D_R$ and $L_M$ immediately after $U$ by $L_R$. This bounds the squared norms of

$$
 V D_R C-D_M U C,\qquad L_M V\sqrt r-U L_R\sqrt r
$$

by $O(d_k)$. In the first expression, in each $m,R$ output-input block $(\mu,\lambda)$, send $e_x$ to $e_{\sqrt{\mu/\lambda}\,x}$. In the second, in the $M,r$ blocks send $e_x$ to $e_{\sqrt{\mu/\lambda}/x}$. These operations are isometries by homogeneity and inversion invariance of $K$. Expanding the spectral projections yields (2).

### The two matrix identities

Realize the same $K$ on two positive variables with measure $ds\,du/(su)$ by

$$
 e_x(s,u)=\sqrt 2\,x\,\sqrt{su}\,\frac{e^{-sx}}{x+u},
 \qquad f_x(s,u)=2sx\,e_x(s,u).
$$

Integrate first in $s$ and then in $u$. The three Gram entries are

$$
 \langle e_x,e_y\rangle=K(x,y),\quad
 \langle e_x,f_y\rangle=\frac{2y}{x+y}K(x,y),\quad
 \langle f_x,f_y\rangle=\frac{8xy}{(x+y)^2}K(x,y).
$$

Stack over $k$ the matrices $G_k=V_k[e]$, $F_k=V_k[f]$ and $E_k=F_k C-\sqrt{M_k}V_k[f/x]$. Put $H_0=G^*F$. Then

$$
 H_0+H_0^*=2G^*G,\qquad H_0C-CH_0^*=G^*E-E^*G.               \tag{3}
$$

For the first identity add the two mixed Gram entries in opposite orders. For the second, $\langle e_x,f_y/y\rangle=2K(x,y)/(x+y)$ is symmetric. Thus $H_0 C-G^*E$ is Hermitian, even if $C$ does not commute with any of the block maps.

### The cost of the weighted error

For either $V[h]C$ or $\sqrt M V[h/x]$, the squared norm equals

$$
 \sum_{\mu,\lambda}\lambda\,\|h(\sqrt{\mu/\lambda})\|^2
   \|\Pi^m_\mu V\Pi^r_\lambda\|_2^2.                          \tag{4}
$$

In the trace one can replace $R,M$ by $r,m$ respectively, since the other factors are block diagonal. Spectral orthogonality then gives (4). In particular $\|FC\|_2^2=O(\sum_k\chi_k)$.

Let $D=s\partial_s$ and $W=V[e]C-\sqrt M V[e/x]$. We have $E_k=W-2DW$. Equation (2) controls $\|W\|_2^2$ by $O(d_k)$. To control its derivative, put $e_{x,j}=(sx)^j e_x/j!$. Integration gives

$$
 \|e_{x,j}\|^2=\binom{2j}j/4^j\le1,\qquad
 D e_{x,j}=(j+1/2)e_{x,j}-(j+1)e_{x,j+1}.
$$

Thus $\|D^n e_x\|\le 2^n n!$ by induction, since the absolute coefficient sum increases by at most $2(j+1)$ when the largest index is $j$. By (4), $h_n=\|D^n W\|_2\le 6(2n)^n$ for $n\ge1$. Integration by parts in $ds/s$ makes $D$ skew on these finite combinations. The endpoints vanish by the exponential and the factor $\sqrt s$. Hence $h_j^2\le h_{j-1}h_{j+1}$ and $h_1\le h_0^{1-1/n} h_n^{1/n}$. This also holds if a norm vanishes. Choose $\delta=(2N)^{-12}$ and $n=\lceil\log(6/\delta)\rceil$. Then $h_1\le 2en\max(h_0,\delta)$. Consequently

$$
 \|E\|_2^2=O\left(L^2\left(\sum_k d_k+N^{-20}\right)\right).     \tag{5}
$$

Only scalar moments are needed here. Equivalently, the mixed Gram entry of $e_{x,i},e_{y,j}$ is $\binom{i+j}i x^i y^j K(x,y)/(x+y)^{i+j}$. Its recurrence proves skew symmetry directly.

### Recovering the unweighted change

Take $\ell=40\log(2N)$, $k(t)=K(e^t,1)=t/\sinh t$ with $k(0)=1$. Put $c_\ell=\int_{-2\ell}^{2\ell}k(t)\,dt$ and

$$
 w=c_\ell^{-1}\int_{-2\ell}^{2\ell}e_{\exp(t)}\,dt,\qquad
 a(x)=\langle w,e_x\rangle .
$$

The normalization is bounded below by an absolute positive constant, so $\|w\|=O(L)$. Shifting the integration interval by $\log x$ changes the integral by $O(\ell^2e^{-\ell})$ for $|\log x|\le\ell$, since $k(t)=O(|t|e^{-|t|})$ in the tails. Thus $a(x)$ is within this error of $1$ there, and $|a(x)|=O(L)$ everywhere.

Set $V_k^\circ=V_k[a]$. Contracting the feature coordinate against $w$ in (2) gives

$$
 \sum_k\|V_k^\circ z\|^2\le O(L^2)\|Gz\|^2,\qquad
 \sum_k\|V_k^\circ C-U_k C\|_2^2
 \le O\left(L^2\left(\sum_k d_k+N^{-20}\right)\right).           \tag{6}
$$

For the second bound we used that the squared mass of $UC$ outside $|\log\sqrt{\mu/\lambda}|\le\ell$ is $O(e^{-2\ell})$ per partner. For $\lambda<e^{-2\ell}\mu$ use $\|U\|\le3$ and $\operatorname{Tr}M=1$. For $\mu<e^{-2\ell}\lambda$ write $UC=\sqrt M(M^{-1/2}UC)$ and use $\|M^{-1/2}UC\|\le4$ and $\operatorname{Tr}R=1$.

## 5. The common inverse and the space bound

Set $B=(I+H_0/T)^{-1}$ and $Z_k=V_k^\circ B$. These are block diagonal. By (3), for $z=Bx$,

$$
 \|z\|^2+\|Gz\|^2/T=\operatorname{Re}\langle z,x\rangle.
$$

Thus $B$ is a contraction, $\|GB\|,\|GB^*\|\le\sqrt T$ and $\|GBG^*\|\le T$ by taking $x=G^*v$ for the last bound. It follows from (6) that $\|\sum Z_k^*Z_k\|=O(L^2 T)$. Also

$$
 (I-B)C=BG^*FC/T,\qquad
 BC-CB^*=-B(G^*E-E^*G)B^*/T .
$$

The first identity yields $T\|C(I-B^*)\|_2^2=O(\sum_k\chi_k)$. The second gives $\|G(BC-CB^*)\|_2\le2\|E\|_2$. Split

$$
 Z_k C-U_k C B^*
   =V_k^\circ(BC-CB^*)+(V_k^\circ C-U_k C)B^* .
$$

By (5)–(6) the sum of its squared norms is $O(L^4(\sum_k d_k+N^{-20}))$. These estimates extend to singular states by mixing each state with the same fraction of the maximally mixed state and passing to a convergent subsequence of $B,Z_k$. The information quantities are continuous by their entropy-of-mixture formulas. On the kernel of $M_k$ the input $C$ vanishes, and the regularized factors $\sqrt{A_k}M_k^{-1/2}$ are uniformly bounded.

Write $X=CJ$ by polar decomposition. Put $X'=CB^*J$ and $W_k=U_k X'$. The range of $X'$ lies in the range of $X$, and that of $X'+W_k$ lies in the range of $X^{k,y}$. The common input cost $T\|X-X'\|_2^2$ and the sum $\sum_k\|W_k\|_2^2$ are both $O(\sum_k\chi_k)$. The remaining total $\sum_k\|W_k-Z_kX\|_2^2$ is $O(L^4(\sum_k d_k+N^{-20}))$. This proves the visible-partner lemma with polylogarithmic loss.

To recall the last circuit step, retain ordered pairs with $i$ hidden and $k$ visible, of probability $\Theta(\rho_0)$. Replace the old input by $X'R_{iy}$ and compare it to $(X'+W_k)R_{iy}$. The two exact right-multiplication identities let us subtract the query updates as in the section labelled `sec:combine` in the paper. A wrong tag at another hidden address costs an additional factor $O(\rho_0)$ by averaging over masks conditional on retaining the pair before squaring. The propagators are independent of the mask. The two multiplier caps transfer fresh-label bounds to old labels. The five contributions to $\rho_0 J/m_0=J/T$, up to logarithmic factors, are

| Contribution | Bound |
| --- | --- |
| Input replacement | $\varepsilon+K_0\varepsilon^6$ |
| Endpoints | $K_0\varepsilon^6T/b^2$ |
| Query at $i$ | $K_0\varepsilon^6/\rho_0$ |
| Replacing $W_k$ by $Z_kX$ elsewhere | $\rho_0 K_0$ |
| Remaining wrong tags | $\rho_0/\varepsilon$ |

Each is $O(\varepsilon)$. Hence for some fixed $C_0,d$,

$$
 Np\le C_0 L^d(1+\varepsilon T^3).
$$

For $p\ge p_0>0$, eventually $T\ge1$ by the query bound and $T\le\sqrt N$ by the assumed time bound. Since $1\le\varepsilon T^3$, raising the last display to the ninth power gives

$$
 (Np_0)^9\le (2C_0)^9 L^{9d} T^{26}(S+b)
 \le (2C_0)^9 A^{26} L^{26a+9d} N^{26/3}(S+b).
$$

Thus $S+b=\Omega(N^{1/3}/L^{26a+9d})$. Since $b\le 2N^{1/4}$ eventually, $b L^{26a+9d}=o(N^{1/3})$. Subtraction proves $S=\Omega(N^{1/3}/L^{26a+9d})$.

## Lean verification

The standalone project checks the [query theorem](Collision/CubeRootQuery.lean), the [deduction with logarithmic losses](Collision/CubeRootTilde.lean) and the [combined statements](Collision/CubeRootOptimal.lean). It also proves the full simultaneous partner estimate. The key steps are [pinching (1)](Collision/CubeRootKernelPinching.lean), [spectral transport (2)](Collision/CubeRootKernelTransport.lean), [the commutator (3)](Collision/CubeRootKernelStack.lean), [spectral mass (4)](Collision/CubeRootKernelMass.lean), [the weighted estimate (5)](Collision/CubeRootKernelWeighted.lean) and [the recovered change (6)](Collision/CubeRootKernelContract.lean).

The formal proof uses $\ell=L$, $\delta=\exp(-L)$ and sums the squared tolerances over at most $N$ partners. An additive one inside the loss bound suffices. [`Kernel.partners`](Collision/CubeRootKernelPartners.lean) gives the simultaneous estimate with coefficient $10^9 L^4$ for arbitrary normalized rectangular messages, including singular states. Its proof takes a common limit of bounded right factors and all sector-preserving corrections.

The [physical partner theorem](Collision/CubeRootPhysicalPartners.lean) supplies the simultaneous estimates on an executed XOR interval. The [record budget](Collision/CubeRootTrajectoryFit.lean) applies to the same trajectory, using rank to bound entropy and a mixture of stopped prefixes to count records. The [sign budget](Collision/CubeRootTrajectorySign.lean) charges the cost of forgetting a sampled query address to the information in its label. [Physical.decodes](Collision/CubeRootXorBound.lean) constructs the right multipliers on the physical columns, and [Early.physical](Collision/CubeRootPhysicalLink.lean) establishes the circuit comparison.

The [simulation](Collision/CubeRootSimulation.lean) covers arbitrary address-preserving permutation queries using budgets $3T$ and $4S$. Every report probability is preserved. Thus [collision_tilde](Collision/CubeRootCertificate.lean) needs only eventual constant success and the time bound. The verified logarithmic denominator is $L^{26a+135}$ for time $O(N^{1/3}L^a)$. The proof also covers the paper's $N^{1/3+o(1)}$ time hypothesis in [collision_space_exponent](Collision/CubeRootCertificate.lean).
