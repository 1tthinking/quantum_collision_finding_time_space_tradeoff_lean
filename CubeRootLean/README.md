# Cube-root space at optimal query time

[Final theorems](Collision/CubeRootCertificate.lean) · [Algorithm and query model](Collision/Query.lean) · [Proof notes](SimplerProof.md) · [Verification](VerifyCubeRoot.lean)

**Lean proves the time and space bounds for every algorithm family in the finite-dimensional query model.** The oracle is a uniform function $[N]\to[N]$. The algorithm must report two distinct inputs having the same output, with average success at least a fixed $p_0>0$ for all sufficiently large $N$.

Let $L=1+\log(2N)$. For each fixed nonnegative integer $a$ the verified implication is

$$
T=O(N^{1/3}L^a)
\quad\Longrightarrow\quad
S=\Omega\left(\frac{N^{1/3}}{L^{26a+135}}\right),
\qquad T=\Omega(N^{1/3}).
$$

The time and space budgets vary independently. The logarithmic exponent is a sufficient bound. Its optimality is unknown.

| Theorem in $\,\mathrm{Collision}$ | Result |
| --- | --- |
| [collision_tilde](Collision/CubeRootCertificate.lean) | $T=\widetilde O(N^{1/3})$ implies $S=\widetilde\Omega(N^{1/3})$ and $T=\Omega(N^{1/3})$. |
| [collision_space_tilde](Collision/CubeRootCertificate.lean) | Gives the explicit power $26a+135$. Lean writes the lower bound as $N^{1/3}/L^{26a+135}=O(S)$. |
| [collision_optimal_space](Collision/CubeRootCertificate.lean) | For fixed $p_0,A>0$, there is a uniform $c>0$ such that $N\ge 2$, $1\le T\le A N^{1/3}$ and success at least $p_0$ imply $S\ge cN^{1/3}/L^{135}$ and $T\ge (p_0/2)^{1/3}N^{1/3}$. |
| [collision_space_exponent](Collision/CubeRootCertificate.lean) | Under the paper's subpolynomial time overhead, $T\le N^{1/3+o(1)}$ implies $S\ge N^{1/3-o(1)}$. |
| [collision_tradeoff](Collision/CubeRootCertificate.lean) | Proves the finite ninth-power inequality below, before any optimal-time assumption. |

## Scope and provenance

The [algorithm](Collision/Query.lean) has an accessible register of dimension at most $2^S$ and $T$ oracle slots. For $T>0$ the address register is charged to space. Each query is an address-preserving permutation controlled by the oracle value, with a possible coherent skip. Between queries the algorithm can use arbitrary oracle-independent finite Kraus instruments. Unreported outcomes can reduce the trace. Inaccessible histories cannot be reused. The [success probability](Collision/Theorem11.lean) averages over the oracle table and accounts for all reported outcomes.

The mathematical argument comes from Kewen's `Kewen/right.tex`. The Lean proof uses the recording argument and a real-kernel proof of the matrix estimates, described in [SimplerProof.md](SimplerProof.md). It also proves a reduction covering the broader query model.

This standalone Lake project is named `collision_cuberoot`. It has its own copy of the shared foundations, root module, manifest, source tree and build directory. The earlier 128 project is separate.

## The finite tradeoff

Set $b=\lceil\sqrt T\rceil$ and $\varepsilon=((S+b)/T)^{1/9}$. Write $p$ for the actual average success. For $N\ge2$ and $T\ge1$, [collision_success_estimate](Collision/CubeRootCertificate.lean) and [collision_tradeoff](Collision/CubeRootCertificate.lean) prove

$$
Np\le C L^{15}\varepsilon T^3,\qquad
(Np)^9\le (CL^{15})^9T^{26}(S+b)
$$

with the absolute constant [tradeConstant](Collision/CubeRootSimulationCost.lean). Substituting $T=O(N^{1/3}L^a)$ gives $N^{9-26/3}=N^{1/3}$ and a logarithmic denominator of degree $26a+135$. The block length is eventually negligible, since the time cap implies $T\le\sqrt N$ eventually. [The asymptotic argument](Collision/CubeRootTilde.lean) checks that the logarithmic losses do not prevent subtracting $b$. The [finite version](Collision/CubeRootTradeoff.lean) absorbs $b$ using the earlier lower bound.

## The circuit argument

The [XOR tradeoff](Collision/CubeRootXorBound.lean) constructs the old records, decodes them, proves the physical comparison and supplies the simultaneous partner estimate. The [simulation](Collision/CubeRootSimulation.lean) replaces each general permutation query by three XOR slots while preserving every report probability for every fixed oracle. It uses at most $4S$ space. A disabled slot allows preparation before the first enabled call. The two enabled calls load and erase the response around the controlled permutation. For $3T>N$ the probability cap suffices. [SimulationCost](Collision/CubeRootSimulationCost.lean) checks the constants.

The proof spends four logarithmic powers on the simultaneous partner estimate and one more on the mean information. The interval reduction cubes this factor. The ninth power in the tradeoff gives $9\cdot 3\cdot 5=135$.

| Part of the argument | Lean source |
| --- | --- |
| Readout and coherent response on full intervals | [Response](Collision/CubeRootResponse.lean), [Intervals](Collision/CubeRootIntervals.lean) |
| Propagation of errors and averaging conditional on a retained pair | [Forcing](Collision/CubeRootForcing.lean), [MaskLaw](Collision/CubeRootMaskLaw.lean), [Comparison](Collision/CubeRootComparison.lean) |
| XOR in a Walsh basis, one-bit sign tags and the two readouts | [Walsh](Collision/CubeRootWalsh.lean), [Xor](Collision/CubeRootXor.lean), [Phase](Collision/CubeRootPhase.lean), [SignTape](Collision/CubeRootSignTape.lean) |
| Work rank, trace and entropy with an unreported failure outcome | [Rank](Collision/CubeRootRank.lean), [Weights](Collision/CubeRootWeights.lean), [Flag](Collision/CubeRootFlag.lean) |
| Information lost on measuring the hidden sectors | [Pinching](Collision/CubeRootPinching.lean), [Strong subadditivity](Collision/CubeRootSSA.lean), [Convexity](Collision/CubeRootConvex.lean), [Loss](Collision/CubeRootLoss.lean) |
| A common mask bias controlling both information costs | [Thinning](Collision/CubeRootThinning.lean), [Joint sampling](Collision/CubeRootJoint.lean), [Circuit budget](Collision/CubeRootCircuit.lean) |
| From individual fit estimates to the interval bound | [Fits](Collision/CubeRootFits.lean), [Matrix estimates](Collision/CubeRootEstimates.lean), [Error scales](Collision/CubeRootScales.lean) |

For a block admitting a sign basis, `circuit_budget` gives one bias in $[\varepsilon^3,2\varepsilon^3]$ with $\mathbb E[\chi_*/2]\le16\log(2N)\varepsilon^6 T$ and $\mathbb E[d_*/2]\le48\log(2N)$. This step uses no hypothesis on the changes of state. The sign representation is proved for reindexed XOR queries with $2^w\le 2N$, including coherent skips. The general circuit model also admits other permutations.

### Stable local transitions

The construction here uses a resolvent and an average over a bounded real interval. This gives a different proof of the local estimates in the paper, with explicit absolute constants. In the namespace `Collision.CubeRoot.LocalFit`, write $Q=XX^*$ and $P=YY^*$. The matrix $F_s$ solves

$$
s Q F_s + F_s P = P.
$$

[The spectral construction](Collision/CubeRootSylvester.lean) takes the reciprocal to be zero on joint zero modes. [Completing the square](Collision/CubeRootVariational.lean) bounds a weighted squared error by the deficit in a quadratic optimization problem. [Integrating the optimal score](Collision/CubeRootRelative.lean) gives relative entropy with the trace correction. The proof includes the support conditions and zero-probability cases.

The same multiplier `average X Y u` is used in all three estimates. Its norm is at most $\sqrt{3}u$, and changing the scale costs at most $13|u-v|$ in operator norm. The constant in the norm bound is absorbed by the clipping caps.

| Lean theorem | Checked conclusion |
| --- | --- |
| [average_equal](Collision/CubeRootEqual.lean) | At the trace-matching scale the squared fitting error is at most eight times the scaled relative entropy. |
| [average_tag](Collision/CubeRootAveragePinch.lean) | A left map respecting the tag gives a comparison at cost at most eight times the loss under pinching, provided adding the tag leaves the two measured Gram matrices unchanged. |
| [average_forget_pool](Collision/CubeRootAverageForget.lean) | The sum of squared errors between separate and pooled fits costs at most eight times the relative entropy lost on forgetting the block. |
| [average_forget_info](Collision/CubeRootForgetInfo.lean) | Summing this last bound over the labels gives the conditional information expression, including null blocks. |

### Records and query signs

[record_fit_scaled](Collision/CubeRootRecordFit.lean) constructs the maps diagonally over the observed strings. At each label the scaled maps have individual and joint squared caps $3K$ and $3Km$. The fitting error is bounded by eight times the sum of information and clipped target mass. [recordBadMass_scaled](Collision/CubeRootBadMass.lean) applies the list count and two exceptional-event bounds. [prefix_bad_mass](Collision/CubeRootPrefixFit.lean) supplies its measurement identities for the compressed prefix.

[algorithm_prefix_fit](Collision/CubeRootAlgorithmEstimates.lean) is an unconditional estimate for a prefix with the work register and initial data of the algorithm. For $0<\varepsilon\le 1/2$, $m=\varepsilon^3 T$, and mask density $0\le\rho\le 2\varepsilon^3$, the mean squared fit error for the unsampled records is at most $8200 (1+\log(2N))\varepsilon m$. This follows from [the sampling identity and work entropy bound](Collision/CubeRootPrefixBudget.lean). The message at this step contains the work at the cut. The paper also uses a larger message containing the two endpoints and a coherent choice of one tagged query.

[prefix_sector_budget](Collision/CubeRootPrefixSector.lean) bounds the expected sector loss at the cut by $6\rho\log(2N)/\varepsilon$ when $1/N\le\rho\le 1$ and there are at most $4N^3$ active sector labels. The corresponding theorem `prefix_tag_budget` gives $48\rho\log(2N)/\varepsilon$ assuming the retained columns determine the sign.

For a physical sign determined by the column, [sampled_tag](Collision/CubeRootSampleBudget.lean) bounds the wrong-sign mass by eight times the sector entropy divided by the sampling range. If the address was sampled, [sample_tag](Collision/CubeRootSampleTag.lean) bounds the change to a pooled fit on one group by the sum of a classical three-step information cost and a conditional information cost. This is a local comparison at a fixed group and fixed remaining records.

### Visible partners

[Single partner](Collision/CubeRootPartnerSingle.lean) uses the other term of the same quadratic score. The adjoint fit gives an exact right multiplication of the changed message. Its energy is bounded by 36 times the fair-coin information. Its squared distance to a sector-preserving approximation is bounded by 36 times the fair-coin loss. [xor_partner_estimates](Collision/CubeRootAlgorithmEstimates.lean) obtains both averaged estimates for the same mask law on actual tagged interval states of an XOR algorithm, with no `HasFits` hypothesis.

[simultaneous_residual](Collision/CubeRootSimultaneous.lean) constructs the common input and imposes the joint squared operator cap $T$. Write $G$ for the stacked sector maps, $H=G^*G$ and $C=\sqrt{XX^*}$. The theorem exposes a residual $E$ satisfying $HC-CH=G^*E-E^*G$ and charges an extra $8\|E\|_2^2$ in the error estimate. [simultaneous_commuting](Collision/CubeRootSimultaneous.lean) discharges it when $H$ commutes with $C$. The paper uses a more general weighted stack for noncommuting states. [Midpoint construction](Collision/CubeRootMidpoint.lean), [comparison algebra](Collision/CubeRootPartnerCompare.lean), [common inverse](Collision/CubeRootResolvent.lean) and [transfer to the message](Collision/CubeRootPartnerMidpoint.lean) formalize parts of that route.

### Real-variable proof for noncommuting states

[SimplerProof.md](SimplerProof.md) gives a mathematical argument for independent budgets using the paper's recording and sampling results. Its central identity is

$$
\langle e_x,f_y\rangle=\frac{2y}{x+y}\langle e_x,e_y\rangle.
$$

Adding the identity with the indices exchanged gives the real part of the matrix needed for the inverse. Dividing by $y$ gives a symmetric kernel and hence the second matrix identity. These calculations replace the matrix contour shift. The scalar estimates use real integration and Cauchy–Schwarz.

| Checked step | Lean source |
| --- | --- |
| Rational kernels and the coefficient comparison | [Identities](Collision/CubeRootKernelLoss.lean), [Integrals](Collision/CubeRootKernelIntegral.lean), [Cross terms](Collision/CubeRootKernelCross.lean) |
| Pinching estimate (1) for positive definite matrices | [Resolutions](Collision/CubeRootResolution.lean), [Block projections](Collision/CubeRootSpectralPinch.lean), [Self terms](Collision/CubeRootKernelSelf.lean), [Centering](Collision/CubeRootKernelSigned.lean), [Logarithmic terms](Collision/CubeRootSpectralLog.lean), [Norms](Collision/CubeRootKernelNorm.lean), [Estimate](Collision/CubeRootKernelPinching.lean) |
| Real features for every finite set of positive ratios | [Moments](Collision/CubeRootKernelMoment.lean), [Finite realization](Collision/CubeRootKernelGram.lean) |
| Two matrix identities and the common inverse | [Stack](Collision/CubeRootKernelStack.lean), [Recovery](Collision/CubeRootKernelRecovery.lean) |
| Growth and interpolation of the error | [Normalized moments](Collision/CubeRootKernelDerivative.lean), [Interpolation](Collision/CubeRootInterpolation.lean), [Skew recurrence](Collision/CubeRootKernelError.lean) |
| Recovering the unweighted change | [Decay](Collision/CubeRootKernelTail.lean), [Window](Collision/CubeRootKernelWindow.lean), [Weighted sum](Collision/CubeRootKernelSum.lean), [Functional](Collision/CubeRootKernelFunctional.lean), [Average](Collision/CubeRootKernelAverage.lean) |

The theorem [`Kernel.window_partner`](Collision/CubeRootKernelAverage.lean) constructs the features, a common input and all the changed messages for any positive spectral ratios and sector-supported matrix coefficients. At window width $\ell\ge1$ it proves the joint bound $\|\sum_k Z_k^*Z_k\|\le (4e\ell)^2T$. Its error estimate retains the weighted and unweighted comparison errors. The theorem does not assume that the input commutes with the stack Gram matrix.

### From spectral errors to a simultaneous change

| Step | Lean source |
| --- | --- |
| Move the square roots and compare the two changes | [Roots](Collision/CubeRootKernelShift.lean), [Comparisons](Collision/CubeRootKernelPartner.lean) |
| Change spectral labels and prove (2) | [Isometry](Collision/CubeRootKernelIsometry.lean), [Regrouping](Collision/CubeRootKernelCollapse.lean), [Transport](Collision/CubeRootKernelTransport.lean) |
| Prove (4) and control the unweighted residual | [Mass](Collision/CubeRootKernelMass.lean), [Residual](Collision/CubeRootKernelResidual.lean) |
| Apply interpolation to the matrix error in (5) | [All moments](Collision/CubeRootKernelMoments.lean), [Vectorization](Collision/CubeRootKernelVector.lean), [Finite sequence](Collision/CubeRootKernelSequence.lean), [Weighted error](Collision/CubeRootKernelWeighted.lean) |
| Control the recovered operator in (6) | [Tail masses](Collision/CubeRootKernelWindowMass.lean), [Root estimates](Collision/CubeRootKernelWindowRoot.lean), [Contraction](Collision/CubeRootKernelContract.lean) |
| Sum over the partners on one feature space | [Rows](Collision/CubeRootKernelRows.lean), [Constants](Collision/CubeRootKernelConstants.lean), [Positive definite states](Collision/CubeRootKernelPositive.lean) |
| Take a common limit and transfer to arbitrary columns | [Compactness](Collision/CubeRootKernelCompact.lean), [Continuity](Collision/CubeRootKernelContinuity.lean), [Transfer](Collision/CubeRootKernelTransfer.lean), [Partner theorem](Collision/CubeRootKernelPartners.lean) |

### Partner bounds

For $H=10^9 L^4$, [`Kernel.partners`](Collision/CubeRootKernelPartners.lean) proves [`PartnerFit`](Collision/CubeRootKernelTransfer.lean) for any normalized message $X$ and at most $N$ normalized partner messages $Y_k$. Put $R=XX^*$, $A_k=Y_kY_k^*$ and let $s$ label the sectors. The theorem constructs one $X'$, the changes $W_k$, and sector-preserving $Z_k$. The matrices $X'$ and $X'+W_k$ are exact right multiples of $X$ and $Y_k$, respectively. With the squared Hilbert–Schmidt norm used in the code, the bounds are

$$
\begin{aligned}
\sum_k\|Z_k v\|^2 &\le HT\|v\|^2,\\
T\|X-X'\|_2^2 &\le 8\sum_k\operatorname{coinInfo}(R,A_k),\\
\sum_k\|W_k\|_2^2 &\le 4\sum_k\operatorname{coinInfo}(R,A_k),\\
\sum_k\|W_k-Z_k X\|_2^2 &\le H\left(1+\sum_k\operatorname{coinLoss}(s,R,A_k)\right).
\end{aligned}
$$

For an actual XOR interval, [`xor_physical_partners`](Collision/CubeRootPhysicalPartners.lean) proves the three estimates of (lateeq) together. With $H_1=64\cdot 10^9 L^5$, it constructs one mask law and one family of corrections on the [physical columns](Collision/CubeRootPhysicalColumns.lean) with

$$
\mathbb E\|X-X'\|_2^2\le H_1\varepsilon^6,\quad
\mathbb E\sum_k\|W_k\|_2^2\le H_1\varepsilon^6T,\quad
\mathbb E\sum_k\|W_k-Z_kX\|_2^2\le H_1.
$$

The joint cap is $H_1 T$ at every draw. This result uses the interval parameters, the XOR slot representation and the prefix relation. It does not assume `HasRecords`, `HasFits` or the success tradeoff.

### From recorded columns to circuit costs

1. [TrajectoryFit](Collision/CubeRootTrajectoryFit.lean) proves the record budget on the full message, including the two endpoints and the coherent choice of a tagged query. Its rank controls entropy. Its record masses are a [mixture of stopped prefixes](Collision/CubeRootTagMixture.lean), so the counting bound also applies to the full trajectory.
2. [TrajectorySign](Collision/CubeRootTrajectorySign.lean) bounds the cost of fitting within the queried group and then forgetting the group's address when it was sampled. The [forgetting estimate](Collision/CubeRootSampleForget.lean) applies to the work register and to scalar probabilities. The latter case also controls the [change of scales](Collision/CubeRootPoolLoss.lean) on null blocks.
3. [FitMap](Collision/CubeRootFitMap.lean) defines one physical multiplier family. It copies the sample string, applies the clipped map, selects the matching string, replaces the selected label by a blank, and undoes the recording basis. [DecodedTarget](Collision/CubeRootDecodedTarget.lean) proves the centered-target identity. [DecodedSign](Collision/CubeRootDecodedSign.lean) proves sign preservation at other addresses. [VisibleLift](Collision/CubeRootVisibleLift.lean) restores the unused table coordinates.
4. [Decoder](Collision/CubeRootDecoder.lean) averages the same maps for both errors. [PhysicalLink](Collision/CubeRootPhysicalLink.lean) constructs actual circuit runs for arbitrary right factors and bounds the input, endpoint and two query costs. [XorBound](Collision/CubeRootXorBound.lean) discharges the intermediate record and fit hypotheses. [Certificate](Collision/CubeRootCertificate.lean) combines this with the simulation and removes the XOR restriction.

## A stronger question without logarithmic factors

[`ExactSpace`](Collision/CubeRootExact.lean) asks for $S=\Omega(N^{1/3})$ with no logarithmic loss under $T=O(N^{1/3})$. This stronger statement remains open in this project.

* [`log_separation`](Collision/CubeRootLogSeparation.lean) exhibits arbitrarily large integer budgets $S=2^k$, $T=k2^k$, $N=T^3$. They satisfy both $N\le L(1+\varepsilon T^3)$ and the earlier bound $N\le128 S T^{5/2}$, while $S/T=1/k$. This is a counterexample to an inference about numbers. It makes no claim about the existence of such algorithms.
* [`Kernel.recovery_obstruction`](Collision/CubeRootKernelObstruction.lean) proves that a common recovery vector whose inner products with all the features at $1,e^2,\dots,e^{2(n-1)}$ are at least $1/2$ has squared norm at least $n/68$. Consequently the uniform recovery step cannot have constant cost on all spectra. This leaves open stronger estimates using the particular state or query response.

There is also a reduction using only disjoint intervals. Fix $\delta>0$ with $64\delta^2 C^3\le p_0$. For **every** integer $1\le b\le \delta^2T$, [`many_progress_intervals`](Collision/CubeRootProgress.lean) proves that full blocks of length $b$ covering at least $\delta T$ slots have both diagonal amplitude gain greater than $2b\delta\sqrt T$ and response energy greater than $b^2\delta^2T$. This applies to any successful algorithm under the time cap, even with arbitrary workspace.

[`exact_of_few_progress`](Collision/CubeRootExact.lean) shows that it would suffice to rule out that many such blocks at one admissible length when $S/T$ is sufficiently small. The required assertion is called `FewProgress`. It is an explicit hypothesis and currently has no proof.

## Short proof for a common budget

If the same number $B\ge 1$ bounds both resources, the query estimate alone gives $Np\le 2B^3$. At success $p\ge 2/3$ this gives $B\ge (N/3)^{1/3}$. The finite theorem [`collision_equal_budget`](Collision/CubeRootBalanced.lean) works for every positive success threshold and every domain size. Its only ingredient is [the diagonal query estimate](Collision/CubeRootQuery.lean).

For families, [`balanced_omega`](Collision/CubeRootBalanced.lean) proves both $S,T=\Omega(N^{1/3})$ from eventual constant success and $T=O(S)$. This last assumption includes $S=T$. It is essential to this short argument. The main theorem removes this extra assumption at the cost of logarithmic factors.

## Check this project

Run `./verify.sh` from this directory to build the project and check the theorems. It uses the project-local toolchain when available. For a fresh checkout, install Elan and run the commands below. The supplied manifest pins the dependencies and uses the local Qatlib configuration for Lean 4.36.0. A fresh installation needs network access to fetch these dependencies.

```sh
lake exe cache get
lake build
lake env lean VerifyCubeRoot.lean
```

The verification file displays the key hypotheses and checks axiom dependencies. An axiom check confirms how a theorem was proved. It does not discharge any assumptions in that theorem's type.
