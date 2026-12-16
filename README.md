# Quantum collision finding with an explicit constant

[Theorem in Lean](Collision/Theorem128.lean) · [PDF proof](output/pdf/Collision128.pdf) · [LaTeX source](output/pdf/Collision128.tex) · [Verification file](Verify128.lean)

Let $G$ be a uniform random function from $[N]$ to $[N]$. Write $p$ for the probability of reporting two distinct addresses with equal values, averaged over $G$ and the final measurement. For $N\ge 2$, $T\ge 1$ query slots, and $S$ bits and qubits of accessible memory with $N^2\le 2^S$, the theorem proves

$$
Np\le 128\,S\,T^{5/2}.
$$

Equivalently, $ST^{5/2}\ge (p/128)N$. **Success at least $2/3$ implies $ST^{5/2}\ge N/192$.** The coefficient 128 is sufficient. The proof makes no optimality claim.

## Formal statement

The following is the declaration of `Collision.collision_128` with implicit natural-number parameters `N S T`.

```lean
theorem collision_128 (hN : 2 ≤ N) (hT : 1 ≤ T) (hreg : N^2 ≤ 2^S)
    (A : Algorithm (Fin N) (Fin N) (AddressPair (Fin N)) T S) :
    (N:ℝ) * collisionSuccess A ≤ 128 * (S:ℝ) * (T:ℝ) ^ (5/2:ℝ)
```

The same file gives `Collision.collision_time_space_128` for any guaranteed success probability and `Collision.collision_two_thirds` for the $2/3$ case. The [success definition](Collision/Theorem11.lean) uses [uniform averaging](Collision/Uniform.lean) over truth tables.

The [circuit model](Collision/Query.lean) allows coherent address-preserving permutations, including XOR access, and skipped queries. The accessible space has dimension at most $2^S$. A finite family of Kraus maps represents each oracle-independent operation. Discarded indices are inaccessible. Failure may be unreported. The hypothesis `hreg` explicitly charges room for an address and an answer. The base model alone only requires space for an address when $T>0$.

## Check the proof

With Elan installed, run the following commands in the repository root. The toolchain file selects Lean 4.36.0. Keep the checked-in Lake manifest, which pins the dependencies and uses [the Qatlib configuration](lake/qatlib.toml) for this Lean version.

```sh
lake exe cache get
lake build
lake env lean Verify128.lean
```

The verification file prints the three formal statements and runs `#print axioms` on each. Each depends only on `propext`, `Classical.choice`, and `Quot.sound`. The build uses the Golden–Thompson inequality from Qatlib through [TracePotential.lean](Collision/TracePotential.lean).

## Reading the proof

| PDF sections | Main Lean files | Result |
| --- | --- | --- |
| 1–2 | [DiagonalReadout](Collision/DiagonalReadout.lean), [DiagonalStep](Collision/DiagonalStep.lean), [DiagonalBlock](Collision/DiagonalBlock.lean) | Extract centered progress and bound its increase in one block. |
| 3–4 | [First hits](Collision/DiagonalBlockStop.lean), [Fresh labels](Collision/DiagonalBlockFresh.lean), [Signed lift](Collision/SignedLiftBound.lean) | Bound the cost of returning to an address. |
| 5–6 | [Strip comparison](Collision/ScalarStrip.lean), [Weighted derivative](Collision/ScalarWeighted.lean), [Unweighted derivative](Collision/ScalarDerivative.lean) | Prove the two derivative estimates with coefficients $16/\pi$ and $8/\pi$. |
| 7–9 | [Uniform replacement](Collision/DiagonalBlockUnweighted.lean), [Adaptive replacement](Collision/SharpHiddenWitness.lean), [Mask](Collision/SharpHiddenMask.lean) | Convert actual query segments to scalar functions and control label moments. |
| 10–11 | [Hidden inputs](Collision/SharpHidden.lean), [Tilt](Collision/SharpTilt.lean), [Constants](Collision/SharpNumbers.lean), [Block budget](Collision/TradeoffBudget.lean), [Induction](Collision/Tradeoff128.lean) | Close the recurrence with integer block sizes and exact numerical inequalities. |

## Earlier collision and claw bound

[Theorem 1.1](Collision/Theorem11.lean) formalizes equation (1.1) of *On the Need for Exponential Space in Fast Unstructured Search*. The declaration `Collision.theorem_1_1` covers both collision finding on one uniform random function and claw finding with coherent access to two independent uniform functions.

For at most $T$ queries, $S$ accessible bits and qubits, and $M$ possible oracle outputs, put $τ=T+1$. One universal constant $C>0$ bounds the average success probability in both cases.

$$
p \le \min\!\left\{1,\;\frac{C}{M}\min\!\left(\tau^3,\;\tau^{8/3}(S+1)^{2/3}\right)\right\}.
$$

The two branches are named `queryOnly` and `timeSpace` in [the Lean formula](Collision/SuccessBound.lean). The same file proves the equivalent cubed form of the time–space inequality, $(Mp)^3 \le C^3(T+1)^8(S+1)^2$.

- [Query model](Collision/Query.lean). The accessible register has dimension at most $2^S$. The model includes the usual coherent XOR oracle, skipped queries, oracle-independent quantum operations, discarded registers, and a final measurement.
- [Moment extraction](Collision/Moment.lean) and [cubic estimate](Collision/Cubic.lean). Forcing two addresses to share a fresh label relates success to a squared mixed difference. Bounding that difference after each query gives the first branch.
- [Cross-cut estimate](Collision/CrossEstimate.lean). The second branch uses blocks of queries. A [finite phase mask](Collision/Quadrature.lean) and the [hidden-database estimate](Collision/HiddenBound.lean) bound how much information from earlier queries can reach a later block through the accessible register.
- [Final reduction](Collision/Reduction.lean). Optimizing the block length gives the exponents $8/3$ and $2/3$. The theorem then specializes the same pair bound to each output type.

