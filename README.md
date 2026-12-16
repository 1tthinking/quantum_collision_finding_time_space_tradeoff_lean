# Quantum collision finding with an explicit constant

[Theorem in Lean](Collision/Theorem128.lean) · [Proof companion](output/pdf/Collision128.pdf) · [LaTeX source](output/pdf/Collision128.tex) · [Verification file](Verify128.lean)

Let $G$ be a uniform random function from $[N]$ to $[N]$. Write $p$ for the probability of reporting two distinct addresses with equal values, averaged over $G$ and the final measurement. For $N\ge 2$, $T\ge 1$ query slots, and $S$ bits and qubits of accessible memory with $N^2\le 2^S$, the theorem proves

$$
N \cdot p \le 128 \cdot S \cdot T^{5/2}.
$$

Equivalently, $S \cdot T^{5/2} \ge (p/128) \cdot N$. **Success at least $2/3$ implies $S \cdot T^{5/2} \ge N/192$.**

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

The [companion PDF](output/pdf/Collision128.pdf) links the steps of the mathematical proof to the corresponding Lean declarations. It uses the fixed parameters from the formalization without attempting to optimize them. The notes are intended for cross-checking the Lean proof and have not been polished for standalone reading.
