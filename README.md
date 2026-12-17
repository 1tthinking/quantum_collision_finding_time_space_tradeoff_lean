# Quantum collision finding with an explicit constant

[Theorem in Lean](Collision/Theorem128.lean) · [Proof companion](output/pdf/Collision128.pdf) · [LaTeX source](output/pdf/Collision128.tex) · [Verification file](Verify128.lean)

Let $G:[M]\to[N]$ be a uniformly random function with $M\ge N\ge 2$. Write $p$ for the probability of reporting two distinct addresses with equal values, averaged over $G$ and the final measurement. For $T\ge 1$ query slots and $S$ bits and qubits of accessible memory with $M\cdot N\le 2^S$, the theorem proves

$$
N \cdot p \le 128 \cdot S \cdot T^{5/2}.
$$

Equivalently, $S \cdot T^{5/2} \ge (p/128) \cdot N$.

## Formal statement

The main theorem is `Collision.collision_rectangular_128`, with implicit natural-number parameters `M N S T`.

```lean
theorem collision_rectangular_128 (hN : 2 ≤ N) (hNM : N ≤ M) (hT : 1 ≤ T)
    (hreg : M * N ≤ 2 ^ S)
    (A : Algorithm (Fin M) (Fin N) (AddressPair (Fin M)) T S) :
    (N : ℝ) * collisionSuccess A ≤ 128 * (S : ℝ) * (T : ℝ) ^ (5/2 : ℝ)
```

The factor $N$ is the range size. For each fixed pair of distinct addresses, the probability of equal outputs is $1/N$. The assumptions give $N^2\le M\cdot N\le 2^S$, so the same numerical estimates apply for every $M\ge N$.

The same file gives `Collision.collision_rectangular_time_space_128` for any guaranteed average success probability and `Collision.collision_rectangular_two_thirds` for the $2/3$ case. Setting $M=N$ recovers `Collision.collision_128`. The [success definition](Collision/Theorem11.lean) uses [uniform averaging](Collision/Uniform.lean) over truth tables.

The [circuit model](Collision/Query.lean) allows coherent address-preserving permutations, including XOR access, and skipped queries. The accessible space has dimension at most $2^S$. A finite family of Kraus maps represents each oracle-independent operation. Discarded indices are inaccessible. Failure may be unreported. The hypothesis `hreg` explicitly charges room for an address and an answer. The base model alone only requires space for an address when $T>0$.

## Check the proof

With Elan installed, run the following commands in the repository root. The toolchain file selects Lean 4.36.0. Keep the checked-in Lake manifest, which pins the dependencies and uses [the Qatlib configuration](lake/qatlib.toml) for this Lean version.

```sh
lake exe cache get
lake build
lake env lean Verify128.lean
```

The verification file prints the three rectangular bounds and their square specializations, then checks the axioms of each with `#print axioms`. Each depends only on `propext`, `Classical.choice`, and `Quot.sound`. The build uses the Golden–Thompson inequality from Qatlib through [TracePotential.lean](Collision/TracePotential.lean).

## Reading the proof

The [companion PDF](output/pdf/Collision128.pdf) links the steps of the mathematical proof to the corresponding Lean declarations. It uses the fixed parameters from the formalization without attempting to optimize them. The notes are intended for cross-checking the Lean proof and have not been polished for standalone reading.

## Second approach — Cube-root space at optimal query time

**Theorem.** Let $G:[N]\to[N]$ be a uniformly random function with $N\ge 2$. Consider any quantum algorithm in the [query model](CubeRootLean/Collision/Query.lean) that makes $T\ge 1$ queries and uses $S$ bits and qubits of accessible memory. Let $p$ be the probability that it reports distinct inputs $x,y$ with $G(x)=G(y)$, averaged over $G$ and the final measurement. Then

$$
\boxed{
Np\le O\left(
\log^{15}(2N) \cdot T^{26/9} \cdot
\left(S+\lceil\sqrt{T}\rceil\right)^{1/9}
\right)
}.
$$

**Corollary.** For any family of algorithms with success probability $p=\Omega(1)$,

$$
\boxed{
T=\widetilde O(N^{1/3})
\quad\Longrightarrow\quad
S=\widetilde\Omega(N^{1/3})
}.
$$

More generally, under the same success assumption,

$$
T=N^{1/3+o(1)}
\quad\Longrightarrow\quad
S\ge N^{1/3-o(1)}.
$$

The [separate Lean project](CubeRootLean/README.md) proves these bounds in [CubeRootCertificate.lean](CubeRootLean/Collision/CubeRootCertificate.lean).
