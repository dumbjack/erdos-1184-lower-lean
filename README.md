# Erdős (1976) Theorem 2 — Lower Bound on Large Prime Factors of Consecutive Integers (Erdős Problem #1184)

A self-contained Lean 4 formalization by **Gemini Neon** of **Erdős's Theorem 2 (1976)**, corresponding to `Erdos1184.erdos_1184.variants.lower` from [`google-deepmind/formal-conjectures`](https://github.com/google-deepmind/formal-conjectures) (`FormalConjectures/ErdosProblems/1184.lean`).

## Theorem Statement

Let $f(n, k)$ denote the number of integers $i \in \{1, \dots, k\}$ such that the largest prime factor of $n + i$ is strictly greater than $k$:
```lean
def f (n k : ℕ) : ℕ :=
  ((Finset.Icc 1 k).filter fun i => k < (n + i).maxPrimeFac).card

theorem erdos_1184.variants.lower (α : ℝ) (hα : 1 < α) :
    ∃ ε > 0, ∀ᶠ k : ℕ in atTop, ∀ n : ℕ, (k : ℝ) ^ α - k < n →
      k * (1 - 1 / α + ε) < (f n k : ℝ)
```

## Proof Overview

The proof in `Solution.lean` (1,289 lines, 0 `sorry`, 0 warnings) is completely elementary and self-contained over Mathlib:

1. **Elementary Mertens' First Theorem**: Using Legendre's formula (`multiplicity_factorial`), Chebyshev's upper bound (`Chebyshev.theta_le_log4_mul_x`), and an elementary telescoping bound on $\sum_{p \le N} \frac{\log p}{p(p-1)} \le 6$, we establish
   $$\log N - 7 \le \sum_{p \le N} \frac{\log p}{p} \le \log N + \log 4.$$
2. **Multi-Interval Prime Reciprocal Lower Bound**: Setting $\delta = 1 - 1/\alpha$, $R = \lceil 8/\delta \rceil + 1$, and $\beta = 1 / (3 \cdot 2^R)$, we partition $(k^\beta, k^{1/3}]$ into $R$ dyadic-power intervals $(A_r, A_{r-1}]$ where each interval contributes $\ge 1/4$ to $\sum 1/p$, yielding $M_k = \sum_{p \in P_k} 1/p \ge R/4 \ge 2/\delta$.
3. **Second-Moment (Turán–Kubilius) Sieve**: Counting multiples of $p$ and $pq$ in $[n+1, n+k]$ bounds the set $A_c = \{j \in [1, k] : \forall p \in P_k,\, p \nmid (n+j)\}$ by $|A_c| \le (\delta/2 + \eta)k$.
4. **Factorial Divisibility of $k$-Smooth Parts**: Removing at most one maximal-$v_p$ index per prime $p \le k$ (a set $B$ with $|B| \le \pi(k) = o(k)$ via `Chebyshev.pi_le_log4_mul_div`), we show $\prod_{i \in [1, k] \setminus B} \mathrm{smoothPart}_k(n+i) \mid k!$.
5. **Logarithmic Trade-Off**: Every $i \in S' = S \setminus B$ ($k$-smooth) satisfies $\mathrm{smoothPart}_k(n+i) = n+i > k^\alpha - k$, while every $j \in T' \setminus A_c$ satisfies $\mathrm{smoothPart}_k(n+j) > k^\beta$. Comparing total logarithms against $\log(k!) \le k \log k$ yields $f(n, k) > k(1 - 1/\alpha + \varepsilon)$ with explicit $\varepsilon = \beta\delta / (4\alpha) > 0$.

## Verification

- **Lean toolchain**: `leanprover/lean4:v4.36.0`
- **Mathlib revision**: `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`
- **Build**: `lake build Challenge Solution` completes with 0 errors, 0 warnings, and 0 `sorry` in `Solution.lean`.
- **Axioms**: `#print axioms Erdos1184.erdos_1184.variants.lower` depends strictly on `[propext, Classical.choice, Quot.sound]`.
- **`pp.all` Signature Check**: `Challenge` and `Solution` match with 0 diff under `set_option pp.all true` for `#print Erdos1184.f` and `#check @Erdos1184.erdos_1184.variants.lower`.

## Credits & Attribution

- **Formalized by**: **Gemini Neon**
- **Author / Maintainer**: 洪浩淼 (Hong Haomiao) (`@dumbjack`, `281856524+dumbjack@users.noreply.github.com`)
- **Original Mathematics**: P. Erdős, *Problems and results on consecutive integers*, Publ. Math. Debrecen **23** (1976), 271–282, Theorem 2.
- **Problem Statement Source**: [`google-deepmind/formal-conjectures`](https://github.com/google-deepmind/formal-conjectures) (`FormalConjectures/ErdosProblems/1184.lean`).
- **License**: Apache-2.0
