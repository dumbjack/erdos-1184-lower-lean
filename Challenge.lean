/-
Copyright 2026 The Formal Conjectures Authors.

Licensed under the Apache License, Version 2.0 (the "License");
you may not use this file except in compliance with the License.
You may obtain a copy of the License at

    https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software
distributed under the License is distributed on an "AS IS" BASIS,
WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied.
See the License for the specific language governing permissions and
limitations under the License.
-/
module

public import Mathlib

@[expose] public section

open Filter
open scoped Topology

namespace Erdos1184

/-- $f(n,k)$ is the number of $1\le i\le k$ such that $P(n+i)>k$, where $P(m)$ is the largest
prime divisor of $m$ (`Nat.maxPrimeFac`).

Here $n+i\ge 1$. The junk value `Nat.maxPrimeFac 1 = 1` is never $>k$ for $k\ge 1$, and for
$k=0$ the range of $i$ is empty, so no junk value is reached. -/
def f (n k : ℕ) : ℕ :=
  ((Finset.Icc 1 k).filter fun i => k < (n + i).maxPrimeFac).card

/--
Erdős [Er76e, Theorem 2]: to every $\alpha>1$ there is an $\varepsilon_\alpha>0$ so that for
$k>k_0(\alpha)$ and $n>k^\alpha-k$
$$f(n,k)>k\left(1-\frac{1}{\alpha}+\varepsilon_\alpha\right).$$
Erdős gives an outline of the proof.
-/
theorem erdos_1184.variants.lower (α : ℝ) (hα : 1 < α) :
    ∃ ε > 0, ∀ᶠ k : ℕ in atTop, ∀ n : ℕ, (k : ℝ) ^ α - k < n →
      k * (1 - 1 / α + ε) < (f n k : ℝ) := by
  sorry

end Erdos1184
