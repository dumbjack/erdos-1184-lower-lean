/-
Copyright 2026 Hong Haomiao (洪浩淼). Formalized in Lean 4 by Gemini Neon.
Original problem statement from google-deepmind/formal-conjectures
(FormalConjectures/ErdosProblems/1184.lean, Apache-2.0).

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

section Proof

open Real

/-! ### Part 1: Elementary Mertens' first theorem and prime reciprocal lower bounds -/

private def primesUpto (N : ℕ) : Finset ℕ :=
  (Finset.Icc 1 N).filter Nat.Prime

private lemma mem_primesUpto {N p : ℕ} : p ∈ primesUpto N ↔ p.Prime ∧ p ≤ N := by
  simp only [primesUpto, Finset.mem_filter, Finset.mem_Icc]
  constructor
  · rintro ⟨⟨_, hle⟩, hp⟩; exact ⟨hp, hle⟩
  · rintro ⟨hp, hle⟩; exact ⟨⟨hp.one_le, hle⟩, hp⟩

private lemma sum_primesUpto_log_le (N : ℕ) :
    ∑ p ∈ primesUpto N, Real.log p ≤ Real.log 4 * N := by
  have htheta : Chebyshev.theta (N : ℝ) ≤ Real.log 4 * (N : ℝ) :=
    Chebyshev.theta_le_log4_mul_x (Nat.cast_nonneg N)
  have heq : Chebyshev.theta (N : ℝ) = ∑ p ∈ primesUpto N, Real.log p := by
    rw [Chebyshev.theta_eq_sum_Icc]
    simp only [Nat.floor_natCast]
    have hfilt : (Finset.Icc 0 N).filter Nat.Prime = primesUpto N := by
      ext p
      simp only [Finset.mem_filter, Finset.mem_Icc, mem_primesUpto]
      exact ⟨fun ⟨⟨_, hle⟩, hp⟩ ↦ ⟨hp, hle⟩, fun ⟨hp, hle⟩ ↦ ⟨⟨Nat.zero_le _, hle⟩, hp⟩⟩
    rw [← hfilt, Finset.sum_filter]
  linarith

private lemma log_factorial_ge (N : ℕ) : (N : ℝ) * Real.log N - N ≤ Real.log (N.factorial : ℝ) := by
  induction N with
  | zero => simp
  | succ m ih =>
    rcases m with _ | m
    · simp
    · set k := m + 1
      have hk_pos : (0 : ℝ) < (k : ℝ) := by positivity
      have hk1_pos : (0 : ℝ) < (k + 1 : ℝ) := by positivity
      have hfac : Real.log ((k + 1).factorial : ℝ) =
          Real.log (k.factorial : ℝ) + Real.log (k + 1 : ℝ) := by
        rw [Nat.factorial_succ, Nat.cast_mul, Real.log_mul (by positivity) (by positivity)]
        push_cast
        ring
      have hlog_step : (k : ℝ) * (Real.log (k + 1 : ℝ) - Real.log k) ≤ 1 := by
        have h1 : Real.log ((k + 1 : ℝ) / k) ≤ (k + 1 : ℝ) / k - 1 :=
          Real.log_le_sub_one_of_pos (by positivity)
        rw [Real.log_div (by positivity) (by positivity)] at h1
        have h2 : (k : ℝ) * ((k + 1 : ℝ) / k - 1) = 1 := by field_simp; ring
        nlinarith
      rw [hfac]
      push_cast
      nlinarith

private lemma log_factorial_le (N : ℕ) : Real.log (N.factorial : ℝ) ≤ (N : ℝ) * Real.log N := by
  rcases N with _ | m
  · simp
  · have hnat : (m + 1).factorial ≤ (m + 1) ^ (m + 1) := Nat.factorial_le_pow (m + 1)
    have hreal : ((m + 1).factorial : ℝ) ≤ ((m + 1 : ℝ)) ^ (m + 1) := by exact_mod_cast hnat
    have hlog := Real.log_le_log (by positivity) hreal
    rw [Real.log_pow] at hlog
    simpa using hlog

private lemma log_factorial_eq_sum_factorization (N : ℕ) :
    Real.log (N.factorial : ℝ) = ∑ p ∈ primesUpto N, (N.factorial.factorization p : ℝ) * Real.log p := by
  have hne : N.factorial ≠ 0 := Nat.factorial_ne_zero N
  have hprod : N.factorial = ∏ p ∈ N.factorial.primeFactors, p ^ N.factorial.factorization p := by
    rw [← Nat.support_factorization]
    exact (Nat.prod_factorization_pow_eq_self hne).symm
  have hpf : N.factorial.primeFactors = primesUpto N := by
    ext p
    rw [Nat.mem_primeFactors, mem_primesUpto]
    constructor
    · rintro ⟨hp, hdvd, _⟩
      exact ⟨hp, (hp.dvd_factorial).mp hdvd⟩
    · rintro ⟨hp, hle⟩
      exact ⟨hp, hp.dvd_factorial.mpr hle, hne⟩
  conv_lhs => rw [hprod, hpf]
  rw [Nat.cast_prod, Real.log_prod]
  · refine Finset.sum_congr rfl fun p _ ↦ ?_
    rw [Nat.cast_pow, Real.log_pow]
  · intro p hp
    have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast (mem_primesUpto.mp hp).1.pos
    rw [Nat.cast_pow]
    exact ne_of_gt (pow_pos hp_pos _)

private lemma factorization_factorial_le_real (N p : ℕ) (hp : p.Prime) :
    (N.factorial.factorization p : ℝ) ≤ (N : ℝ) / p + (N : ℝ) / (p * (p - 1 : ℝ)) := by
  have : Fact p.Prime := ⟨hp⟩
  rw [Nat.factorization_def N.factorial hp]
  set b := Nat.log p N + 1
  rw [multiplicity_factorial (show Nat.log p N < b by omega)]
  have hsum_le : ((∑ i ∈ Finset.Ico 1 b, N / p ^ i : ℕ) : ℝ) ≤
      ∑ i ∈ Finset.Ico 1 b, (N : ℝ) / (p : ℝ) ^ i := by
    rw [Nat.cast_sum]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    have h1 : ((N / p ^ i : ℕ) : ℝ) * (p : ℝ) ^ i ≤ (N : ℝ) := by
      have := Nat.div_mul_le_self N (p ^ i)
      exact_mod_cast this
    have hp_pos : (0 : ℝ) < (p : ℝ) ^ i := by
      have : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hp.pos
      positivity
    exact (le_div_iff₀ hp_pos).mpr h1
  have hgeom : ∑ i ∈ Finset.Ico 1 b, (N : ℝ) / (p : ℝ) ^ i ≤
      (N : ℝ) / p + (N : ℝ) / (p * (p - 1 : ℝ)) := by
    have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp.two_le
    have hsplit : ∑ i ∈ Finset.Ico 1 b, (N : ℝ) / (p : ℝ) ^ i =
        (N : ℝ) * ∑ i ∈ Finset.Ico 1 b, ((1 : ℝ) / p) ^ i := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [one_div_pow, mul_one_div]
    rw [hsplit]
    have hgeo_bound : ∑ i ∈ Finset.Ico 1 b, ((1 : ℝ) / p) ^ i ≤ 1 / (p : ℝ) + 1 / (p * (p - 1 : ℝ)) := by
      have hr_lt : (1 : ℝ) / p < 1 := by rw [div_lt_one (by linarith)]; linarith
      have hr_ne : (1 : ℝ) / p ≠ 1 := ne_of_lt hr_lt
      have hsum_range : ∑ i ∈ Finset.Ico 1 b, ((1 : ℝ) / p) ^ i ≤
          (1 / (p : ℝ)) / (1 - 1 / (p : ℝ)) := by
        have h1 : ∑ i ∈ Finset.range b, ((1 : ℝ) / p) ^ i =
            1 + ∑ i ∈ Finset.Ico 1 b, ((1 : ℝ) / p) ^ i := by
          rw [← Nat.Ico_zero_eq_range, Finset.sum_eq_sum_Ico_succ_bot (show 0 < b by omega)]
          simp
        have h2 := geom_sum_eq hr_ne b
        have h3 : (1 - ((1 : ℝ) / p) ^ b) / (1 - 1 / (p : ℝ)) ≤ 1 / (1 - 1 / (p : ℝ)) := by
          apply div_le_div_of_nonneg_right _ (by linarith)
          have : (0 : ℝ) ≤ ((1 : ℝ) / p) ^ b := by positivity
          linarith
        have h4 : (((1 : ℝ) / p) ^ b - 1) / (1 / (p : ℝ) - 1) =
            (1 - ((1 : ℝ) / p) ^ b) / (1 - 1 / (p : ℝ)) := by
          rw [← neg_div_neg_eq]; ring_nf
        have h5 : 1 / (1 - 1 / (p : ℝ)) - 1 = (1 / (p : ℝ)) / (1 - 1 / (p : ℝ)) := by
          have hp_ne : (p : ℝ) ≠ 0 := by linarith
          have hp1_ne : (p : ℝ) - 1 ≠ 0 := by linarith
          field_simp
          ring
        linarith
      have heq : (1 / (p : ℝ)) / (1 - 1 / (p : ℝ)) = 1 / (p : ℝ) + 1 / (p * (p - 1 : ℝ)) := by
        have hp_ne : (p : ℝ) ≠ 0 := by linarith
        have hp1_ne : (p : ℝ) - 1 ≠ 0 := by linarith
        field_simp
        ring
      linarith
    have hN : (0 : ℝ) ≤ (N : ℝ) := Nat.cast_nonneg N
    have hmul := mul_le_mul_of_nonneg_left hgeo_bound hN
    linarith [show (N : ℝ) * (1 / (p : ℝ) + 1 / (p * (p - 1 : ℝ))) =
      (N : ℝ) / p + (N : ℝ) / (p * (p - 1 : ℝ)) by ring]
  exact hsum_le.trans hgeom

private lemma sum_log_div_mul_sub_one_le (N : ℕ) :
    ∑ p ∈ primesUpto N, Real.log p / ((p : ℝ) * (p - 1 : ℝ)) ≤ 6 := by
  have hsub : primesUpto N ⊆ Finset.Icc 2 N := by
    intro p hp
    rw [mem_primesUpto] at hp
    exact Finset.mem_Icc.mpr ⟨hp.1.two_le, hp.2⟩
  have hle1 : ∑ p ∈ primesUpto N, Real.log p / ((p : ℝ) * (p - 1 : ℝ)) ≤
      ∑ m ∈ Finset.Icc 2 N, Real.log m / ((m : ℝ) * (m - 1 : ℝ)) := by
    refine Finset.sum_le_sum_of_subset_of_nonneg hsub fun m hm _ ↦ ?_
    have hm2 : (2 : ℝ) ≤ (m : ℝ) := by exact_mod_cast (Finset.mem_Icc.mp hm).1
    have hm1_pos : (0 : ℝ) < (m : ℝ) - 1 := by linarith
    have hlog : 0 ≤ Real.log m := Real.log_nonneg (by linarith)
    positivity
  have hle2 : ∑ m ∈ Finset.Icc 2 N, Real.log m / ((m : ℝ) * (m - 1 : ℝ)) ≤
      ∑ m ∈ Finset.Icc 2 N, 6 * (1 / Real.sqrt (m - 1 : ℝ) - 1 / Real.sqrt (m : ℝ)) := by
    refine Finset.sum_le_sum fun m hm ↦ ?_
    have hm2_nat : 2 ≤ m := (Finset.mem_Icc.mp hm).1
    have hm2 : (2 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm2_nat
    have hm1_pos : (0 : ℝ) < (m : ℝ) - 1 := by linarith
    have hsm_pos : (0 : ℝ) < Real.sqrt (m : ℝ) := Real.sqrt_pos.mpr (by linarith)
    have hsm1_pos : (0 : ℝ) < Real.sqrt ((m : ℝ) - 1) := Real.sqrt_pos.mpr hm1_pos
    have hlog_le : Real.log (m : ℝ) ≤ 2 * Real.sqrt (m : ℝ) := by
      have h1 : Real.log (Real.sqrt (m : ℝ)) ≤ Real.sqrt (m : ℝ) - 1 :=
        Real.log_le_sub_one_of_pos hsm_pos
      have h2 : Real.log (m : ℝ) = 2 * Real.log (Real.sqrt (m : ℝ)) := by
        rw [Real.log_sqrt (by linarith)]; ring
      linarith
    have hdiff : 1 / Real.sqrt ((m : ℝ) - 1) - 1 / Real.sqrt (m : ℝ) =
        1 / (Real.sqrt (m : ℝ) * Real.sqrt ((m : ℝ) - 1) * (Real.sqrt (m : ℝ) + Real.sqrt ((m : ℝ) - 1))) := by
      have hsq : Real.sqrt (m : ℝ) ^ 2 - Real.sqrt ((m : ℝ) - 1) ^ 2 = 1 := by
        rw [Real.sq_sqrt (by linarith), Real.sq_sqrt (by linarith)]; ring
      have hsum_pos : (0 : ℝ) < Real.sqrt (m : ℝ) + Real.sqrt ((m : ℝ) - 1) := by linarith
      field_simp
      nlinarith [hsq]
    have hdenom : Real.sqrt ((m : ℝ) - 1) * (Real.sqrt (m : ℝ) + Real.sqrt ((m : ℝ) - 1)) ≤
        3 * ((m : ℝ) - 1) := by
      have hsq1 : Real.sqrt ((m : ℝ) - 1) * Real.sqrt ((m : ℝ) - 1) = (m : ℝ) - 1 :=
        Real.mul_self_sqrt (by linarith)
      have hle_rt : Real.sqrt (m : ℝ) ≤ 2 * Real.sqrt ((m : ℝ) - 1) := by
        rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2), ← Real.sqrt_mul (by norm_num)]
        exact Real.sqrt_le_sqrt (by linarith)
      nlinarith
    have hstep1 : Real.log (m : ℝ) / ((m : ℝ) * ((m : ℝ) - 1)) ≤
        2 / (Real.sqrt (m : ℝ) * ((m : ℝ) - 1)) := by
      have hsq_m : Real.sqrt (m : ℝ) * Real.sqrt (m : ℝ) = (m : ℝ) := Real.mul_self_sqrt (by linarith)
      have hlog_rt : Real.log (m : ℝ) * Real.sqrt (m : ℝ) ≤ 2 * (m : ℝ) := by
        nlinarith [hlog_le, hsq_m]
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith [hlog_rt, hm1_pos]
    have hstep2 : 2 / (Real.sqrt (m : ℝ) * ((m : ℝ) - 1)) ≤
        6 * (1 / Real.sqrt ((m : ℝ) - 1) - 1 / Real.sqrt (m : ℝ)) := by
      rw [hdiff]
      have hsum_pos : (0 : ℝ) < Real.sqrt (m : ℝ) + Real.sqrt ((m : ℝ) - 1) := by linarith
      rw [show 6 * (1 / (Real.sqrt (m : ℝ) * Real.sqrt ((m : ℝ) - 1) *
          (Real.sqrt (m : ℝ) + Real.sqrt ((m : ℝ) - 1)))) =
          6 / (Real.sqrt (m : ℝ) * Real.sqrt ((m : ℝ) - 1) *
          (Real.sqrt (m : ℝ) + Real.sqrt ((m : ℝ) - 1))) by ring]
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith [hdenom]
    exact hstep1.trans hstep2
  have htele : ∑ m ∈ Finset.Icc 2 N, 6 * (1 / Real.sqrt (m - 1 : ℝ) - 1 / Real.sqrt (m : ℝ)) ≤ 6 := by
    rw [← Finset.mul_sum]
    have hsum_le : ∑ m ∈ Finset.Icc 2 N, (1 / Real.sqrt (m - 1 : ℝ) - 1 / Real.sqrt (m : ℝ)) ≤ 1 := by
      rcases lt_or_ge N 2 with hlt | hge
      · have hemp : Finset.Icc 2 N = ∅ := Finset.Icc_eq_empty (by omega)
        rw [hemp, Finset.sum_empty]
        norm_num
      · have hIcc : Finset.Icc 2 N = Finset.Ico 2 (N + 1) := rfl
        rw [hIcc]
        have hshift : ∑ m ∈ Finset.Ico 2 (N + 1), (1 / Real.sqrt ((m : ℝ) - 1) - 1 / Real.sqrt (m : ℝ)) =
            ∑ i ∈ Finset.Ico 1 N, (1 / Real.sqrt (i : ℝ) - 1 / Real.sqrt ((i + 1 : ℕ) : ℝ)) := by
          refine Finset.sum_bij (fun m _ ↦ m - 1) ?_ ?_ ?_ ?_
          · intro m hm; simp only [Finset.mem_Ico] at hm ⊢; omega
          · intro m₁ hm₁ m₂ hm₂ h; simp only [Finset.mem_Ico] at hm₁ hm₂; omega
          · intro i hi; refine ⟨i + 1, ?_, by omega⟩; simp only [Finset.mem_Ico] at hi ⊢; omega
          · intro m hm
            simp only [Finset.mem_Ico] at hm
            have hm1 : 1 ≤ m := by omega
            have h1 : ((m - 1 : ℕ) : ℝ) = (m : ℝ) - 1 := by rw [Nat.cast_sub hm1]; simp
            have h2 : (m - 1 + 1 : ℕ) = m := by omega
            rw [h1, h2]
        rw [hshift]
        have htel := Finset.sum_Ico_sub (fun i : ℕ ↦ -(1 / Real.sqrt (i : ℝ))) (show 1 ≤ N by omega)
        have htel' : ∑ i ∈ Finset.Ico 1 N, (1 / Real.sqrt (i : ℝ) - 1 / Real.sqrt ((i + 1 : ℕ) : ℝ)) =
            1 / Real.sqrt (1 : ℝ) - 1 / Real.sqrt (N : ℝ) := by
          have : ∑ i ∈ Finset.Ico 1 N, (-(1 / Real.sqrt ((i + 1 : ℕ) : ℝ)) - -(1 / Real.sqrt (i : ℝ))) =
              -(1 / Real.sqrt (N : ℝ)) - -(1 / Real.sqrt ((1 : ℕ) : ℝ)) := htel
          simpa [sub_eq_add_neg, add_comm] using this
        rw [htel']
        simp only [Real.sqrt_one, div_one]
        have : (0 : ℝ) ≤ 1 / Real.sqrt (N : ℝ) := by positivity
        linarith
    linarith
  exact (hle1.trans hle2).trans htele

private lemma mertens_first_lower {N : ℕ} (hN : 1 ≤ N) :
    Real.log N - 7 ≤ ∑ p ∈ primesUpto N, Real.log p / p := by
  have h1 := log_factorial_ge N
  rw [log_factorial_eq_sum_factorization N] at h1
  have h2 : ∑ p ∈ primesUpto N, (N.factorial.factorization p : ℝ) * Real.log p ≤
      (N : ℝ) * ∑ p ∈ primesUpto N, Real.log p / p +
      (N : ℝ) * ∑ p ∈ primesUpto N, Real.log p / ((p : ℝ) * (p - 1 : ℝ)) := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun p hp ↦ ?_
    have hp_prime := (mem_primesUpto.mp hp).1
    have hlog_nn : 0 ≤ Real.log (p : ℝ) := Real.log_nonneg (by exact_mod_cast hp_prime.one_le)
    have hfac := factorization_factorial_le_real N p hp_prime
    have hmul := mul_le_mul_of_nonneg_right hfac hlog_nn
    linarith [show ((N : ℝ) / p + (N : ℝ) / (p * (p - 1 : ℝ))) * Real.log p =
      (N : ℝ) * (Real.log p / p) + (N : ℝ) * (Real.log p / (p * (p - 1 : ℝ))) by ring]
  have h3 := sum_log_div_mul_sub_one_le N
  have hN_pos : (0 : ℝ) < (N : ℝ) := by positivity
  nlinarith

private lemma mertens_first_upper {N : ℕ} (hN : 1 ≤ N) :
    ∑ p ∈ primesUpto N, Real.log p / p ≤ Real.log N + Real.log 4 := by
  have h1 := log_factorial_le N
  rw [log_factorial_eq_sum_factorization N] at h1
  have h2 : (N : ℝ) * (∑ p ∈ primesUpto N, Real.log p / p) - ∑ p ∈ primesUpto N, Real.log p ≤
      ∑ p ∈ primesUpto N, (N.factorial.factorization p : ℝ) * Real.log p := by
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_le_sum fun p hp ↦ ?_
    have hp_prime := (mem_primesUpto.mp hp).1
    have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hp_prime.pos
    have hlog_nn : 0 ≤ Real.log (p : ℝ) := Real.log_nonneg (by exact_mod_cast hp_prime.one_le)
    have hdiv_le : N / p ≤ N.factorial.factorization p := by
      have : Fact p.Prime := ⟨hp_prime⟩
      rw [Nat.factorization_def N.factorial hp_prime,
        multiplicity_factorial (show Nat.log p N < Nat.log p N + 1 by omega)]
      have hmem : 1 ∈ Finset.Ico 1 (Nat.log p N + 1) := by
        rw [Finset.mem_Ico]
        have hp_le : p ≤ N := (mem_primesUpto.mp hp).2
        have hlog1 : 1 ≤ Nat.log p N := Nat.le_log_of_pow_le hp_prime.one_lt (by simpa using hp_le)
        omega
      simpa using Finset.single_le_sum (f := fun i ↦ N / p ^ i) (fun _ _ ↦ Nat.zero_le _) hmem
    have hfloor : (N : ℝ) / p - 1 ≤ ((N / p : ℕ) : ℝ) := by
      have hlt : N < (N / p + 1) * p := by
        have := Nat.lt_div_mul_add (a := N) hp_prime.pos
        linarith
      have hlt_r : (N : ℝ) < ((N / p : ℕ) + 1) * (p : ℝ) := by exact_mod_cast hlt
      have hdiv : (N : ℝ) / p < (N / p : ℕ) + 1 := (div_lt_iff₀ hp_pos).mpr hlt_r
      linarith
    have hfac_ge : (N : ℝ) / p - 1 ≤ (N.factorial.factorization p : ℝ) :=
      hfloor.trans (by exact_mod_cast hdiv_le)
    have hmul := mul_le_mul_of_nonneg_right hfac_ge hlog_nn
    linarith [show ((N : ℝ) / p - 1) * Real.log p = (N : ℝ) * (Real.log p / p) - Real.log p by ring]
  have h3 := sum_primesUpto_log_le N
  have hN_pos : (0 : ℝ) < (N : ℝ) := by positivity
  nlinarith

private lemma sum_inv_primes_Ioc_ge {A B : ℕ} (hA : 1 ≤ A) (hAB : A < B) :
    1 - Real.log A / Real.log B - 9 / Real.log B ≤
      ∑ p ∈ (primesUpto B).filter (fun p ↦ A < p), (1 : ℝ) / p := by
  have hB2 : 2 ≤ B := by omega
  have hlogB_pos : 0 < Real.log (B : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < B))
  have hlog4_le : Real.log 4 ≤ 2 := by
    have h2 : Real.log 2 ≤ 1 := by
      have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 2 by norm_num)
      linarith
    have h4 : Real.log (4 : ℝ) = 2 * Real.log 2 := by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]; norm_num
    linarith
  have hdiff : Real.log B - Real.log A - 9 ≤
      ∑ p ∈ (primesUpto B).filter (fun p ↦ A < p), Real.log p / p := by
    have hpart : ∑ p ∈ primesUpto B, Real.log p / p =
        ∑ p ∈ primesUpto A, Real.log p / p +
        ∑ p ∈ (primesUpto B).filter (fun p ↦ A < p), Real.log p / p := by
      have hdisj : Disjoint (primesUpto A) ((primesUpto B).filter (fun p ↦ A < p)) := by
        rw [Finset.disjoint_left]
        intro p hpA hpB
        rw [mem_primesUpto] at hpA
        rw [Finset.mem_filter] at hpB
        omega
      have hunion : primesUpto A ∪ (primesUpto B).filter (fun p ↦ A < p) = primesUpto B := by
        ext p
        simp only [Finset.mem_union, Finset.mem_filter, mem_primesUpto]
        constructor
        · rintro (⟨hp, hle⟩ | ⟨⟨hp, hle⟩, _⟩)
          · exact ⟨hp, by omega⟩
          · exact ⟨hp, hle⟩
        · rintro ⟨hp, hle⟩
          by_cases h : p ≤ A
          · exact Or.inl ⟨hp, h⟩
          · exact Or.inr ⟨⟨hp, hle⟩, by omega⟩
      conv_lhs => rw [← hunion]
      exact Finset.sum_union hdisj
    have hlo := mertens_first_lower (show 1 ≤ B by omega)
    have hhi := mertens_first_upper hA
    linarith
  have hdiv : ∑ p ∈ (primesUpto B).filter (fun p ↦ A < p), Real.log p / p ≤
      Real.log B * ∑ p ∈ (primesUpto B).filter (fun p ↦ A < p), (1 : ℝ) / p := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun p hp ↦ ?_
    have hp_mem := mem_primesUpto.mp (Finset.mem_filter.mp hp).1
    have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hp_mem.1.pos
    have hlog_le : Real.log (p : ℝ) ≤ Real.log (B : ℝ) :=
      Real.log_le_log hp_pos (by exact_mod_cast hp_mem.2)
    rw [mul_one_div]
    exact div_le_div_of_nonneg_right hlog_le (le_of_lt hp_pos)
  have hfinal : (Real.log B - Real.log A - 9) / Real.log B ≤
      ∑ p ∈ (primesUpto B).filter (fun p ↦ A < p), (1 : ℝ) / p := by
    rw [div_le_iff₀ hlogB_pos]
    linarith
  have heq : (Real.log B - Real.log A - 9) / Real.log B =
      1 - Real.log A / Real.log B - 9 / Real.log B := by
    field_simp
  linarith

/-! ### Part 2: Second-moment (Turán–Kubilius) bound for multiples in `[n+1, n+k]` -/

private lemma card_multiples_Icc (n k d : ℕ) (hd : 0 < d) :
    k / d ≤ ((Finset.Icc 1 k).filter fun j ↦ d ∣ n + j).card ∧
    ((Finset.Icc 1 k).filter fun j ↦ d ∣ n + j).card ≤ k / d + 1 := by
  have hbij : ((Finset.Icc 1 k).filter fun j ↦ d ∣ n + j).card =
      (Finset.Icc (n / d + 1) ((n + k) / d)).card := by
    refine Finset.card_bij (fun j _ ↦ (n + j) / d) ?_ ?_ ?_
    · intro j hj
      rw [Finset.mem_filter, Finset.mem_Icc] at hj
      rcases hj with ⟨⟨hj1, hjk⟩, hdvd⟩
      rw [Finset.mem_Icc]
      rcases hdvd with ⟨q, hq⟩
      have hq_eq : (n + j) / d = q := by rw [hq, Nat.mul_div_cancel_left q hd]
      rw [hq_eq]
      have h1 : n < d * q := by omega
      have h2 : d * q ≤ n + k := by omega
      have h3 : n / d < q := (Nat.div_lt_iff_lt_mul hd).mpr (by linarith)
      have h4 : q ≤ (n + k) / d := (Nat.le_div_iff_mul_le hd).mpr (by linarith)
      omega
    · intro j₁ hj₁ j₂ hj₂ heq
      rw [Finset.mem_filter] at hj₁ hj₂
      have h1 := Nat.div_mul_cancel hj₁.2
      have h2 := Nat.div_mul_cancel hj₂.2
      rw [heq] at h1
      omega
    · intro q hq
      rw [Finset.mem_Icc] at hq
      have h1 : n < d * q := by
        have := Nat.lt_div_mul_add (a := n) hd
        nlinarith
      have h2 : d * q ≤ n + k := by
        have := Nat.div_mul_le_self (n + k) d
        nlinarith
      refine ⟨d * q - n, ?_, ?_⟩
      · rw [Finset.mem_filter, Finset.mem_Icc]
        refine ⟨⟨by omega, by omega⟩, ?_⟩
        rw [show n + (d * q - n) = d * q by omega]
        exact dvd_mul_right d q
      · rw [show n + (d * q - n) = d * q by omega, Nat.mul_div_cancel_left q hd]
  simp_rw [hbij, Nat.card_Icc]
  have hlo : n / d + k / d ≤ (n + k) / d := Nat.div_add_div_le_add_div
  have hhi : (n + k) / d ≤ n / d + k / d + 1 := by
    by_contra hlt
    push Not at hlt
    have hmul : d * (n / d) + d * (k / d) + 2 * d ≤ d * ((n + k) / d) := by
      have := Nat.mul_le_mul_left d (show n / d + k / d + 2 ≤ (n + k) / d by omega)
      linarith
    have h1 := Nat.div_add_mod n d
    have h2 := Nat.div_add_mod k d
    have h3 := Nat.div_add_mod (n + k) d
    have hm1 := Nat.mod_lt n hd
    have hm2 := Nat.mod_lt k hd
    omega
  have hsub : (n + k) / d + 1 - (n / d + 1) = (n + k) / d - n / d := Nat.add_sub_add_right _ _ _
  rw [hsub]
  exact ⟨Nat.le_sub_of_add_le' hlo, Nat.sub_le_of_le_add (by omega)⟩

private lemma card_multiples_Icc_real (n k d : ℕ) (hd : 0 < d) :
    (k : ℝ) / d - 1 ≤ (((Finset.Icc 1 k).filter fun j ↦ d ∣ n + j).card : ℝ) ∧
    (((Finset.Icc 1 k).filter fun j ↦ d ∣ n + j).card : ℝ) ≤ (k : ℝ) / d + 1 := by
  have ⟨hlo, hhi⟩ := card_multiples_Icc n k d hd
  have hd_pos : (0 : ℝ) < (d : ℝ) := by positivity
  have hdiv_le : ((k / d : ℕ) : ℝ) ≤ (k : ℝ) / d := by
    rw [le_div_iff₀ hd_pos]
    exact_mod_cast Nat.div_mul_le_self k d
  have hdiv_ge : (k : ℝ) / d - 1 ≤ ((k / d : ℕ) : ℝ) := by
    have hlt : k < (k / d + 1) * d := by
      have := Nat.lt_div_mul_add (a := k) hd
      linarith
    have hlt_r : (k : ℝ) < ((k / d : ℕ) + 1) * (d : ℝ) := by exact_mod_cast hlt
    have := (div_lt_iff₀ hd_pos).mpr hlt_r
    linarith
  have hlo_r : ((k / d : ℕ) : ℝ) ≤ (((Finset.Icc 1 k).filter fun j ↦ d ∣ n + j).card : ℝ) := by
    exact_mod_cast hlo
  have hhi_r : (((Finset.Icc 1 k).filter fun j ↦ d ∣ n + j).card : ℝ) ≤ ((k / d : ℕ) : ℝ) + 1 := by
    exact_mod_cast hhi
  exact ⟨by linarith, by linarith⟩

private lemma second_moment_rough_bound (n k : ℕ) (P : Finset ℕ)
    (hP : ∀ p ∈ P, p.Prime) :
    let M : ℝ := ∑ p ∈ P, (1 : ℝ) / p
    let A_c := (Finset.Icc 1 k).filter fun j ↦ ∀ p ∈ P, ¬ p ∣ n + j
    (A_c.card : ℝ) * M ^ 2 ≤ (k : ℝ) * M + (2 * M + 1) * P.card + (P.card : ℝ) ^ 2 := by
  intro M A_c
  let X : ℕ → ℝ := fun j ↦ ((P.filter fun p ↦ p ∣ n + j).card : ℝ)
  have hM_nn : 0 ≤ M := Finset.sum_nonneg fun p _ ↦ by positivity
  -- First moment lower bound
  have hfirst_eq : ∑ j ∈ Finset.Icc 1 k, X j =
      ∑ p ∈ P, (((Finset.Icc 1 k).filter fun j ↦ p ∣ n + j).card : ℝ) := by
    simp only [X, Finset.card_eq_sum_ones, Nat.cast_sum, Finset.sum_filter]
    rw [Finset.sum_comm]
  have hfirst_ge : (k : ℝ) * M - P.card ≤ ∑ j ∈ Finset.Icc 1 k, X j := by
    rw [hfirst_eq]
    have h1 : ∑ p ∈ P, ((k : ℝ) / p - 1) ≤
        ∑ p ∈ P, (((Finset.Icc 1 k).filter fun j ↦ p ∣ n + j).card : ℝ) := by
      refine Finset.sum_le_sum fun p hp ↦ (card_multiples_Icc_real n k p (hP p hp).pos).1
    rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, mul_one] at h1
    have hM_eq : ∑ p ∈ P, (k : ℝ) / p = (k : ℝ) * M := by
      simp only [M, Finset.mul_sum, mul_one_div]
    linarith
  -- Second moment upper bound
  have hsecond_eq : ∑ j ∈ Finset.Icc 1 k, (X j) ^ 2 =
      ∑ p ∈ P, ∑ q ∈ P, (((Finset.Icc 1 k).filter fun j ↦ p ∣ n + j ∧ q ∣ n + j).card : ℝ) := by
    have hsq : ∀ j, (X j) ^ 2 =
        ∑ p ∈ P, ∑ q ∈ P, if p ∣ n + j ∧ q ∣ n + j then (1 : ℝ) else 0 := by
      intro j
      simp only [X, sq, Finset.card_eq_sum_ones, Nat.cast_sum, Finset.sum_filter]
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun p _ ↦ ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun q _ ↦ ?_
      by_cases hp : p ∣ n + j <;> by_cases hq : q ∣ n + j <;> simp [hp, hq]
    simp_rw [hsq]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun q _ ↦ ?_
    simp only [Finset.card_eq_sum_ones, Nat.cast_sum, Finset.sum_filter]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    by_cases h : p ∣ n + j ∧ q ∣ n + j <;> simp [h]
  have hsecond_le : ∑ j ∈ Finset.Icc 1 k, (X j) ^ 2 ≤
      (k : ℝ) * M + P.card + (k : ℝ) * M ^ 2 + (P.card : ℝ) ^ 2 := by
    rw [hsecond_eq]
    have hbound : ∑ p ∈ P, ∑ q ∈ P,
        (((Finset.Icc 1 k).filter fun j ↦ p ∣ n + j ∧ q ∣ n + j).card : ℝ) ≤
        ∑ p ∈ P, ∑ q ∈ P, ((if p = q then (k : ℝ) / p else (k : ℝ) / ((p : ℝ) * q)) + 1) := by
      refine Finset.sum_le_sum fun p hp ↦ Finset.sum_le_sum fun q hq ↦ ?_
      by_cases hpq : p = q
      · subst hpq
        simp only [and_self, ↓reduceIte]
        exact (card_multiples_Icc_real n k p (hP p hp).pos).2
      · simp only [hpq, ↓reduceIte]
        have hcop : Nat.Coprime p q := (Nat.coprime_primes (hP p hp) (hP q hq)).mpr hpq
        have hfilt : ((Finset.Icc 1 k).filter fun j ↦ p ∣ n + j ∧ q ∣ n + j) =
            ((Finset.Icc 1 k).filter fun j ↦ p * q ∣ n + j) := by
          ext j
          simp only [Finset.mem_filter]
          exact ⟨fun ⟨hj, h1, h2⟩ ↦ ⟨hj, hcop.mul_dvd_of_dvd_of_dvd h1 h2⟩,
            fun ⟨hj, h12⟩ ↦ ⟨hj, dvd_of_mul_right_dvd h12, dvd_of_mul_left_dvd h12⟩⟩
        rw [hfilt]
        have hle := (card_multiples_Icc_real n k (p * q) (Nat.mul_pos (hP p hp).pos (hP q hq).pos)).2
        simpa [Nat.cast_mul] using hle
    have hsplit : ∑ p ∈ P, ∑ q ∈ P, ((if p = q then (k : ℝ) / p else (k : ℝ) / ((p : ℝ) * q)) + 1) ≤
        (k : ℝ) * M + (k : ℝ) * M ^ 2 + (P.card : ℝ) ^ 2 := by
      have hterm : ∀ p ∈ P, ∀ q ∈ P,
          (if p = q then (k : ℝ) / p else (k : ℝ) / ((p : ℝ) * q)) + 1 ≤
          (if p = q then (k : ℝ) / p else 0) + (k : ℝ) / ((p : ℝ) * q) + 1 := by
        intro p _ q _
        by_cases hpq : p = q
        · simp only [hpq, ↓reduceIte]
          have : (0 : ℝ) ≤ (k : ℝ) / ((q : ℝ) * q) := by positivity
          linarith
        · simp [hpq]
      have h1 := Finset.sum_le_sum fun p hp ↦ Finset.sum_le_sum fun q hq ↦ hterm p hp q hq
      have h2 : ∑ p ∈ P, ∑ q ∈ P,
          ((if p = q then (k : ℝ) / p else 0) + (k : ℝ) / ((p : ℝ) * q) + 1) =
          (k : ℝ) * M + (k : ℝ) * M ^ 2 + (P.card : ℝ) ^ 2 := by
        simp_rw [Finset.sum_add_distrib]
        have hdiag : ∑ p ∈ P, ∑ q ∈ P, (if p = q then (k : ℝ) / p else 0) = (k : ℝ) * M := by
          have : ∀ p ∈ P, ∑ q ∈ P, (if p = q then (k : ℝ) / p else 0) = (k : ℝ) / p := by
            intro p hp
            rw [Finset.sum_ite_eq P p (fun _ ↦ (k : ℝ) / p)]
            simp [hp]
          rw [Finset.sum_congr rfl this]
          simp only [M, Finset.mul_sum, mul_one_div]
        have hoff : ∑ p ∈ P, ∑ q ∈ P, (k : ℝ) / ((p : ℝ) * q) = (k : ℝ) * M ^ 2 := by
          simp only [M, sq, Finset.mul_sum, Finset.sum_mul]
          refine Finset.sum_congr rfl fun p _ ↦ Finset.sum_congr rfl fun q _ ↦ ?_
          ring
        have hones : ∑ _p ∈ P, ∑ _q ∈ P, (1 : ℝ) = (P.card : ℝ) ^ 2 := by
          simp [sq]
        rw [hdiag, hoff, hones]
      linarith
    have hP_nn : (0 : ℝ) ≤ (P.card : ℝ) := Nat.cast_nonneg _
    linarith
  -- Chebyshev / variance inequality
  have hvar_eq : ∑ j ∈ Finset.Icc 1 k, (X j - M) ^ 2 =
      ∑ j ∈ Finset.Icc 1 k, (X j) ^ 2 - 2 * M * (∑ j ∈ Finset.Icc 1 k, X j) + (k : ℝ) * M ^ 2 := by
    have h1 : ∀ j, (X j - M) ^ 2 = (X j) ^ 2 - 2 * M * X j + M ^ 2 := fun j ↦ by ring
    simp_rw [h1, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
    simp [Nat.card_Icc]
  have hvar_ge : (A_c.card : ℝ) * M ^ 2 ≤ ∑ j ∈ Finset.Icc 1 k, (X j - M) ^ 2 := by
    have hsub : A_c ⊆ Finset.Icc 1 k := Finset.filter_subset _ _
    have h1 : ∑ j ∈ A_c, (X j - M) ^ 2 ≤ ∑ j ∈ Finset.Icc 1 k, (X j - M) ^ 2 :=
      Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ ↦ sq_nonneg _
    have h2 : ∑ j ∈ A_c, (X j - M) ^ 2 = (A_c.card : ℝ) * M ^ 2 := by
      have hzero : ∀ j ∈ A_c, (X j - M) ^ 2 = M ^ 2 := by
        intro j hj
        have hfilt : P.filter (fun p ↦ p ∣ n + j) = ∅ := by
          rw [Finset.filter_eq_empty_iff]
          exact (Finset.mem_filter.mp hj).2
        simp [X, hfilt]
      rw [Finset.sum_congr rfl hzero, Finset.sum_const, nsmul_eq_mul]
    linarith
  nlinarith

/-! ### Part 3: Divisibility of $k$-smooth parts into $k!$ -/

private def smoothPart (k m : ℕ) : ℕ :=
  ∏ p ∈ primesUpto k, p ^ m.factorization p

private lemma smoothPart_pos (k m : ℕ) : 0 < smoothPart k m := by
  unfold smoothPart
  refine Finset.prod_pos fun p hp ↦ pow_pos (mem_primesUpto.mp hp).1.pos _

private lemma smoothPart_eq_self_of_maxPrimeFac_le {k m : ℕ} (hm : 0 < m)
    (hle : m.maxPrimeFac ≤ k) : smoothPart k m = m := by
  unfold smoothPart
  have hsub : m.primeFactors ⊆ primesUpto k := by
    intro p hp
    rw [Nat.mem_primeFactors] at hp
    rw [mem_primesUpto]
    exact ⟨hp.1, (Nat.le_maxPrimeFac (Nat.ne_of_gt hm) hp.1 hp.2.1).trans hle⟩
  have hprod : ∏ p ∈ primesUpto k, p ^ m.factorization p =
      ∏ p ∈ m.primeFactors, p ^ m.factorization p := by
    refine (Finset.prod_subset hsub fun p _ hp_not ↦ ?_).symm
    have : m.factorization p = 0 := by
      by_contra hne
      apply hp_not
      exact Nat.mem_primeFactors.mpr
        ⟨(Nat.prime_of_mem_primeFactors (Finsupp.mem_support_iff.mpr hne)),
         Nat.dvd_of_mem_primeFactors (Finsupp.mem_support_iff.mpr hne), Nat.ne_of_gt hm⟩
    simp [this]
  rw [hprod, ← Nat.support_factorization]
  exact Nat.prod_factorization_pow_eq_self (Nat.ne_of_gt hm)

private lemma finsupp_sum_apply_nat {ι : Type*} (s : Finset ι) (g : ι → ℕ →₀ ℕ) (q : ℕ) :
    (∑ i ∈ s, g i) q = ∑ i ∈ s, g i q := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih => simp [Finset.sum_insert ha]

private lemma le_smoothPart_of_dvd {k m p : ℕ} (hm : 0 < m) (hp : p ∈ primesUpto k)
    (hdvd : p ∣ m) : p ≤ smoothPart k m := by
  have hp_prime := (mem_primesUpto.mp hp).1
  have hfac_pos : 1 ≤ m.factorization p :=
    Nat.Prime.factorization_pos_of_dvd hp_prime (Nat.ne_of_gt hm) hdvd
  have hp_dvd_pow : p ∣ p ^ m.factorization p := dvd_pow_self p (by omega)
  have hpow_dvd : p ^ m.factorization p ∣ smoothPart k m :=
    Finset.dvd_prod_of_mem (fun q ↦ q ^ m.factorization q) hp
  exact Nat.le_of_dvd (smoothPart_pos k m) (hp_dvd_pow.trans hpow_dvd)

private lemma factorization_smoothPart {k m q : ℕ} :
    (smoothPart k m).factorization q = if q ∈ primesUpto k then m.factorization q else 0 := by
  unfold smoothPart
  rw [Nat.factorization_prod (fun p hp ↦ pow_ne_zero _ (mem_primesUpto.mp hp).1.ne_zero)]
  rw [finsupp_sum_apply_nat]
  have hterm : ∀ p ∈ primesUpto k, (p ^ m.factorization p).factorization q =
      if p = q then m.factorization p else 0 := by
    intro p hp
    rw [Nat.factorization_pow, Finsupp.smul_apply, smul_eq_mul,
      Nat.Prime.factorization (mem_primesUpto.mp hp).1, Finsupp.single_apply]
    by_cases h : p = q <;> simp [h]
  rw [Finset.sum_congr rfl hterm]
  exact Finset.sum_ite_eq' (primesUpto k) q (fun p ↦ m.factorization p)

private lemma sum_factorization_erase_max_le (n k p : ℕ) (hp : p.Prime)
    (ip : ℕ) (hip_mem : ip ∈ Finset.Icc 1 k)
    (hip_max : ∀ i ∈ Finset.Icc 1 k, (n + i).factorization p ≤ (n + ip).factorization p) :
    ∑ i ∈ (Finset.Icc 1 k).erase ip, (n + i).factorization p ≤ k.factorial.factorization p := by
  set M := (n + ip).factorization p
  have hsum_eq : ∀ i ∈ (Finset.Icc 1 k).erase ip,
      (n + i).factorization p = ((Finset.Icc 1 M).filter fun a ↦ p ^ a ∣ n + i).card := by
    intro i hi
    have hi_Icc := Finset.mem_of_mem_erase hi
    have hi_pos : 0 < n + i := by
      have := (Finset.mem_Icc.mp hi_Icc).1; omega
    have hleM : (n + i).factorization p ≤ M := hip_max i hi_Icc
    have hfilt : (Finset.Icc 1 M).filter (fun a ↦ p ^ a ∣ n + i) =
        Finset.Icc 1 ((n + i).factorization p) := by
      ext a
      simp only [Finset.mem_filter, Finset.mem_Icc]
      rw [hp.pow_dvd_iff_le_factorization (Nat.ne_of_gt hi_pos)]
      omega
    rw [hfilt, Nat.card_Icc]
    omega
  rw [Finset.sum_congr rfl hsum_eq]
  simp_rw [Finset.card_eq_sum_ones, Finset.sum_filter]
  rw [Finset.sum_comm]
  have hterm_le : ∀ a ∈ Finset.Icc 1 M,
      (∑ i ∈ (Finset.Icc 1 k).erase ip, if p ^ a ∣ n + i then 1 else 0) ≤ k / p ^ a := by
    intro a ha
    have ha_bounds := Finset.mem_Icc.mp ha
    have hip_pos : 0 < n + ip := by
      have := (Finset.mem_Icc.mp hip_mem).1; omega
    have hip_dvd : p ^ a ∣ n + ip :=
      (hp.pow_dvd_iff_le_factorization (Nat.ne_of_gt hip_pos)).mpr ha_bounds.2
    have hcard_erase : (∑ i ∈ (Finset.Icc 1 k).erase ip, if p ^ a ∣ n + i then 1 else 0) + 1 =
        ((Finset.Icc 1 k).filter fun i ↦ p ^ a ∣ n + i).card := by
      rw [Finset.card_eq_sum_ones, Finset.sum_filter]
      have hadd := Finset.add_sum_erase (Finset.Icc 1 k)
        (fun i ↦ if p ^ a ∣ n + i then 1 else 0) hip_mem
      simp only [hip_dvd, ↓reduceIte] at hadd
      omega
    have hup := (card_multiples_Icc n k (p ^ a) (pow_pos hp.pos a)).2
    omega
  have h1 := Finset.sum_le_sum hterm_le
  -- Compare ∑_{a=1}^M (k / p^a) with k.factorial.factorization p
  have : Fact p.Prime := ⟨hp⟩
  rw [Nat.factorization_def k.factorial hp]
  set b := max (Nat.log p k + 1) (M + 1)
  rw [multiplicity_factorial (show Nat.log p k < b by omega)]
  have hsub : Finset.Icc 1 M ⊆ Finset.Ico 1 b := by
    intro a ha
    rw [Finset.mem_Icc] at ha
    rw [Finset.mem_Ico]
    omega
  exact h1.trans (Finset.sum_le_sum_of_subset hsub)

private lemma exists_exceptional_set_dvd_factorial (n k : ℕ) (hk : 1 ≤ k) :
    ∃ B ⊆ Finset.Icc 1 k, B.card ≤ Nat.primeCounting k ∧
      (∏ i ∈ (Finset.Icc 1 k) \ B, smoothPart k (n + i)) ∣ k.factorial := by
  have hIcc_ne : (Finset.Icc 1 k).Nonempty := ⟨1, Finset.mem_Icc.mpr ⟨le_rfl, hk⟩⟩
  have hex : ∀ p ∈ primesUpto k, ∃ ip ∈ Finset.Icc 1 k,
      ∀ i ∈ Finset.Icc 1 k, (n + i).factorization p ≤ (n + ip).factorization p := by
    intro p _
    exact Finset.exists_max_image (Finset.Icc 1 k) (fun i ↦ (n + i).factorization p) hIcc_ne
  classical
  choose ip hip_mem hip_max using hex
  let B : Finset ℕ := (primesUpto k).attach.image fun p ↦ ip p.1 p.2
  refine ⟨B, ?_, ?_, ?_⟩
  · intro x hx
    rw [Finset.mem_image] at hx
    rcases hx with ⟨⟨p, hp⟩, _, rfl⟩
    exact hip_mem p hp
  · calc B.card ≤ (primesUpto k).attach.card := Finset.card_image_le
      _ = (primesUpto k).card := Finset.card_attach
      _ = Nat.primeCounting k := by
        rw [Nat.primeCounting, Nat.primeCounting', Nat.count_eq_card_filter_range]
        congr 1
        ext p
        simp only [mem_primesUpto, Finset.mem_filter, Finset.mem_range]
        exact ⟨fun ⟨hp, hle⟩ ↦ ⟨by omega, hp⟩, fun ⟨hlt, hp⟩ ↦ ⟨hp, by omega⟩⟩
  · rw [← Nat.factorization_le_iff_dvd
      (Finset.prod_ne_zero_iff.mpr fun i _ ↦ Nat.ne_of_gt (smoothPart_pos k (n + i)))
      (Nat.factorial_ne_zero k)]
    intro p
    rw [Nat.factorization_prod (fun i _ ↦ Nat.ne_of_gt (smoothPart_pos k (n + i)))]
    rw [finsupp_sum_apply_nat]
    simp only [factorization_smoothPart]
    by_cases hp : p ∈ primesUpto k
    · simp only [hp, ↓reduceIte]
      have hip_in_B : ip p hp ∈ B :=
        Finset.mem_image.mpr ⟨⟨p, hp⟩, Finset.mem_attach _ _, rfl⟩
      have hsub : (Finset.Icc 1 k) \ B ⊆ (Finset.Icc 1 k).erase (ip p hp) := by
        intro i hi
        rw [Finset.mem_sdiff] at hi
        rw [Finset.mem_erase]
        exact ⟨fun heq ↦ hi.2 (heq ▸ hip_in_B), hi.1⟩
      exact (Finset.sum_le_sum_of_subset hsub).trans
        (sum_factorization_erase_max_le n k p (mem_primesUpto.mp hp).1 (ip p hp)
          (hip_mem p hp) (hip_max p hp))
    · simp [hp]

/-! ### Part 4: Combining all estimates for `erdos_1184.variants.lower` -/

private lemma multi_interval_prime_recip_ge (R : ℕ) :
    ∀ᶠ k : ℕ in atTop,
      let β : ℝ := 1 / (3 * (2 : ℝ) ^ R)
      let P := (primesUpto ⌊(k : ℝ) ^ ((1 : ℝ) / 3)⌋₊).filter
        (fun p ↦ ⌊(k : ℝ) ^ β⌋₊ < p)
      (R : ℝ) / 4 ≤ ∑ p ∈ P, (1 : ℝ) / p := by
  set β : ℝ := 1 / (3 * (2 : ℝ) ^ R)
  have hβ_pos : 0 < β := by positivity
  have hlog_tendsto : Tendsto (fun k : ℕ ↦ Real.log (k : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hpow_tendsto : Tendsto (fun k : ℕ ↦ (k : ℝ) ^ β) atTop atTop :=
    (tendsto_rpow_atTop hβ_pos).comp tendsto_natCast_atTop_atTop
  filter_upwards [hpow_tendsto.eventually_ge_atTop 4,
    hlog_tendsto.eventually_ge_atTop (100 / β)] with k hk_pow hk_log
  have hk_ge2 : (2 : ℝ) ≤ (k : ℝ) := by
    by_contra hlt
    push Not at hlt
    have hk_le : (k : ℝ) ^ β ≤ 2 ^ β := by
      rcases Nat.eq_zero_or_pos k with rfl | hkpos
      · simp [Real.zero_rpow (ne_of_gt hβ_pos)]; positivity
      · exact Real.rpow_le_rpow (by positivity) (le_of_lt hlt) (le_of_lt hβ_pos)
    have h2β : (2 : ℝ) ^ β ≤ 2 := by
      have hβ1 : β ≤ 1 := by
        have h1 : (1 : ℝ) ≤ (2 : ℝ) ^ R := one_le_pow₀ (by norm_num)
        rw [div_le_one (by positivity)]; linarith
      calc (2 : ℝ) ^ β ≤ (2 : ℝ) ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by norm_num) hβ1
        _ = 2 := Real.rpow_one 2
    linarith
  have hk_pos : (0 : ℝ) < (k : ℝ) := by linarith
  have hlogk_pos : 0 < Real.log (k : ℝ) := Real.log_pos (by linarith)
  let A : ℕ → ℕ := fun r ↦ ⌊(k : ℝ) ^ (1 / (3 * (2 : ℝ) ^ r))⌋₊
  have hA_mono : ∀ r, A (r + 1) ≤ A r := by
    intro r
    apply Nat.floor_mono
    apply Real.rpow_le_rpow_of_exponent_le (by linarith)
    apply div_le_div_of_nonneg_left (by norm_num) (by positivity)
    have : (2 : ℝ) ^ r ≤ (2 : ℝ) ^ (r + 1) := by
      rw [pow_succ]; linarith [show (0 : ℝ) < (2 : ℝ) ^ r by positivity]
    linarith
  have hA_anti : Antitone A := antitone_nat_of_succ_le hA_mono
  have hA_ge4 : ∀ r ≤ R, (4 : ℝ) ≤ (k : ℝ) ^ (1 / (3 * (2 : ℝ) ^ r)) := by
    intro r hr
    refine hk_pow.trans ?_
    apply Real.rpow_le_rpow_of_exponent_le (by linarith)
    apply div_le_div_of_nonneg_left (by norm_num) (by positivity)
    have : (2 : ℝ) ^ r ≤ (2 : ℝ) ^ R := pow_le_pow_right₀ (by norm_num) hr
    linarith
  have hinterval : ∀ r ∈ Finset.Icc 1 R,
      (1 : ℝ) / 4 ≤ ∑ p ∈ (primesUpto (A (r - 1))).filter (fun p ↦ A r < p), (1 : ℝ) / p := by
    intro r hr
    rw [Finset.mem_Icc] at hr
    set e : ℝ := 1 / (3 * (2 : ℝ) ^ r)
    have he_pos : 0 < e := by positivity
    have he_ge_β : β ≤ e := by
      apply div_le_div_of_nonneg_left (by norm_num) (by positivity)
      have : (2 : ℝ) ^ r ≤ (2 : ℝ) ^ R := pow_le_pow_right₀ (by norm_num) hr.2
      linarith
    have h2e : 1 / (3 * (2 : ℝ) ^ (r - 1)) = 2 * e := by
      have hr1 : r = (r - 1) + 1 := by omega
      conv_rhs => rw [show e = 1 / (3 * (2 : ℝ) ^ r) from rfl, hr1, pow_succ]
      field_simp
    have hAr_ge4 : (4 : ℝ) ≤ (k : ℝ) ^ e := hA_ge4 r hr.2
    have hAr_pos : 1 ≤ A r := by
      have : 4 ≤ A r := Nat.le_floor hAr_ge4
      omega
    have hAr_le_real : (A r : ℝ) ≤ (k : ℝ) ^ e := Nat.floor_le (by positivity)
    have hAr1_eq : A (r - 1) = ⌊(k : ℝ) ^ (2 * e)⌋₊ := by
      dsimp only [A]
      rw [h2e]
    have hAr1_ge_real : (k : ℝ) ^ (2 * e) - 1 ≤ (A (r - 1) : ℝ) := by
      have h := Nat.sub_one_lt_floor ((k : ℝ) ^ (2 * e))
      rw [hAr1_eq]
      linarith
    have hAr1_ge_half : (k : ℝ) ^ (2 * e) / 2 ≤ (A (r - 1) : ℝ) := by
      have hge4 : (4 : ℝ) ≤ (k : ℝ) ^ (2 * e) := by rw [← h2e]; exact hA_ge4 (r - 1) (by omega)
      linarith
    have hAr_lt_Ar1 : A r < A (r - 1) := by
      have hsq : (k : ℝ) ^ (2 * e) = (k : ℝ) ^ e * (k : ℝ) ^ e := by
        rw [← Real.rpow_add hk_pos]; ring_nf
      have hgt : (A r : ℝ) + 1 < (A (r - 1) : ℝ) := by nlinarith
      exact_mod_cast (show (A r : ℝ) < (A (r - 1) : ℝ) by linarith)
    have hlog_Ar : Real.log (A r : ℝ) ≤ e * Real.log (k : ℝ) := by
      calc Real.log (A r : ℝ) ≤ Real.log ((k : ℝ) ^ e) :=
            Real.log_le_log (by positivity) hAr_le_real
        _ = e * Real.log (k : ℝ) := Real.log_rpow hk_pos e
    have hlog_Ar1_ge : 2 * e * Real.log (k : ℝ) - 1 ≤ Real.log (A (r - 1) : ℝ) := by
      have h1 : Real.log ((k : ℝ) ^ (2 * e) / 2) ≤ Real.log (A (r - 1) : ℝ) :=
        Real.log_le_log (by positivity) hAr1_ge_half
      rw [Real.log_div (by positivity) (by norm_num), Real.log_rpow hk_pos (2 * e)] at h1
      have hlog2 : Real.log 2 ≤ 1 := by
        have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 2 by norm_num)
        linarith
      linarith
    have helog : 100 ≤ e * Real.log (k : ℝ) := by
      have h1 : β * Real.log (k : ℝ) ≥ 100 := by
        have := (div_le_iff₀ hβ_pos).mp hk_log
        linarith
      nlinarith
    have hlog_Ar1_pos : 0 < Real.log (A (r - 1) : ℝ) := by linarith
    have hmain := sum_inv_primes_Ioc_ge hAr_pos hAr_lt_Ar1
    have hfrac1 : Real.log (A r : ℝ) / Real.log (A (r - 1) : ℝ) ≤ 5 / 9 := by
      rw [div_le_iff₀ hlog_Ar1_pos]
      nlinarith
    have hfrac2 : 9 / Real.log (A (r - 1) : ℝ) ≤ 1 / 9 := by
      rw [div_le_iff₀ hlog_Ar1_pos]
      nlinarith
    linarith
  -- Sum over the R disjoint intervals inside P
  let I : ℕ → Finset ℕ := fun r ↦ (primesUpto (A (r - 1))).filter (fun p ↦ A r < p)
  have hdisj : Set.PairwiseDisjoint (Finset.Icc 1 R : Set ℕ) I := by
    intro r₁ hr₁ r₂ hr₂ hne
    dsimp only [Function.onFun]
    rw [Finset.disjoint_left]
    intro p hp₁ hp₂
    simp only [I, Finset.mem_filter, mem_primesUpto] at hp₁ hp₂
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have : A (r₂ - 1) ≤ A r₁ := hA_anti (by omega)
      omega
    · have : A (r₁ - 1) ≤ A r₂ := hA_anti (by omega)
      omega
  have hsub : (Finset.Icc 1 R).biUnion I ⊆
      (primesUpto (A 0)).filter (fun p ↦ A R < p) := by
    intro p hp
    rw [Finset.mem_biUnion] at hp
    rcases hp with ⟨r, hr, hpr⟩
    rw [Finset.mem_Icc] at hr
    simp only [I, Finset.mem_filter, mem_primesUpto] at hpr ⊢
    have h1 : A (r - 1) ≤ A 0 := hA_anti (Nat.zero_le _)
    have h2 : A R ≤ A r := hA_anti hr.2
    exact ⟨⟨hpr.1.1, hpr.1.2.trans h1⟩, lt_of_le_of_lt h2 hpr.2⟩
  have hA0 : A 0 = ⌊(k : ℝ) ^ ((1 : ℝ) / 3)⌋₊ := by simp [A]
  have hAR : A R = ⌊(k : ℝ) ^ β⌋₊ := by simp [A, β]
  have hsum_ge : (R : ℝ) / 4 ≤ ∑ p ∈ (Finset.Icc 1 R).biUnion I, (1 : ℝ) / p := by
    rw [Finset.sum_biUnion hdisj]
    have h1 := Finset.sum_le_sum hinterval
    rw [Finset.sum_const, Nat.card_Icc, show R + 1 - 1 = R by omega, nsmul_eq_mul] at h1
    linarith
  have hsum_le : ∑ p ∈ (Finset.Icc 1 R).biUnion I, (1 : ℝ) / p ≤
      ∑ p ∈ (primesUpto (A 0)).filter (fun p ↦ A R < p), (1 : ℝ) / p :=
    Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ ↦ by positivity
  dsimp only
  rw [← hA0, ← hAR]
  exact hsum_ge.trans hsum_le

end Proof

/--
Erdős [Er76e, Theorem 2]: to every $\alpha>1$ there is an $\varepsilon_\alpha>0$ so that for
$k>k_0(\alpha)$ and $n>k^\alpha-k$
$$f(n,k)>k\left(1-\frac{1}{\alpha}+\varepsilon_\alpha\right).$$
Erdős gives an outline of the proof.
-/
theorem erdos_1184.variants.lower (α : ℝ) (hα : 1 < α) :
    ∃ ε > 0, ∀ᶠ k : ℕ in atTop, ∀ n : ℕ, (k : ℝ) ^ α - k < n →
      k * (1 - 1 / α + ε) < (f n k : ℝ) := by
  set δ : ℝ := 1 - 1 / α
  have hδ_pos : 0 < δ := by
    rw [sub_pos, div_lt_one (by linarith)]
    exact hα
  set R : ℕ := Nat.ceil (8 / δ) + 1
  have hR_bound : 2 / δ ≤ (R : ℝ) / 4 := by
    have h1 : 8 / δ ≤ (Nat.ceil (8 / δ) : ℝ) := Nat.le_ceil _
    have h2 : (R : ℝ) = (Nat.ceil (8 / δ) : ℝ) + 1 := by simp [R]
    have h3 : (8 / δ) / 4 = 2 / δ := by ring
    linarith
  set β : ℝ := 1 / (3 * (2 : ℝ) ^ R)
  have hβ_pos : 0 < β := by positivity
  set ε : ℝ := β * δ / (4 * α)
  have hε_pos : 0 < ε := by positivity
  refine ⟨ε, hε_pos, ?_⟩
  -- Asymptotic helpers as k → ∞
  have h_recip := multi_interval_prime_recip_ge R
  have h_pi_o : Tendsto (fun k : ℕ ↦ (Nat.primeCounting k : ℝ) / k) atTop (𝓝 0) := by
    refine squeeze_zero_norm' ?_ (show Tendsto (fun k : ℕ ↦ Real.log 4 / Real.log (Real.sqrt k) + 1 / Real.sqrt k) atTop (𝓝 0) by
      have hsq : Tendsto (fun k : ℕ ↦ Real.sqrt (k : ℝ)) atTop atTop :=
        Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop
      have h1 : Tendsto (fun k : ℕ ↦ Real.log 4 / Real.log (Real.sqrt k)) atTop (𝓝 0) :=
        tendsto_const_nhds.div_atTop (Real.tendsto_log_atTop.comp hsq)
      have h2 : Tendsto (fun k : ℕ ↦ (1 : ℝ) / Real.sqrt k) atTop (𝓝 0) :=
        tendsto_const_nhds.div_atTop hsq
      simpa using h1.add h2)
    filter_upwards [eventually_ge_atTop 4] with k hk
    have hk_pos : (0 : ℝ) < (k : ℝ) := by positivity
    have hpi := Chebyshev.pi_le_log4_mul_div (x := (k : ℝ)) (by exact_mod_cast (by omega : 1 < k))
    rw [Nat.floor_natCast] at hpi
    rw [Real.norm_of_nonneg (by positivity)]
    have hdiv : (Nat.primeCounting k : ℝ) / k ≤
        (Real.log 4 * (k : ℝ) / Real.log (Real.sqrt k) + Real.sqrt k) / k :=
      div_le_div_of_nonneg_right hpi (le_of_lt hk_pos)
    have hsimp : (Real.log 4 * (k : ℝ) / Real.log (Real.sqrt k) + Real.sqrt k) / k =
        Real.log 4 / Real.log (Real.sqrt k) + 1 / Real.sqrt k := by
      have hsq_pos : (0 : ℝ) < Real.sqrt (k : ℝ) := Real.sqrt_pos.mpr hk_pos
      have hsq_mul : Real.sqrt (k : ℝ) * Real.sqrt (k : ℝ) = (k : ℝ) := Real.mul_self_sqrt (le_of_lt hk_pos)
      have h1 : (Real.log 4 * (k : ℝ) / Real.log (Real.sqrt k)) / (k : ℝ) =
          Real.log 4 / Real.log (Real.sqrt k) := by
        rw [div_div, mul_div_mul_right _ _ (ne_of_gt hk_pos)]
      have h2 : Real.sqrt (k : ℝ) / (k : ℝ) = 1 / Real.sqrt (k : ℝ) := by
        rw [div_eq_div_iff (ne_of_gt hk_pos) (ne_of_gt hsq_pos)]
        linarith
      rw [add_div, h1, h2]
    linarith
  have h_k23_o : Tendsto (fun k : ℕ ↦ 4 * (k : ℝ) ^ ((2 : ℝ) / 3) / k) atTop (𝓝 0) := by
    have h1 : Tendsto (fun k : ℕ ↦ (4 : ℝ) / (k : ℝ) ^ ((1 : ℝ) / 3)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop ((tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 3)).comp
        tendsto_natCast_atTop_atTop)
    refine h1.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with k hk
    have hk_pos : (0 : ℝ) < (k : ℝ) := by positivity
    have hpow : (k : ℝ) ^ ((2 : ℝ) / 3) * (k : ℝ) ^ ((1 : ℝ) / 3) = (k : ℝ) := by
      rw [← Real.rpow_add hk_pos]
      norm_num
    field_simp
    linarith
  have hsub_zero : Tendsto (fun k : ℕ ↦ (k : ℝ) ^ (1 - α)) atTop (𝓝 0) := by
    have h := (tendsto_rpow_neg_atTop (show 0 < α - 1 by linarith)).comp tendsto_natCast_atTop_atTop
    exact h.congr fun k ↦ by dsimp only [Function.comp_apply]; congr 1; ring
  have h_log_ratio : Tendsto (fun k : ℕ ↦ Real.log ((k : ℝ) ^ α - k) / Real.log (k : ℝ)) atTop (𝓝 α) := by
    have h1sub : Tendsto (fun k : ℕ ↦ 1 - (k : ℝ) ^ (1 - α)) atTop (𝓝 1) := by
      simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub hsub_zero
    have hlog1 : Tendsto (fun k : ℕ ↦ Real.log (1 - (k : ℝ) ^ (1 - α)) / Real.log (k : ℝ)) atTop (𝓝 0) := by
      have hnum : Tendsto (fun k : ℕ ↦ Real.log (1 - (k : ℝ) ^ (1 - α))) atTop (𝓝 0) := by
        simpa [Function.comp_def] using (Real.continuousAt_log (by norm_num : (1 : ℝ) ≠ 0)).tendsto.comp h1sub
      simpa using hnum.div_atTop (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)
    have hadd : Tendsto (fun k : ℕ ↦ α + Real.log (1 - (k : ℝ) ^ (1 - α)) / Real.log (k : ℝ)) atTop (𝓝 α) := by
      simpa using tendsto_const_nhds.add hlog1
    refine hadd.congr' ?_
    filter_upwards [eventually_ge_atTop 2, hsub_zero.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2))]
      with k hk hlt
    have hk_pos : (0 : ℝ) < (k : ℝ) := by positivity
    have hlogk_ne : Real.log (k : ℝ) ≠ 0 := ne_of_gt (Real.log_pos (by exact_mod_cast (by omega : 1 < k)))
    have hfac : (k : ℝ) ^ α - (k : ℝ) = (k : ℝ) ^ α * (1 - (k : ℝ) ^ (1 - α)) := by
      rw [mul_sub, mul_one, ← Real.rpow_add hk_pos]
      simp
    rw [hfac, Real.log_mul (by positivity) (by linarith), Real.log_rpow hk_pos α]
    field_simp
  -- Pick a small slack η > 0 so all error terms fit comfortably inside ε
  set η : ℝ := min (δ / 16) (ε / 16)
  have hη_pos : 0 < η := lt_min (by positivity) (by positivity)
  have h_rpow_gt : Tendsto (fun k : ℕ ↦ (k : ℝ) ^ α - (k : ℝ)) atTop atTop := by
    have hpow : Tendsto (fun k : ℕ ↦ (k : ℝ) ^ α) atTop atTop :=
      (tendsto_rpow_atTop (by linarith)).comp tendsto_natCast_atTop_atTop
    have hhalf : Tendsto (fun k : ℕ ↦ (k : ℝ) ^ α * (1 / 2)) atTop atTop :=
      hpow.atTop_mul_const (by norm_num : (0 : ℝ) < 1 / 2)
    refine tendsto_atTop_mono' atTop ?_ hhalf
    filter_upwards [eventually_ge_atTop 1,
      hsub_zero.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2))] with k hk hlt
    have hk_pos : (0 : ℝ) < (k : ℝ) := by positivity
    have hfac : (k : ℝ) ^ α - (k : ℝ) = (k : ℝ) ^ α * (1 - (k : ℝ) ^ (1 - α)) := by
      rw [mul_sub, mul_one, ← Real.rpow_add hk_pos]; simp
    rw [hfac]
    have hpow_pos : (0 : ℝ) ≤ (k : ℝ) ^ α := by positivity
    nlinarith
  -- Also ensure 1 / log_ratio is close to 1 / α
  have h_inv_ratio : Tendsto (fun k : ℕ ↦ Real.log (k : ℝ) / Real.log ((k : ℝ) ^ α - k)) atTop (𝓝 (1 / α)) := by
    have h := h_log_ratio.inv₀ (by linarith)
    simpa [one_div] using h
  filter_upwards [eventually_ge_atTop 8, h_recip,
    h_pi_o.eventually (gt_mem_nhds hη_pos),
    h_k23_o.eventually (gt_mem_nhds hη_pos),
    h_rpow_gt.eventually_ge_atTop 2,
    h_inv_ratio.eventually (gt_mem_nhds (show 1 / α < 1 / α + η by linarith))]
    with k hk8 hM_ge hpi_lt hk23_lt hk_rpow2 hinv_lt
  intro n hn
  have hk_pos : (0 : ℝ) < (k : ℝ) := by positivity
  have hlogk_pos : 0 < Real.log (k : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < k))
  -- Setup sets S, B, S', T', P, A_c
  let S : Finset ℕ := (Finset.Icc 1 k).filter fun i ↦ (n + i).maxPrimeFac ≤ k
  have hf_add_S : f n k + S.card = k := by
    unfold f
    have hdisj : Disjoint ((Finset.Icc 1 k).filter fun i ↦ k < (n + i).maxPrimeFac) S := by
      rw [Finset.disjoint_left]
      intro i h1 h2
      simp only [S, Finset.mem_filter] at h1 h2
      omega
    have hunion : ((Finset.Icc 1 k).filter fun i ↦ k < (n + i).maxPrimeFac) ∪ S = Finset.Icc 1 k := by
      ext i
      simp only [S, Finset.mem_union, Finset.mem_filter]
      constructor
      · rintro (⟨hi, _⟩ | ⟨hi, _⟩) <;> exact hi
      · intro hi
        by_cases h : k < (n + i).maxPrimeFac
        · exact Or.inl ⟨hi, h⟩
        · exact Or.inr ⟨hi, by omega⟩
    rw [← Finset.card_union_of_disjoint hdisj, hunion, Nat.card_Icc]
    omega
  obtain ⟨B, hB_sub, hB_card, hdvd_fac⟩ := exists_exceptional_set_dvd_factorial n k (by omega)
  let S' : Finset ℕ := S \ B
  let T' : Finset ℕ := ((Finset.Icc 1 k) \ S) \ B
  let P : Finset ℕ := (primesUpto ⌊(k : ℝ) ^ ((1 : ℝ) / 3)⌋₊).filter (fun p ↦ ⌊(k : ℝ) ^ β⌋₊ < p)
  let A_c : Finset ℕ := (Finset.Icc 1 k).filter fun j ↦ ∀ p ∈ P, ¬ p ∣ n + j
  let M : ℝ := ∑ p ∈ P, (1 : ℝ) / p
  have hM_ge' : 2 / δ ≤ M := hR_bound.trans hM_ge
  have hM_ge1 : 1 ≤ M := by
    have hδ_le1 : δ ≤ 1 := by
      have : (0 : ℝ) < 1 / α := by positivity
      linarith
    have : 2 ≤ 2 / δ := by rw [le_div_iff₀ hδ_pos]; linarith
    linarith
  have hP_prime : ∀ p ∈ P, p.Prime := fun p hp ↦ (mem_primesUpto.mp (Finset.mem_filter.mp hp).1).1
  have hP_card_le : (P.card : ℝ) ≤ (k : ℝ) ^ ((1 : ℝ) / 3) := by
    have hsub : P ⊆ Finset.Icc 1 ⌊(k : ℝ) ^ ((1 : ℝ) / 3)⌋₊ := by
      intro p hp
      have hp' := mem_primesUpto.mp (Finset.mem_filter.mp hp).1
      exact Finset.mem_Icc.mpr ⟨hp'.1.one_le, hp'.2⟩
    have hc : P.card ≤ ⌊(k : ℝ) ^ ((1 : ℝ) / 3)⌋₊ := by
      calc P.card ≤ (Finset.Icc 1 ⌊(k : ℝ) ^ ((1 : ℝ) / 3)⌋₊).card := Finset.card_le_card hsub
        _ = ⌊(k : ℝ) ^ ((1 : ℝ) / 3)⌋₊ := by rw [Nat.card_Icc]; omega
    exact (Nat.cast_le.mpr hc).trans (Nat.floor_le (by positivity))
  have hM_le_Pcard : M ≤ P.card := by
    calc M = ∑ p ∈ P, (1 : ℝ) / p := rfl
      _ ≤ ∑ _p ∈ P, (1 : ℝ) := Finset.sum_le_sum fun p hp ↦ by
        have hp1 : (1 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (hP_prime p hp).one_le
        exact div_le_one_of_le₀ hp1 (by linarith)
      _ = P.card := by simp
  -- Bound |A_c| via second moment
  have hAc_bound : (A_c.card : ℝ) ≤ (δ / 2 + η) * k := by
    have h2 := second_moment_rough_bound n k P hP_prime
    have hP2 : (2 * M + 1) * P.card + (P.card : ℝ) ^ 2 ≤ 4 * (k : ℝ) ^ ((2 : ℝ) / 3) := by
      have h1 : (2 * M + 1) * P.card + (P.card : ℝ) ^ 2 ≤ 3 * (P.card : ℝ) ^ 2 + P.card := by
        nlinarith [hM_le_Pcard]
      have hP1 : (P.card : ℝ) ≤ (P.card : ℝ) ^ 2 := by
        rcases Nat.eq_zero_or_pos P.card with h0 | hpos
        · simp [h0]
        · have : (1 : ℝ) ≤ P.card := by exact_mod_cast hpos
          nlinarith
      have hPsq : (P.card : ℝ) ^ 2 ≤ (k : ℝ) ^ ((2 : ℝ) / 3) := by
        have h := sq_le_sq' (by linarith [Nat.cast_nonneg (α := ℝ) P.card]) hP_card_le
        rw [← Real.rpow_natCast ((k : ℝ) ^ ((1 : ℝ) / 3)) 2, ← Real.rpow_mul (le_of_lt hk_pos)] at h
        norm_num at h
        exact h
      linarith
    have hM_pos : 0 < M := by linarith
    have hdiv_M2 : (A_c.card : ℝ) ≤ (k : ℝ) / M + 4 * (k : ℝ) ^ ((2 : ℝ) / 3) / M ^ 2 := by
      have hM2_pos : 0 < M ^ 2 := sq_pos_of_pos hM_pos
      rw [show (k : ℝ) / M + 4 * (k : ℝ) ^ ((2 : ℝ) / 3) / M ^ 2 =
          ((k : ℝ) * M + 4 * (k : ℝ) ^ ((2 : ℝ) / 3)) / M ^ 2 by field_simp]
      rw [le_div_iff₀ hM2_pos]
      linarith
    have hk_M : (k : ℝ) / M ≤ (δ / 2) * k := by
      rw [div_le_iff₀ hM_pos]
      have : (2 : ℝ) ≤ M * δ := by
        have := (div_le_iff₀ hδ_pos).mp hM_ge'
        linarith
      nlinarith
    have hrem : 4 * (k : ℝ) ^ ((2 : ℝ) / 3) / M ^ 2 ≤ η * k := by
      have hM2_ge1 : (1 : ℝ) ≤ M ^ 2 := by nlinarith
      have h1 : 4 * (k : ℝ) ^ ((2 : ℝ) / 3) / M ^ 2 ≤ 4 * (k : ℝ) ^ ((2 : ℝ) / 3) :=
        div_le_self (by positivity) hM2_ge1
      have h2 : 4 * (k : ℝ) ^ ((2 : ℝ) / 3) < η * k := (div_lt_iff₀ hk_pos).mp hk23_lt
      linarith
    linarith
  -- Main log-product inequality from ∏_{i ∈ Icc 1 k \ B} smoothPart k (n + i) ∣ k!
  have hprod_le_fac : (∏ i ∈ (Finset.Icc 1 k) \ B, smoothPart k (n + i)) ≤ k.factorial :=
    Nat.le_of_dvd (Nat.factorial_pos k) hdvd_fac
  have hlog_prod_le : ∑ i ∈ (Finset.Icc 1 k) \ B, Real.log (smoothPart k (n + i) : ℝ) ≤
      (k : ℝ) * Real.log (k : ℝ) := by
    have h1 : Real.log ((∏ i ∈ (Finset.Icc 1 k) \ B, smoothPart k (n + i) : ℕ) : ℝ) ≤
        Real.log (k.factorial : ℝ) := by
      refine Real.log_le_log ?_ (by exact_mod_cast hprod_le_fac)
      have : 0 < ∏ i ∈ (Finset.Icc 1 k) \ B, smoothPart k (n + i) :=
        Finset.prod_pos fun i _ ↦ smoothPart_pos k (n + i)
      exact_mod_cast this
    rw [Nat.cast_prod, Real.log_prod] at h1
    · exact h1.trans (log_factorial_le k)
    · intro i _
      exact ne_of_gt (by exact_mod_cast smoothPart_pos k (n + i))
  -- Split Icc 1 k \ B = S' ∪ T'
  have hST_disj : Disjoint S' T' := by
    rw [Finset.disjoint_left]
    intro i h1 h2
    simp only [S', T', Finset.mem_sdiff] at h1 h2
    exact h2.1.2 h1.1
  have hST_union : S' ∪ T' = (Finset.Icc 1 k) \ B := by
    ext i
    simp only [S', T', Finset.mem_union, Finset.mem_sdiff]
    constructor
    · rintro (⟨hS, hB⟩ | ⟨⟨hI, _⟩, hB⟩)
      · exact ⟨(Finset.mem_filter.mp hS).1, hB⟩
      · exact ⟨hI, hB⟩
    · rintro ⟨hI, hB⟩
      by_cases hS : i ∈ S
      · exact Or.inl ⟨hS, hB⟩
      · exact Or.inr ⟨⟨hI, hS⟩, hB⟩
  rw [← hST_union, Finset.sum_union hST_disj] at hlog_prod_le
  -- Lower bound S' sum: every i ∈ S' has smoothPart k (n + i) = n + i > k^α - k
  have hS'_sum_ge : (S'.card : ℝ) * Real.log ((k : ℝ) ^ α - k) ≤
      ∑ i ∈ S', Real.log (smoothPart k (n + i) : ℝ) := by
    calc (S'.card : ℝ) * Real.log ((k : ℝ) ^ α - k)
        = ∑ _i ∈ S', Real.log ((k : ℝ) ^ α - k) := by simp
      _ ≤ ∑ i ∈ S', Real.log (smoothPart k (n + i) : ℝ) := by
        refine Finset.sum_le_sum fun i hi ↦ ?_
        have hiS := (Finset.mem_sdiff.mp hi).1
        have hi_filt := Finset.mem_filter.mp hiS
        have hi_pos : 0 < n + i := by
          have := (Finset.mem_Icc.mp hi_filt.1).1; omega
        rw [smoothPart_eq_self_of_maxPrimeFac_le hi_pos hi_filt.2]
        refine Real.log_le_log (by linarith) ?_
        have : (n : ℝ) ≤ ((n + i : ℕ) : ℝ) := by exact_mod_cast Nat.le_add_right n i
        linarith
  -- Lower bound T' sum: every j ∈ T' \ A_c has some p ∈ P dividing n + j, so smoothPart ≥ p > k^β
  have hT'_sum_ge : ((T' \ A_c).card : ℝ) * (β * Real.log (k : ℝ)) ≤
      ∑ j ∈ T', Real.log (smoothPart k (n + j) : ℝ) := by
    have hsub : T' \ A_c ⊆ T' := Finset.sdiff_subset
    have h1 : ∑ j ∈ T' \ A_c, Real.log (smoothPart k (n + j) : ℝ) ≤
        ∑ j ∈ T', Real.log (smoothPart k (n + j) : ℝ) :=
      Finset.sum_le_sum_of_subset_of_nonneg hsub fun j _ _ ↦
        Real.log_nonneg (by exact_mod_cast smoothPart_pos k (n + j))
    have h2 : ((T' \ A_c).card : ℝ) * (β * Real.log (k : ℝ)) ≤
        ∑ j ∈ T' \ A_c, Real.log (smoothPart k (n + j) : ℝ) := by
      calc ((T' \ A_c).card : ℝ) * (β * Real.log (k : ℝ))
          = ∑ _j ∈ T' \ A_c, (β * Real.log (k : ℝ)) := by simp
        _ ≤ ∑ j ∈ T' \ A_c, Real.log (smoothPart k (n + j) : ℝ) := by
          refine Finset.sum_le_sum fun j hj ↦ ?_
          rw [Finset.mem_sdiff] at hj
          have hj_Icc : j ∈ Finset.Icc 1 k := (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp hj.1).1).1
          have hj_pos : 0 < n + j := by
            have := (Finset.mem_Icc.mp hj_Icc).1; omega
          have hex_p : ∃ p ∈ P, p ∣ n + j := by
            by_contra hall
            push Not at hall
            exact hj.2 (Finset.mem_filter.mpr ⟨hj_Icc, hall⟩)
          rcases hex_p with ⟨p, hpP, hdvd⟩
          have hp_mem : p ∈ primesUpto k := by
            have hp1 := mem_primesUpto.mp (Finset.mem_filter.mp hpP).1
            have hle_k : ⌊(k : ℝ) ^ ((1 : ℝ) / 3)⌋₊ ≤ k := by
              apply Nat.floor_le_of_le
              calc (k : ℝ) ^ ((1 : ℝ) / 3) ≤ (k : ℝ) ^ (1 : ℝ) :=
                    Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast (by omega : 1 ≤ k)) (by norm_num)
                _ = (k : ℝ) := Real.rpow_one _
            exact mem_primesUpto.mpr ⟨hp1.1, hp1.2.trans hle_k⟩
          have hp_gt_kβ : (k : ℝ) ^ β < (p : ℝ) := by
            have hgt := (Finset.mem_filter.mp hpP).2
            exact lt_of_lt_of_le (Nat.lt_floor_add_one _) (by exact_mod_cast hgt)
          have hle_sp : (p : ℝ) ≤ (smoothPart k (n + j) : ℝ) := by
            exact_mod_cast le_smoothPart_of_dvd hj_pos hp_mem hdvd
          rw [← Real.log_rpow hk_pos β]
          exact Real.log_le_log (by positivity) (le_of_lt (lt_of_lt_of_le hp_gt_kβ hle_sp))
    exact h2.trans h1
  -- Combined inequality
  have hcomb : (S'.card : ℝ) * Real.log ((k : ℝ) ^ α - k) +
      ((T' \ A_c).card : ℝ) * (β * Real.log (k : ℝ)) ≤ (k : ℝ) * Real.log (k : ℝ) := by
    linarith only [hlog_prod_le, hS'_sum_ge, hT'_sum_ge]
  have hlog_rpow_pos : 0 < Real.log ((k : ℝ) ^ α - k) := Real.log_pos (by linarith only [hk_rpow2])
  -- Step 1: rough upper bound on |S'|
  have hS'_rough : (S'.card : ℝ) ≤ (1 / α + η) * k := by
    have h1 : (S'.card : ℝ) * Real.log ((k : ℝ) ^ α - k) ≤ (k : ℝ) * Real.log (k : ℝ) := by
      have hnn : 0 ≤ ((T' \ A_c).card : ℝ) * (β * Real.log (k : ℝ)) := by positivity
      linarith only [hcomb, hnn]
    have h2 : (S'.card : ℝ) ≤ (k : ℝ) * (Real.log (k : ℝ) / Real.log ((k : ℝ) ^ α - k)) := by
      rw [← mul_div_assoc, le_div_iff₀ hlog_rpow_pos]
      exact h1
    have h3 : (k : ℝ) * (Real.log (k : ℝ) / Real.log ((k : ℝ) ^ α - k)) ≤ (k : ℝ) * (1 / α + η) :=
      mul_le_mul_of_nonneg_left (le_of_lt hinv_lt) (le_of_lt hk_pos)
    linarith only [h2, h3]
  -- Step 2: lower bound on |T'| and |T' \ A_c|
  have hB_lt_ηk : (B.card : ℝ) ≤ η * k := by
    have h1 : (B.card : ℝ) ≤ (Nat.primeCounting k : ℝ) := by exact_mod_cast hB_card
    have h2 : (Nat.primeCounting k : ℝ) < η * k := (div_lt_iff₀ hk_pos).mp hpi_lt
    linarith only [h1, h2]
  have hST_card : S'.card + T'.card + B.card = k := by
    have h1 : (S' ∪ T').card = S'.card + T'.card := Finset.card_union_of_disjoint hST_disj
    rw [hST_union, Finset.card_sdiff, Finset.inter_eq_left.mpr hB_sub, Nat.card_Icc] at h1
    have hB_le : B.card ≤ k := by
      have := Finset.card_le_card hB_sub
      rw [Nat.card_Icc] at this; omega
    omega
  have hT'_ge : (δ - 2 * η) * k ≤ (T'.card : ℝ) := by
    have hST_r : (S'.card : ℝ) + (T'.card : ℝ) + (B.card : ℝ) = (k : ℝ) := by exact_mod_cast hST_card
    have hδ_def : δ = 1 - 1 / α := rfl
    linarith only [hST_r, hS'_rough, hB_lt_ηk, hδ_def]
  have hT'Ac_ge : (δ / 2 - 3 * η) * k ≤ ((T' \ A_c).card : ℝ) := by
    have hcard : T'.card ≤ (T' \ A_c).card + A_c.card := by
      have h1 : T' ⊆ (T' \ A_c) ∪ A_c := by
        intro x hx
        by_cases h : x ∈ A_c
        · exact Finset.mem_union_right _ h
        · exact Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨hx, h⟩)
      exact (Finset.card_le_card h1).trans (Finset.card_union_le _ _)
    have hcard_r : (T'.card : ℝ) ≤ ((T' \ A_c).card : ℝ) + (A_c.card : ℝ) := by exact_mod_cast hcard
    linarith only [hcard_r, hT'_ge, hAc_bound]
  -- Step 3: sharper upper bound on |S'|
  have hT'Ac_ge' : (5 / 16 * δ) * k ≤ ((T' \ A_c).card : ℝ) := by
    have hη_le : η ≤ δ / 16 := min_le_left _ _
    have h1 : (5 / 16 * δ) * k ≤ (δ / 2 - 3 * η) * k :=
      mul_le_mul_of_nonneg_right (by linarith only [hη_le]) (le_of_lt hk_pos)
    linarith only [h1, hT'Ac_ge]
  have hS'_sharp : (S'.card : ℝ) ≤ (1 / α + η) * (1 - 5 / 16 * β * δ) * k := by
    have h1 : (S'.card : ℝ) * Real.log ((k : ℝ) ^ α - k) ≤
        (1 - 5 / 16 * β * δ) * ((k : ℝ) * Real.log (k : ℝ)) := by
      have h2 : (5 / 16 * β * δ) * ((k : ℝ) * Real.log (k : ℝ)) ≤
          ((T' \ A_c).card : ℝ) * (β * Real.log (k : ℝ)) := by
        have hβlog : 0 ≤ β * Real.log (k : ℝ) := by positivity
        have hmul := mul_le_mul_of_nonneg_right hT'Ac_ge' hβlog
        linarith only [hmul]
      linarith only [hcomb, h2]
    have h2 : (S'.card : ℝ) ≤
        (1 - 5 / 16 * β * δ) * (k : ℝ) * (Real.log (k : ℝ) / Real.log ((k : ℝ) ^ α - k)) := by
      rw [← mul_div_assoc, le_div_iff₀ hlog_rpow_pos]
      linarith only [h1]
    have hpos_fac : 0 ≤ 1 - 5 / 16 * β * δ := by
      have hβ_le : β ≤ 1 / 3 := by
        have h1 : (1 : ℝ) ≤ (2 : ℝ) ^ R := one_le_pow₀ (by norm_num)
        rw [show β = 1 / (3 * (2 : ℝ) ^ R) from rfl]
        exact div_le_div_of_nonneg_left (by norm_num) (by norm_num) (by linarith only [h1])
      have hδ_le1 : δ ≤ 1 := by
        have h1α : (0 : ℝ) < 1 / α := by positivity
        have hδ_def : δ = 1 - 1 / α := rfl
        linarith only [h1α, hδ_def]
      nlinarith only [hβ_le, hδ_le1, hβ_pos, hδ_pos]
    have h3 : (1 - 5 / 16 * β * δ) * (k : ℝ) * (Real.log (k : ℝ) / Real.log ((k : ℝ) ^ α - k)) ≤
        (1 - 5 / 16 * β * δ) * (k : ℝ) * (1 / α + η) := by
      exact mul_le_mul_of_nonneg_left (le_of_lt hinv_lt) (mul_nonneg hpos_fac (le_of_lt hk_pos))
    linarith only [h2, h3]
  -- Step 4: conclude |S| ≤ |S'| + |B| < (1 / α - ε) * k, hence f(n, k) > k * (1 - 1 / α + ε)
  have hS_le : (S.card : ℝ) ≤ (S'.card : ℝ) + (B.card : ℝ) := by
    have hsub : S ⊆ S' ∪ B := by
      intro x hx
      by_cases h : x ∈ B
      · exact Finset.mem_union_right _ h
      · exact Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨hx, h⟩)
    exact_mod_cast (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
  have hS_lt : (S.card : ℝ) < (1 / α - ε) * k := by
    have hη_le_ε : η ≤ ε / 16 := min_le_right _ _
    have hβδ_nonneg : 0 ≤ β * δ := by positivity
    have h1 : (1 / α + η) * (1 - 5 / 16 * β * δ) + η ≤ 1 / α - 5 / 16 * β * δ / α + 2 * η := by
      have heq : (1 / α + η) * (1 - 5 / 16 * β * δ) + η =
          1 / α - 5 / 16 * β * δ / α + 2 * η - 5 / 16 * β * δ * η := by ring
      have hnn : 0 ≤ 5 / 16 * β * δ * η := by positivity
      linarith only [heq, hnn]
    have h2 : 1 / α - 5 / 16 * β * δ / α + 2 * η < 1 / α - ε := by
      have hε_eq : ε = 4 / 16 * (β * δ / α) := by simp [ε]; ring
      have h5 : 5 / 16 * β * δ / α = 5 / 16 * (β * δ / α) := by ring
      have hpos : 0 < β * δ / α := by positivity
      linarith only [hε_eq, h5, hη_le_ε, hpos]
    have h3 : ((1 / α + η) * (1 - 5 / 16 * β * δ) + η) * k < (1 / α - ε) * k :=
      mul_lt_mul_of_pos_right (lt_of_le_of_lt h1 h2) hk_pos
    linarith only [hS_le, hS'_sharp, hB_lt_ηk, h3]
  have hf_r : (f n k : ℝ) + (S.card : ℝ) = (k : ℝ) := by exact_mod_cast hf_add_S
  linarith only [hf_r, hS_lt]

end Erdos1184
