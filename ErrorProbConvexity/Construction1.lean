/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import ErrorProbConvexity.ProductDecoding
public import ErrorProbConvexity.SphericalCode

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.SplitIfs

/-!
# Construction 1: Refutation of Average SER and BER Convexity

Constructs the `D = m² + 1` dimensional equal-energy auxiliary constellation of
`m² = 2^{2r}` points (Group A of `m` closely spaced points, Group B of `m² - m`
well-separated points), proves the exact Group-A coordinate-comparison reduction,
uniformly bounds cross-group and within-B errors, evaluates `p_m(3) → 1` and
`p_m(5) → 0`, forms the Cartesian product with the capacity-achieving spherical
code in `L = m³` dimensions, and establishes `refutation_avg_ser_and_ber_convexity`
by violating midpoint convexity at `s = 1, 3, 5` for both `avgSER` and `avgBER`.
-/

@[expose] public section

namespace ErrorProbConvexity

open scoped BigOperators ENNReal NNReal
open MeasureTheory ProbabilityTheory Filter Topology

lemma lt_sq_succ_of_lt {m k : ℕ} (hk : k < m) : k < m * m + 1 :=
  Nat.lt_succ_of_lt (lt_of_lt_of_le hk (Nat.le_mul_self m))

private lemma lt_sq_succ_of_lt_sq {m k : ℕ} (hk : k < m * m) : k < m * m + 1 :=
  Nat.lt_succ_of_lt hk

/-! ## Shared Asymptotic Helpers for `u(m) = √(2 log m)` -/

/-- Auxiliary threshold parameter `u(m) = √(2 log m)`. -/
noncomputable def uParam (m : ℕ) : ℝ := Real.sqrt (2 * Real.log (m : ℝ))

lemma uParam_sq {m : ℕ} (hm : 1 ≤ m) : (uParam m) ^ 2 = 2 * Real.log (m : ℝ) := by
  unfold uParam
  have hm1 : (1 : ℝ) ≤ (m : ℝ) := Nat.one_le_cast.mpr hm
  exact Real.sq_sqrt (mul_nonneg (by norm_num) (Real.log_nonneg hm1))

lemma uParam_pos {m : ℕ} (hm : 2 ≤ m) : 0 < uParam m := by
  unfold uParam
  have hm1 : (1 : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : 1 < m)
  exact Real.sqrt_pos.mpr (mul_pos (by norm_num) (Real.log_pos hm1))

lemma exp_neg_sq_uParam_div_two {m : ℕ} (hm : 1 ≤ m) (c : ℝ) :
    Real.exp (-(c * uParam m) ^ 2 / 2) = (m : ℝ) ^ (-c ^ 2) := by
  have hmpos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
  rw [mul_pow, uParam_sq hm]
  have harg : -(c ^ 2 * (2 * Real.log (m : ℝ))) / 2 = Real.log (m : ℝ) * (-c ^ 2) := by ring
  rw [harg, ← Real.rpow_def_of_pos hmpos]

lemma gaussTail_mul_uParam_le {m : ℕ} (hm : 1 ≤ m) {c : ℝ} (hc : 0 ≤ c) :
    gaussTail (c * uParam m) ≤ (m : ℝ) ^ (-c ^ 2) := by
  have hu_nn : 0 ≤ uParam m := Real.sqrt_nonneg _
  calc gaussTail (c * uParam m)
      ≤ Real.exp (-(c * uParam m) ^ 2 / 2) := gaussTail_le_exp (mul_nonneg hc hu_nn)
    _ = (m : ℝ) ^ (-c ^ 2) := exp_neg_sq_uParam_div_two hm c

/-- For any `0 < c < 1` and any sequence of natural numbers `m = m(n)` whose real values
tend to infinity, `(m - 1) * Q(c * √(2 log m)) / log m → ∞` as `n → ∞`. -/
lemma tendsto_sub_one_mul_gaussTail_uParam {c : ℝ} (hc0 : 0 < c) (hc1 : c < 1)
    {seq : ℕ → ℕ} (hseq : Tendsto (fun n => (seq n : ℝ)) atTop atTop) :
    Tendsto (fun n => (((seq n : ℝ) - 1) * gaussTail (c * uParam (seq n))) /
      Real.log (seq n : ℝ)) atTop atTop := by
  have hgap : 0 < 1 - c ^ 2 := by nlinarith
  have hhalf : 0 < (1 - c ^ 2) / 2 := by linarith
  -- Lower bound `gaussTail (c u)` using `gaussTail_ge_interval` with `h = 1 / u`.
  have hdom : ∀ᶠ n in atTop,
      ((1 / (2 * Real.sqrt (2 * Real.pi))) * Real.exp (-c - 1 / 2)) *
        ((seq n : ℝ) ^ (1 - c ^ 2) / ((uParam (seq n)) * Real.log (seq n : ℝ))) ≤
      (((seq n : ℝ) - 1) * gaussTail (c * uParam (seq n))) / Real.log (seq n : ℝ) := by
    have hev : ∀ᶠ n in atTop, (4 : ℝ) ≤ (seq n : ℝ) := hseq.eventually (Filter.eventually_ge_atTop 4)
    filter_upwards [hev] with n hn
    have hm4 : 4 ≤ seq n := by exact_mod_cast hn
    have hm_pos : (0 : ℝ) < (seq n : ℝ) := by linarith
    have hlog_ge1 : (1 : ℝ) ≤ Real.log (seq n : ℝ) := by
      have he : Real.exp 1 ≤ (seq n : ℝ) := le_trans (le_trans (Real.exp_one_lt_d9).le (by norm_num)) hn
      rw [← Real.log_exp 1]
      exact Real.log_le_log (Real.exp_pos 1) he
    have hu_ge1 : (1 : ℝ) ≤ uParam (seq n) := by
      unfold uParam
      have h2 : (1 : ℝ) ≤ 2 * Real.log (seq n : ℝ) := by linarith
      calc (1 : ℝ) = Real.sqrt 1 := Real.sqrt_one.symm
        _ ≤ Real.sqrt (2 * Real.log (seq n : ℝ)) := Real.sqrt_le_sqrt h2
    have hu_pos : 0 < uParam (seq n) := by linarith
    have hsqrt_pos : 0 < Real.sqrt (2 * Real.pi) := Real.sqrt_pos.mpr (by positivity)
    have htail := gaussTail_ge_interval (t := c * uParam (seq n)) (h := 1 / uParam (seq n))
      (mul_nonneg hc0.le hu_pos.le) (one_div_pos.mpr hu_pos)
    have hexp_split : Real.exp (-(c * uParam (seq n) + 1 / uParam (seq n)) ^ 2 / 2) =
        (seq n : ℝ) ^ (-c ^ 2) * Real.exp (-c - 1 / (2 * (uParam (seq n)) ^ 2)) := by
      have hsq : -(c * uParam (seq n) + 1 / uParam (seq n)) ^ 2 / 2 =
          -(c * uParam (seq n)) ^ 2 / 2 + (-c - 1 / (2 * (uParam (seq n)) ^ 2)) := by
        field_simp [hu_pos.ne'] <;> ring
      rw [hsq, Real.exp_add, exp_neg_sq_uParam_div_two (by omega) c]
    have hexp_ge : Real.exp (-c - 1 / 2) ≤ Real.exp (-c - 1 / (2 * (uParam (seq n)) ^ 2)) := by
      refine Real.exp_le_exp.mpr ?_
      have hu2 : (1 : ℝ) ≤ (uParam (seq n)) ^ 2 := by nlinarith
      have hdiv : 1 / (2 * (uParam (seq n)) ^ 2) ≤ 1 / 2 :=
        div_le_div_of_nonneg_left (by norm_num) (by norm_num) (by linarith)
      linarith
    have hm1_ge : (seq n : ℝ) / 2 ≤ (seq n : ℝ) - 1 := by linarith
    have hmul_pow : (seq n : ℝ) * (seq n : ℝ) ^ (-c ^ 2) = (seq n : ℝ) ^ (1 - c ^ 2) := by
      rw [show (seq n : ℝ) * (seq n : ℝ) ^ (-c ^ 2) =
        (seq n : ℝ) ^ (1 : ℝ) * (seq n : ℝ) ^ (-c ^ 2) by rw [Real.rpow_one],
        ← Real.rpow_add hm_pos, sub_eq_add_neg]
    have hgt : ((1 / (uParam (seq n) * Real.sqrt (2 * Real.pi))) *
        ((seq n : ℝ) ^ (-c ^ 2) * Real.exp (-c - 1 / 2))) ≤ gaussTail (c * uParam (seq n)) := by
      rw [hexp_split] at htail
      have h1 : (1 / uParam (seq n)) / Real.sqrt (2 * Real.pi) =
          1 / (uParam (seq n) * Real.sqrt (2 * Real.pi)) := by
        field_simp [hu_pos.ne', hsqrt_pos.ne']
      rw [h1] at htail
      refine le_trans ?_ htail
      exact mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left hexp_ge (Real.rpow_nonneg hm_pos.le _)) (by positivity)
    have hstep := mul_le_mul hm1_ge hgt (by positivity) (by linarith)
    have hdiv := div_le_div_of_nonneg_right hstep (by linarith : (0 : ℝ) ≤ Real.log (seq n : ℝ))
    refine le_trans ?_ hdiv
    have hrearr :
        ((seq n : ℝ) / 2) * ((1 / (uParam (seq n) * Real.sqrt (2 * Real.pi))) *
          ((seq n : ℝ) ^ (-c ^ 2) * Real.exp (-c - 1 / 2))) / Real.log (seq n : ℝ) =
        ((1 / (2 * Real.sqrt (2 * Real.pi))) * Real.exp (-c - 1 / 2)) *
          ((seq n : ℝ) ^ (1 - c ^ 2) / (uParam (seq n) * Real.log (seq n : ℝ))) := by
      rw [← hmul_pow]
      field_simp [hu_pos.ne', hsqrt_pos.ne', (by linarith : Real.log (seq n : ℝ) ≠ 0)]
    linarith
  -- Show `(seq n)^(1 - c^2) / (uParam (seq n) * log (seq n)) → ∞`.
  have hmain : Tendsto (fun n => (seq n : ℝ) ^ (1 - c ^ 2) /
      (uParam (seq n) * Real.log (seq n : ℝ))) atTop atTop := by
    have hlog_littleO := isLittleO_log_rpow_atTop (r := (1 - c ^ 2) / 4) (by linarith)
    have hlog_tend : Tendsto (fun x : ℝ => Real.log x / x ^ ((1 - c ^ 2) / 4)) atTop (𝓝 0) :=
      hlog_littleO.tendsto_div_nhds_zero
    have hlog_ev : ∀ᶠ x : ℝ in atTop, Real.log x ≤ x ^ ((1 - c ^ 2) / 4) := by
      have h1 := hlog_tend.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1))
      filter_upwards [h1, Filter.eventually_ge_atTop (2 : ℝ)] with x hx hx2
      have hxpos : 0 < x ^ ((1 - c ^ 2) / 4) := Real.rpow_pos_of_pos (by linarith) _
      exact le_of_lt ((div_lt_one hxpos).mp hx)
    have hcomp_ev : ∀ᶠ n in atTop,
        (seq n : ℝ) ^ ((1 - c ^ 2) / 2) / 2 ≤
          (seq n : ℝ) ^ (1 - c ^ 2) / (uParam (seq n) * Real.log (seq n : ℝ)) := by
      filter_upwards [hseq.eventually hlog_ev, hseq.eventually (Filter.eventually_ge_atTop (4 : ℝ))] with n hlog hn4
      have hmpos : (0 : ℝ) < (seq n : ℝ) := by linarith
      have hlog_pos : 0 < Real.log (seq n : ℝ) := Real.log_pos (by linarith)
      have hu_le : uParam (seq n) ≤ 2 * Real.log (seq n : ℝ) := by
        unfold uParam
        have h1 : (1 : ℝ) ≤ Real.log (seq n : ℝ) := by
          have he : Real.exp 1 ≤ (seq n : ℝ) := le_trans (le_trans (Real.exp_one_lt_d9).le (by norm_num)) hn4
          rw [← Real.log_exp 1]
          exact Real.log_le_log (Real.exp_pos 1) he
        have h2 : 2 * Real.log (seq n : ℝ) ≤ (2 * Real.log (seq n : ℝ)) ^ 2 := by nlinarith
        exact (Real.sqrt_le_left (by linarith)).mpr h2
      have hden_le : uParam (seq n) * Real.log (seq n : ℝ) ≤ 2 * (seq n : ℝ) ^ ((1 - c ^ 2) / 2) := by
        have hsq_log : (Real.log (seq n : ℝ)) ^ 2 ≤ ((seq n : ℝ) ^ ((1 - c ^ 2) / 4)) ^ 2 :=
          pow_le_pow_left₀ hlog_pos.le hlog 2
        have hrpow_sq : ((seq n : ℝ) ^ ((1 - c ^ 2) / 4)) ^ 2 = (seq n : ℝ) ^ ((1 - c ^ 2) / 2) := by
          rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul hmpos.le]
          congr 1; ring
        rw [hrpow_sq] at hsq_log
        have h1 : uParam (seq n) * Real.log (seq n : ℝ) ≤ 2 * (Real.log (seq n : ℝ)) ^ 2 := by
          nlinarith
        linarith
      have hden_pos : 0 < uParam (seq n) * Real.log (seq n : ℝ) :=
        mul_pos (uParam_pos (by exact_mod_cast (by linarith : (2 : ℝ) ≤ (seq n : ℝ)))) hlog_pos
      have hsplit : (seq n : ℝ) ^ (1 - c ^ 2) =
          (seq n : ℝ) ^ ((1 - c ^ 2) / 2) * (seq n : ℝ) ^ ((1 - c ^ 2) / 2) := by
        rw [← Real.rpow_add hmpos]
        congr 1; ring
      calc (seq n : ℝ) ^ ((1 - c ^ 2) / 2) / 2
          = (seq n : ℝ) ^ (1 - c ^ 2) / (2 * (seq n : ℝ) ^ ((1 - c ^ 2) / 2)) := by
            rw [hsplit]
            have hp : (seq n : ℝ) ^ ((1 - c ^ 2) / 2) ≠ 0 := (Real.rpow_pos_of_pos hmpos _).ne'
            field_simp [hp]
        _ ≤ (seq n : ℝ) ^ (1 - c ^ 2) / (uParam (seq n) * Real.log (seq n : ℝ)) :=
            div_le_div_of_nonneg_left (Real.rpow_nonneg hmpos.le _) hden_pos hden_le
    have hrpow_top : Tendsto (fun n => (seq n : ℝ) ^ ((1 - c ^ 2) / 2) / 2) atTop atTop :=
      ((tendsto_rpow_atTop hhalf).comp hseq).atTop_div_const (by norm_num : (0 : ℝ) < 2)
    exact Filter.tendsto_atTop_mono' atTop hcomp_ev hrpow_top
  have hconst_pos : 0 < (1 / (2 * Real.sqrt (2 * Real.pi))) * Real.exp (-c - 1 / 2) := by
    positivity
  exact Filter.tendsto_atTop_mono' atTop hdom (hmain.const_mul_atTop hconst_pos)

/-! ## Construction 1 Auxiliary Constellation (`D = m² + 1`, `m = 2^r`) -/

lemma aux1_energy_ok {r : ℕ} (hr : 6 ≤ r) :
    let m := 2 ^ r
    let D : ℝ := ((m * m + 1 : ℕ) : ℝ)
    16 * (uParam m) ^ 2 ≤ D / 2 := by
  intro m D
  have hm64 : 64 ≤ m := by
    have h1 : 2 ^ 6 ≤ 2 ^ r := Nat.pow_le_pow_right (by norm_num) hr
    simpa [m] using h1
  have hm_r : (64 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm64
  have hlog : Real.log (m : ℝ) ≤ (m : ℝ) := by
    have h1 := Real.log_le_sub_one_of_pos (by linarith : (0 : ℝ) < (m : ℝ))
    linarith
  rw [uParam_sq (by omega)]
  have hD : D = (m : ℝ) * (m : ℝ) + 1 := by
    dsimp only [D]
    push_cast
    ring
  nlinarith

/-- Codeword map for Construction 1's `D = m² + 1` auxiliary constellation (`m = 2^r`). -/
noncomputable def auxWord1 (r : ℕ) (idx : Fin (2 ^ r * 2 ^ r)) :
    Fin (2 ^ r * 2 ^ r + 1) → ℝ :=
  let m : ℕ := 2 ^ r
  let D : ℝ := ((m * m + 1 : ℕ) : ℝ)
  let u := uParam m
  fun t =>
    if idx.1 < m then
      if t.1 = idx.1 then u / 2
      else if t.1 = m * m then Real.sqrt (D - u ^ 2 / 4)
      else 0
    else
      if t.1 = idx.1 then 4 * u
      else if t.1 = m * m then -Real.sqrt (D - 16 * u ^ 2)
      else 0

lemma normSq_auxWord1 {r : ℕ} (hr : 6 ≤ r) (idx : Fin (2 ^ r * 2 ^ r)) :
    normSq (auxWord1 r idx) = ((2 ^ r * 2 ^ r + 1 : ℕ) : ℝ) := by
  let m := 2 ^ r
  have hm_cast : (m : ℝ) = (2 : ℝ) ^ r := by simp [m]
  let D : ℝ := ((m * m + 1 : ℕ) : ℝ)
  let u := uParam m
  have hok := aux1_energy_ok hr
  have h16 : 0 ≤ D - 16 * u ^ 2 := by
    have hD_nn : 0 ≤ D := by positivity
    linarith
  have h4 : 0 ≤ D - u ^ 2 / 4 := by
    have hu2 : 0 ≤ u ^ 2 := sq_nonneg u
    linarith
  let i0 : Fin (m * m + 1) := ⟨idx.1, lt_sq_succ_of_lt_sq idx.2⟩
  let last : Fin (m * m + 1) := ⟨m * m, Nat.lt_succ_self (m * m)⟩
  have hne : i0 ≠ last := by
    intro h
    have hval : idx.1 = m * m := congrArg Fin.val h
    exact ne_of_lt idx.2 hval
  unfold normSq
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i0),
    ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨hne.symm, Finset.mem_univ last⟩)]
  have hrest : ∑ t ∈ (Finset.univ.erase i0).erase last, (auxWord1 r idx t) ^ 2 = 0 := by
    refine Finset.sum_eq_zero fun t ht => ?_
    have ht_last : t ≠ last := (Finset.mem_erase.mp ht).1
    have ht_i0 : t ≠ i0 := (Finset.mem_erase.mp (Finset.mem_erase.mp ht).2).1
    have h1 : t.1 ≠ idx.1 := fun heq => ht_i0 (Fin.ext heq)
    have h2 : t.1 ≠ m * m := fun heq => ht_last (Fin.ext heq)
    simp [auxWord1, m, h1, h2]
  rw [hrest, add_zero]
  by_cases hA : idx.1 < m
  · have hi0 : auxWord1 r idx i0 = u / 2 := by simp [auxWord1, m, i0, hA, u]
    have hlast : auxWord1 r idx last = Real.sqrt (D - u ^ 2 / 4) := by
      have hidx_ne : m * m ≠ idx.1 := ne_of_gt idx.2
      simp [auxWord1, m, last, hA, hidx_ne, D, u]
    rw [hi0, hlast, Real.sq_sqrt h4]
    ring
  · have hi0 : auxWord1 r idx i0 = 4 * u := by simp [auxWord1, m, i0, hA, u]
    have hlast : auxWord1 r idx last = -Real.sqrt (D - 16 * u ^ 2) := by
      have hidx_ne : m * m ≠ idx.1 := ne_of_gt idx.2
      simp [auxWord1, m, last, hA, hidx_ne, D, u]
    rw [hi0, hlast, neg_sq, Real.sq_sqrt h16]
    ring

lemma auxWord1_injective {r : ℕ} (hr : 6 ≤ r) : Function.Injective (auxWord1 r) := by
  intro i j hij
  by_contra hne
  have hm2 : 2 ≤ 2 ^ r := le_trans (by norm_num) (Nat.pow_le_pow_right (by norm_num) hr)
  have hu_pos : 0 < uParam (2 ^ r) := uParam_pos hm2
  let ti : Fin (2 ^ r * 2 ^ r + 1) := ⟨i.1, by omega⟩
  have hval := congrFun hij ti
  have hji : i.1 ≠ j.1 := fun h => hne (Fin.ext h)
  have him : i.1 ≠ 2 ^ r * 2 ^ r := by omega
  have hj_zero : auxWord1 r j ti = 0 := by
    simp [auxWord1, ti, hji, him]
  rw [hj_zero] at hval
  by_cases hA : i.1 < 2 ^ r
  · have hi_val : auxWord1 r i ti = uParam (2 ^ r) / 2 := by simp [auxWord1, ti, hA]
    linarith
  · have hi_val : auxWord1 r i ti = 4 * uParam (2 ^ r) := by simp [auxWord1, ti, hA]
    linarith

/-- Construction 1's `D = m² + 1` auxiliary equal-energy code (`m = 2^r`, `r ≥ 6`). -/
noncomputable def auxCode1 (r : ℕ) (hr : 6 ≤ r) :
    EqualEnergyCode (2 ^ r * 2 ^ r + 1) (2 ^ r * 2 ^ r) where
  codeword := auxWord1 r
  injective := auxWord1_injective hr
  energy := normSq_auxWord1 hr

lemma distSq_auxWord1_AA {r : ℕ} {i j : Fin (2 ^ r * 2 ^ r)}
    (hi : i.1 < 2 ^ r) (hj : j.1 < 2 ^ r) (hne : i ≠ j) :
    distSq (auxWord1 r i) (auxWord1 r j) = (uParam (2 ^ r)) ^ 2 / 2 := by
  let m := 2 ^ r
  let ti : Fin (m * m + 1) := ⟨i.1, lt_sq_succ_of_lt_sq i.2⟩
  let tj : Fin (m * m + 1) := ⟨j.1, lt_sq_succ_of_lt_sq j.2⟩
  have htne : ti ≠ tj := fun h => hne (Fin.ext (by simpa using congrArg Fin.val h))
  unfold distSq
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ ti),
    ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨htne.symm, Finset.mem_univ tj⟩)]
  have hrest : ∑ t ∈ (Finset.univ.erase ti).erase tj, (auxWord1 r i t - auxWord1 r j t) ^ 2 = 0 := by
    refine Finset.sum_eq_zero fun t ht => ?_
    have h1 : t.1 ≠ j.1 := fun heq => (Finset.mem_erase.mp ht).1 (Fin.ext heq)
    have h2 : t.1 ≠ i.1 := fun heq => (Finset.mem_erase.mp (Finset.mem_erase.mp ht).2).1 (Fin.ext heq)
    by_cases hlast : t.1 = m * m
    · have hi_ne : 2 ^ r * 2 ^ r ≠ i.1 := ne_of_gt i.2
      have hj_ne : 2 ^ r * 2 ^ r ≠ j.1 := ne_of_gt j.2
      simp [auxWord1, m, hi, hj, hlast, hi_ne, hj_ne]
    · simp [auxWord1, m, hi, hj, h1, h2, hlast]
  rw [hrest, add_zero]
  have hij_ne : i.1 ≠ j.1 := fun h => hne (Fin.ext h)
  have him : i.1 ≠ m * m := ne_of_lt i.2
  have hjm : j.1 ≠ m * m := ne_of_lt j.2
  have hti : auxWord1 r i ti - auxWord1 r j ti = uParam m / 2 := by
    simp [auxWord1, m, ti, hi, hj, hij_ne, him]
  have htj : auxWord1 r i tj - auxWord1 r j tj = -(uParam m / 2) := by
    simp [auxWord1, m, tj, hi, hj, hij_ne.symm, hjm]
  rw [hti, htj]
  ring

lemma distSq_auxWord1_BB {r : ℕ} {i j : Fin (2 ^ r * 2 ^ r)}
    (hi : ¬ i.1 < 2 ^ r) (hj : ¬ j.1 < 2 ^ r) (hne : i ≠ j) :
    distSq (auxWord1 r i) (auxWord1 r j) = 32 * (uParam (2 ^ r)) ^ 2 := by
  let m := 2 ^ r
  let ti : Fin (m * m + 1) := ⟨i.1, lt_sq_succ_of_lt_sq i.2⟩
  let tj : Fin (m * m + 1) := ⟨j.1, lt_sq_succ_of_lt_sq j.2⟩
  have htne : ti ≠ tj := fun h => hne (Fin.ext (by simpa using congrArg Fin.val h))
  unfold distSq
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ ti),
    ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨htne.symm, Finset.mem_univ tj⟩)]
  have hrest : ∑ t ∈ (Finset.univ.erase ti).erase tj, (auxWord1 r i t - auxWord1 r j t) ^ 2 = 0 := by
    refine Finset.sum_eq_zero fun t ht => ?_
    have h1 : t.1 ≠ j.1 := fun heq => (Finset.mem_erase.mp ht).1 (Fin.ext heq)
    have h2 : t.1 ≠ i.1 := fun heq => (Finset.mem_erase.mp (Finset.mem_erase.mp ht).2).1 (Fin.ext heq)
    by_cases hlast : t.1 = m * m
    · have hi_ne : 2 ^ r * 2 ^ r ≠ i.1 := ne_of_gt i.2
      have hj_ne : 2 ^ r * 2 ^ r ≠ j.1 := ne_of_gt j.2
      simp [auxWord1, m, hi, hj, hlast, hi_ne, hj_ne]
    · simp [auxWord1, m, hi, hj, h1, h2, hlast]
  rw [hrest, add_zero]
  have hij_ne : i.1 ≠ j.1 := fun h => hne (Fin.ext h)
  have him : i.1 ≠ m * m := ne_of_lt i.2
  have hjm : j.1 ≠ m * m := ne_of_lt j.2
  have hti : auxWord1 r i ti - auxWord1 r j ti = 4 * uParam m := by
    simp [auxWord1, m, ti, hi, hj, hij_ne, him]
  have htj : auxWord1 r i tj - auxWord1 r j tj = -(4 * uParam m) := by
    simp [auxWord1, m, tj, hi, hj, hij_ne.symm, hjm]
  rw [hti, htj]
  ring

lemma distSq_auxWord1_AB {r : ℕ} (hr : 6 ≤ r) {i j : Fin (2 ^ r * 2 ^ r)}
    (hi : i.1 < 2 ^ r) (hj : ¬ j.1 < 2 ^ r) :
    ((2 ^ r * 2 ^ r + 1 : ℕ) : ℝ) ≤ distSq (auxWord1 r i) (auxWord1 r j) := by
  let m := 2 ^ r
  have hm_cast : (m : ℝ) = (2 : ℝ) ^ r := by simp [m]
  let D : ℝ := ((m * m + 1 : ℕ) : ℝ)
  let u := uParam m
  let last : Fin (m * m + 1) := ⟨m * m, Nat.lt_succ_self (m * m)⟩
  have hsingle : (auxWord1 r i last - auxWord1 r j last) ^ 2 ≤
      distSq (auxWord1 r i) (auxWord1 r j) := by
    unfold distSq
    exact Finset.single_le_sum (f := fun t => (auxWord1 r i t - auxWord1 r j t) ^ 2)
      (fun _ _ => sq_nonneg _) (Finset.mem_univ last)
  have him : m * m ≠ i.1 := ne_of_gt i.2
  have hjm : m * m ≠ j.1 := ne_of_gt j.2
  have hval : auxWord1 r i last - auxWord1 r j last =
      Real.sqrt (D - u ^ 2 / 4) + Real.sqrt (D - 16 * u ^ 2) := by
    simp [auxWord1, m, last, hi, hj, him, hjm, D, u]
  rw [hval] at hsingle
  have hok := aux1_energy_ok hr
  have h1 : Real.sqrt (D / 2) ≤ Real.sqrt (D - u ^ 2 / 4) := by
    refine Real.sqrt_le_sqrt ?_
    have hu2 : 0 ≤ u ^ 2 := sq_nonneg u
    linarith
  have h2 : Real.sqrt (D / 2) ≤ Real.sqrt (D - 16 * u ^ 2) :=
    Real.sqrt_le_sqrt (by linarith)
  have hD_nn : 0 ≤ D / 2 := by positivity
  have hsum_ge : 2 * Real.sqrt (D / 2) ≤ Real.sqrt (D - u ^ 2 / 4) + Real.sqrt (D - 16 * u ^ 2) := by
    linarith
  have hsq : 2 * D ≤ (Real.sqrt (D - u ^ 2 / 4) + Real.sqrt (D - 16 * u ^ 2)) ^ 2 := by
    have h1' : (2 * Real.sqrt (D / 2)) ^ 2 = 2 * D := by
      rw [mul_pow, Real.sq_sqrt hD_nn]
      ring
    nlinarith [Real.sqrt_nonneg (D / 2)]
  have hD_ge0 : 0 ≤ D := by positivity
  linarith

/-! ## Group-A Comparison Event, Symmetry, and Bounds on `auxCode1` -/

/-- `A`-only Voronoi winning region for Group-A index `b : Fin (2^r)`. -/
def aOnlyWin (r : ℕ) (b : Fin (2 ^ r)) : Set (Fin (2 ^ r * 2 ^ r + 1) → ℝ) :=
  {y | ∀ c : Fin (2 ^ r), c ≠ b →
    distSq y (auxWord1 r (finProdFinEquiv (0, b))) <
      distSq y (auxWord1 r (finProdFinEquiv (0, c)))}

lemma finProdFinEquiv_zero_val {m : ℕ} (hm : 0 < m) (b : Fin m) :
    (finProdFinEquiv (⟨0, hm⟩, b)).1 = b.1 := by
  simp [finProdFinEquiv]

/-- Exact coordinate characterization of Group-A pairwise comparison, for `r ≥ 6`, `s > 0`
and `c ≠ b₂`: when `(0, b₁)` is transmitted, put `S(t) = z_t + (√s / 2) u` if `t = b₁` and
`S(t) = z_t` otherwise, with `u = √(2 log 2^r)`. The received point is strictly closer to
`(0, b₂)` than to `(0, c)` iff `S(b₂) > S(c)`. -/
lemma distSq_auxWord1_AA_lt_iff {r : ℕ} (hr : 6 ≤ r) (b₁ b₂ c : Fin (2 ^ r))
    (hc : c ≠ b₂) (z : Fin (2 ^ r * 2 ^ r + 1) → ℝ) {s : ℝ} (hs : 0 < s) :
    distSq (scaleAdd (auxWord1 r (finProdFinEquiv (⟨0, pow_pos (by norm_num) r⟩, b₁))) z s)
        (auxWord1 r (finProdFinEquiv (⟨0, pow_pos (by norm_num) r⟩, b₂))) <
      distSq (scaleAdd (auxWord1 r (finProdFinEquiv (⟨0, pow_pos (by norm_num) r⟩, b₁))) z s)
        (auxWord1 r (finProdFinEquiv (⟨0, pow_pos (by norm_num) r⟩, c))) ↔
      (if c = b₁ then z ⟨c.1, lt_sq_succ_of_lt c.2⟩ + (Real.sqrt s / 2) * uParam (2 ^ r)
       else if b₂ = b₁ then z ⟨c.1, lt_sq_succ_of_lt c.2⟩ - (Real.sqrt s / 2) * uParam (2 ^ r)
       else z ⟨c.1, lt_sq_succ_of_lt c.2⟩) < z ⟨b₂.1, lt_sq_succ_of_lt b₂.2⟩ := by
  let m := 2 ^ r
  have hm0 : 0 < m := pow_pos (by norm_num) r
  have hm2 : 2 ≤ m := le_trans (by norm_num) (Nat.pow_le_pow_right (by norm_num) hr)
  have hu_pos : 0 < uParam m := uParam_pos hm2
  have hsqrt_pos : 0 < Real.sqrt s := Real.sqrt_pos.mpr hs
  let i₁ : Fin (m * m) := finProdFinEquiv (⟨0, hm0⟩, b₁)
  let i₂ : Fin (m * m) := finProdFinEquiv (⟨0, hm0⟩, b₂)
  let ic : Fin (m * m) := finProdFinEquiv (⟨0, hm0⟩, c)
  have hi₁ : i₁.1 < m := by rw [finProdFinEquiv_zero_val]; exact b₁.2
  have hi₂ : i₂.1 < m := by rw [finProdFinEquiv_zero_val]; exact b₂.2
  have hic : ic.1 < m := by rw [finProdFinEquiv_zero_val]; exact c.2
  have hpair := distSq_scaleAdd_pair_diff (auxWord1 r i₁) (auxWord1 r i₂) (auxWord1 r ic) z hs
  have hdot : dot (auxWord1 r ic - auxWord1 r i₂) z =
      (uParam m / 2) * (z ⟨c.1, lt_sq_succ_of_lt c.2⟩ - z ⟨b₂.1, lt_sq_succ_of_lt b₂.2⟩) := by
    let tc : Fin (m * m + 1) := ⟨c.1, lt_sq_succ_of_lt c.2⟩
    let tb₂ : Fin (m * m + 1) := ⟨b₂.1, lt_sq_succ_of_lt b₂.2⟩
    have htne : tc ≠ tb₂ := fun h => hc (Fin.ext (by simpa using congrArg Fin.val h))
    unfold dot
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ tc),
      ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨htne.symm, Finset.mem_univ tb₂⟩)]
    have hrest : ∑ t ∈ (Finset.univ.erase tc).erase tb₂,
        (auxWord1 r ic - auxWord1 r i₂) t * z t = 0 := by
      refine Finset.sum_eq_zero fun t ht => ?_
      have h1 : t.1 ≠ b₂.1 := fun heq => (Finset.mem_erase.mp ht).1 (Fin.ext heq)
      have h2 : t.1 ≠ c.1 := fun heq => (Finset.mem_erase.mp (Finset.mem_erase.mp ht).2).1 (Fin.ext heq)
      have hic_val : ic.1 = c.1 := finProdFinEquiv_zero_val hm0 c
      have hi₂_val : i₂.1 = b₂.1 := finProdFinEquiv_zero_val hm0 b₂
      by_cases hlast : t.1 = m * m
      · have hcm_ne : 2 ^ r * 2 ^ r ≠ c.1 := ne_of_gt (lt_of_lt_of_le c.2 (Nat.le_mul_self m))
        have hb₂m_ne : 2 ^ r * 2 ^ r ≠ b₂.1 := ne_of_gt (lt_of_lt_of_le b₂.2 (Nat.le_mul_self m))
        simp [auxWord1, m, hic, hi₂, hic_val, hi₂_val, hlast, hcm_ne, hb₂m_ne]
      · simp [auxWord1, m, hic, hi₂, hic_val, hi₂_val, h1, h2, hlast]
    rw [hrest, add_zero]
    have hic_val : ic.1 = c.1 := finProdFinEquiv_zero_val hm0 c
    have hi₂_val : i₂.1 = b₂.1 := finProdFinEquiv_zero_val hm0 b₂
    have hcb₂ : c.1 ≠ b₂.1 := fun h => hc (Fin.ext h)
    have hcm : c.1 ≠ m * m := by
      have : c.1 < m := c.2
      have : m ≤ m * m := Nat.le_mul_self m
      omega
    have hb₂m : b₂.1 ≠ m * m := by
      have : b₂.1 < m := b₂.2
      have : m ≤ m * m := Nat.le_mul_self m
      omega
    have htc : (auxWord1 r ic - auxWord1 r i₂) tc = uParam m / 2 := by
      simp [auxWord1, m, tc, hic, hi₂, hic_val, hi₂_val, hcb₂, hcm]
    have htb₂ : (auxWord1 r ic - auxWord1 r i₂) tb₂ = -(uParam m / 2) := by
      simp [auxWord1, m, tb₂, hic, hi₂, hic_val, hi₂_val, hcb₂.symm, hb₂m]
    rw [htc, htb₂]
    ring
  have hmul_pos : 0 < uParam m / Real.sqrt s := div_pos hu_pos hsqrt_pos
  by_cases hcb₁ : c = b₁
  · subst hcb₁
    have hne₂ : i₁ ≠ i₂ := fun h => hc (by
      have hp := finProdFinEquiv.injective h
      exact congrArg Prod.snd hp)
    have hd1 : distSq (auxWord1 r i₁) (auxWord1 r i₁) = 0 := by
      rw [distSq_eq_zero_iff]
    have hd2 : distSq (auxWord1 r i₁) (auxWord1 r i₂) = (uParam m) ^ 2 / 2 :=
      distSq_auxWord1_AA hi₁ hi₂ hne₂
    have hdiff_eq :
        distSq (scaleAdd (auxWord1 r i₁) z s) (auxWord1 r i₁) -
          distSq (scaleAdd (auxWord1 r i₁) z s) (auxWord1 r i₂) =
        (uParam m / Real.sqrt s) *
          (z ⟨b₂.1, lt_sq_succ_of_lt b₂.2⟩ - (z ⟨c.1, lt_sq_succ_of_lt c.2⟩ + (Real.sqrt s / 2) * uParam m)) := by
      change distSq (scaleAdd (auxWord1 r i₁) z s) (auxWord1 r ic) -
          distSq (scaleAdd (auxWord1 r i₁) z s) (auxWord1 r i₂) = _
      rw [hpair, show ic = i₁ from rfl, hd1, hd2, hdot]
      field_simp [hsqrt_pos.ne'] <;> ring
    simp only [↓reduceIte]
    constructor
    · intro h
      have hpos : 0 < (uParam m / Real.sqrt s) *
          (z ⟨b₂.1, lt_sq_succ_of_lt b₂.2⟩ - (z ⟨c.1, lt_sq_succ_of_lt c.2⟩ + (Real.sqrt s / 2) * uParam m)) := by
        linarith
      have hsub := pos_of_mul_pos_right hpos hmul_pos.le
      dsimp only [m] at hsub
      linarith
    · intro h
      have hpos : 0 < (uParam m / Real.sqrt s) *
          (z ⟨b₂.1, lt_sq_succ_of_lt b₂.2⟩ - (z ⟨c.1, lt_sq_succ_of_lt c.2⟩ + (Real.sqrt s / 2) * uParam m)) :=
        mul_pos hmul_pos (by dsimp only [m]; linarith)
      linarith
  · by_cases hb₂b₁ : b₂ = b₁
    · subst hb₂b₁
      have hne_c : i₁ ≠ ic := fun h => hcb₁ (by
        have hp := finProdFinEquiv.injective h
        exact (congrArg Prod.snd hp).symm)
      have hd1 : distSq (auxWord1 r i₁) (auxWord1 r ic) = (uParam m) ^ 2 / 2 :=
        distSq_auxWord1_AA hi₁ hic hne_c
      have hd2 : distSq (auxWord1 r i₁) (auxWord1 r i₁) = 0 := by rw [distSq_eq_zero_iff]
      have hdiff_eq :
          distSq (scaleAdd (auxWord1 r i₁) z s) (auxWord1 r ic) -
            distSq (scaleAdd (auxWord1 r i₁) z s) (auxWord1 r i₁) =
          (uParam m / Real.sqrt s) *
            (z ⟨b₂.1, lt_sq_succ_of_lt b₂.2⟩ - (z ⟨c.1, lt_sq_succ_of_lt c.2⟩ - (Real.sqrt s / 2) * uParam m)) := by
        rw [hpair, show i₂ = i₁ from rfl, hd1, hd2, hdot]
        field_simp [hsqrt_pos.ne'] <;> ring
      simp only [hcb₁, ↓reduceIte]
      constructor
      · intro h
        have hpos : 0 < (uParam m / Real.sqrt s) *
            (z ⟨b₂.1, lt_sq_succ_of_lt b₂.2⟩ - (z ⟨c.1, lt_sq_succ_of_lt c.2⟩ - (Real.sqrt s / 2) * uParam m)) := by
          linarith
        have hsub := pos_of_mul_pos_right hpos hmul_pos.le
        dsimp only [m] at hsub
        linarith
      · intro h
        have hpos : 0 < (uParam m / Real.sqrt s) *
            (z ⟨b₂.1, lt_sq_succ_of_lt b₂.2⟩ - (z ⟨c.1, lt_sq_succ_of_lt c.2⟩ - (Real.sqrt s / 2) * uParam m)) :=
          mul_pos hmul_pos (by dsimp only [m]; linarith)
        linarith
    · have hne_c : i₁ ≠ ic := fun h => hcb₁ (by
        have hp := finProdFinEquiv.injective h
        exact (congrArg Prod.snd hp).symm)
      have hne₂ : i₁ ≠ i₂ := fun h => hb₂b₁ (by
        have hp := finProdFinEquiv.injective h
        exact (congrArg Prod.snd hp).symm)
      have hd1 : distSq (auxWord1 r i₁) (auxWord1 r ic) = (uParam m) ^ 2 / 2 :=
        distSq_auxWord1_AA hi₁ hic hne_c
      have hd2 : distSq (auxWord1 r i₁) (auxWord1 r i₂) = (uParam m) ^ 2 / 2 :=
        distSq_auxWord1_AA hi₁ hi₂ hne₂
      have hdiff_eq :
          distSq (scaleAdd (auxWord1 r i₁) z s) (auxWord1 r ic) -
            distSq (scaleAdd (auxWord1 r i₁) z s) (auxWord1 r i₂) =
          (uParam m / Real.sqrt s) * (z ⟨b₂.1, lt_sq_succ_of_lt b₂.2⟩ - z ⟨c.1, lt_sq_succ_of_lt c.2⟩) := by
        rw [hpair, hd1, hd2, hdot]
        field_simp [hsqrt_pos.ne'] <;> ring
      simp only [hcb₁, hb₂b₁, ↓reduceIte]
      constructor
      · intro h
        have hpos : 0 < (uParam m / Real.sqrt s) * (z ⟨b₂.1, lt_sq_succ_of_lt b₂.2⟩ - z ⟨c.1, lt_sq_succ_of_lt c.2⟩) := by
          linarith
        have hsub := pos_of_mul_pos_right hpos hmul_pos.le
        linarith
      · intro h
        have hpos : 0 < (uParam m / Real.sqrt s) * (z ⟨b₂.1, lt_sq_succ_of_lt b₂.2⟩ - z ⟨c.1, lt_sq_succ_of_lt c.2⟩) :=
          mul_pos hmul_pos (by linarith)
        linarith

/-- Conditional A-only error probability `p_m(s)` for Group-A codeword `0`. -/
noncomputable def pGroupA (r : ℕ) (s : ℝ) : ℝ :=
  ((stdGauss (2 ^ r * 2 ^ r + 1))
    {z | scaleAdd (auxWord1 r (finProdFinEquiv (⟨0, pow_pos (by norm_num) r⟩,
      ⟨0, pow_pos (by norm_num) r⟩))) z s ∉ aOnlyWin r ⟨0, pow_pos (by norm_num) r⟩}).toReal

lemma pGroupA_nonneg (r : ℕ) (s : ℝ) : 0 ≤ pGroupA r s := ENNReal.toReal_nonneg

lemma pGroupA_le_one (r : ℕ) (s : ℝ) : pGroupA r s ≤ 1 := by
  unfold pGroupA
  exact ENNReal.toReal_le_of_le_ofReal zero_le_one (by simpa using prob_le_one)

/-- Permutation invariance of `stdGauss N` under coordinate swaps. -/
lemma stdGauss_swap_measure {N : ℕ} (a b : Fin N) (S : Set (Fin N → ℝ)) (hS : MeasurableSet S) :
    (stdGauss N) ((fun z : Fin N → ℝ => z ∘ Equiv.swap a b) ⁻¹' S) = (stdGauss N) S := by
  have hmp := measurePreserving_piCongrLeft (fun _ : Fin N => gaussianReal 0 1) (Equiv.swap a b)
  have hfn : (MeasurableEquiv.piCongrLeft (fun _ : Fin N => ℝ) (Equiv.swap a b) :
      (Fin N → ℝ) → (Fin N → ℝ)) = fun z => z ∘ Equiv.swap a b := by
    funext z i
    simpa [MeasurableEquiv.coe_piCongrLeft, Function.comp_apply, Equiv.swap_apply_self] using
      Equiv.piCongrLeft_apply_apply (fun _ : Fin N => ℝ) (Equiv.swap a b) z (Equiv.swap a b i)
  unfold stdGauss
  calc (Measure.pi fun _ : Fin N => gaussianReal 0 1) ((fun z : Fin N → ℝ => z ∘ Equiv.swap a b) ⁻¹' S)
      = (Measure.pi fun _ : Fin N => gaussianReal 0 1)
          (MeasurableEquiv.piCongrLeft (fun _ : Fin N => ℝ) (Equiv.swap a b) ⁻¹' S) := by rw [hfn]
    _ = (Measure.map (MeasurableEquiv.piCongrLeft (fun _ : Fin N => ℝ) (Equiv.swap a b))
          (Measure.pi fun _ : Fin N => gaussianReal 0 1)) S :=
        (Measure.map_apply hmp.measurable hS).symm
    _ = (Measure.pi fun _ : Fin N => gaussianReal 0 1) S := congrArg (· S) hmp.map_eq

/-- Every Group-A codeword `b₁` has the exact same A-only error probability `pGroupA r s`. -/
lemma aOnly_err_eq_pGroupA {r : ℕ} (hr : 6 ≤ r) (b₁ : Fin (2 ^ r)) {s : ℝ} (hs : 0 < s) :
    ((stdGauss (2 ^ r * 2 ^ r + 1))
      {z | scaleAdd (auxWord1 r (finProdFinEquiv (⟨0, pow_pos (by norm_num) r⟩, b₁))) z s ∉
        aOnlyWin r b₁}).toReal = pGroupA r s := by
  let m := 2 ^ r
  have hm0 : 0 < m := pow_pos (by norm_num) r
  let z0 : Fin m := ⟨0, hm0⟩
  have hchar : ∀ b : Fin m,
      {z : Fin (m * m + 1) → ℝ |
        scaleAdd (auxWord1 r (finProdFinEquiv (z0, b))) z s ∉ aOnlyWin r b} =
      {z : Fin (m * m + 1) → ℝ |
        ∃ c : Fin m, c ≠ b ∧ z ⟨b.1, lt_sq_succ_of_lt b.2⟩ + (Real.sqrt s / 2) * uParam m ≤ z ⟨c.1, lt_sq_succ_of_lt c.2⟩} := by
    intro b
    ext z
    simp only [Set.mem_ofPred_eq, aOnlyWin, not_forall]
    constructor
    · intro ⟨c, hcb, hnotlt⟩
      have hiff := distSq_auxWord1_AA_lt_iff hr b b c hcb z hs
      simp only [hcb, ↓reduceIte] at hiff
      dsimp only [m]
      exact ⟨c, hcb, by linarith [not_lt.mp (fun h => hnotlt (hiff.mpr h))]⟩
    · intro ⟨c, hcb, hle⟩
      refine ⟨c, hcb, fun h => ?_⟩
      have hiff := distSq_auxWord1_AA_lt_iff hr b b c hcb z hs
      simp only [hcb, ↓reduceIte] at hiff
      have hlt := hiff.mp h
      dsimp only [m] at hle
      linarith
  unfold pGroupA
  rw [hchar b₁, hchar z0]
  let a_idx : Fin (m * m + 1) := ⟨b₁.1, lt_sq_succ_of_lt b₁.2⟩
  let b_idx : Fin (m * m + 1) := ⟨0, Nat.zero_lt_succ _⟩
  let S0 : Set (Fin (m * m + 1) → ℝ) :=
    {z | ∃ c : Fin m, c ≠ z0 ∧ z b_idx + (Real.sqrt s / 2) * uParam m ≤ z ⟨c.1, lt_sq_succ_of_lt c.2⟩}
  have hS0_meas : MeasurableSet S0 := by
    have heq : S0 = ⋃ c ∈ (Finset.univ.erase z0 : Finset (Fin m)),
        {z | z b_idx + (Real.sqrt s / 2) * uParam m ≤ z ⟨c.1, lt_sq_succ_of_lt c.2⟩} := by
      ext z; simp [S0, Finset.mem_erase]
    rw [heq]
    exact Finset.measurableSet_biUnion _ fun c _ =>
      measurableSet_le ((measurable_pi_apply b_idx).add measurable_const) (measurable_pi_apply _)
  have hpre : (fun z : Fin (m * m + 1) → ℝ => z ∘ Equiv.swap a_idx b_idx) ⁻¹' S0 =
      {z | ∃ c : Fin m, c ≠ b₁ ∧ z a_idx + (Real.sqrt s / 2) * uParam m ≤ z ⟨c.1, lt_sq_succ_of_lt c.2⟩} := by
    ext z
    simp only [Set.mem_preimage, Set.mem_setOf_eq, Function.comp_apply, S0, Equiv.swap_apply_right]
    constructor
    · intro ⟨c, hcz0, hle⟩
      refine ⟨Equiv.swap b₁ z0 c, fun h => hcz0 (by
        have := congrArg (Equiv.swap b₁ z0) h
        simpa using this), ?_⟩
      by_cases hcb₁ : c = b₁
      · subst hcb₁
        simp only [Equiv.swap_apply_left]
        have heq_idx : (⟨c.1, lt_sq_succ_of_lt c.2⟩ : Fin (m * m + 1)) = a_idx := rfl
        rw [heq_idx, Equiv.swap_apply_left] at hle
        exact hle
      · have hswap_c : Equiv.swap b₁ z0 c = c := Equiv.swap_apply_of_ne_of_ne hcb₁ hcz0
        rw [hswap_c]
        have hne_a : (⟨c.1, lt_sq_succ_of_lt c.2⟩ : Fin (m * m + 1)) ≠ a_idx := fun h => hcb₁ (Fin.ext (by simpa using congrArg Fin.val h))
        have hne_b : (⟨c.1, lt_sq_succ_of_lt c.2⟩ : Fin (m * m + 1)) ≠ b_idx := fun h => hcz0 (Fin.ext (by simpa using congrArg Fin.val h))
        rw [Equiv.swap_apply_of_ne_of_ne hne_a hne_b] at hle
        exact hle
    · intro ⟨c, hcb₁, hle⟩
      refine ⟨Equiv.swap b₁ z0 c, fun h => hcb₁ (by
        have := congrArg (Equiv.swap b₁ z0) h
        simpa using this), ?_⟩
      by_cases hcz0 : c = z0
      · subst hcz0
        simp only [Equiv.swap_apply_right]
        have heq_idx : (⟨b₁.1, lt_sq_succ_of_lt b₁.2⟩ : Fin (m * m + 1)) = a_idx := rfl
        rw [heq_idx, Equiv.swap_apply_left]
        exact hle
      · have hswap_c : Equiv.swap b₁ z0 c = c := Equiv.swap_apply_of_ne_of_ne hcb₁ hcz0
        rw [hswap_c]
        have hne_a : (⟨c.1, lt_sq_succ_of_lt c.2⟩ : Fin (m * m + 1)) ≠ a_idx := fun h => hcb₁ (Fin.ext (by simpa using congrArg Fin.val h))
        have hne_b : (⟨c.1, lt_sq_succ_of_lt c.2⟩ : Fin (m * m + 1)) ≠ b_idx := fun h => hcz0 (Fin.ext (by simpa using congrArg Fin.val h))
        rw [Equiv.swap_apply_of_ne_of_ne hne_a hne_b]
        exact hle
  congr 1
  rw [← hpre, stdGauss_swap_measure a_idx b_idx S0 hS0_meas]

/-- Uniform symmetry across the `m - 1` Group-A competitors: conditional on Group-A
codeword `b₁` transmitted, every other Group-A codeword `b₂ ≠ b₁` wins the A-only
comparison with probability `pGroupA r s / (2^r - 1)`. -/
lemma aOnly_win_prob_eq {r : ℕ} (hr : 6 ≤ r) {b₁ b₂ : Fin (2 ^ r)} (hne : b₂ ≠ b₁)
    {s : ℝ} (hs : 0 < s) :
    ((stdGauss (2 ^ r * 2 ^ r + 1))
      {z | scaleAdd (auxWord1 r (finProdFinEquiv (⟨0, pow_pos (by norm_num) r⟩, b₁))) z s ∈
        aOnlyWin r b₂}).toReal = pGroupA r s / ((2 ^ r : ℝ) - 1) := by
  let m := 2 ^ r
  have hm0 : 0 < m := pow_pos (by norm_num) r
  have hm2 : 2 ≤ m := le_trans (by norm_num) (Nat.pow_le_pow_right (by norm_num) hr)
  let z0 : Fin m := ⟨0, hm0⟩
  -- Step 1: Any two competitors `c₁, c₂ ≠ b₁` have equal A-only winning probability via coordinate swap.
  have hwin_eq : ∀ c₁ c₂ : Fin m, c₁ ≠ b₁ → c₂ ≠ b₁ →
      (stdGauss (m * m + 1)) {z | scaleAdd (auxWord1 r (finProdFinEquiv (z0, b₁))) z s ∈ aOnlyWin r c₁} =
      (stdGauss (m * m + 1)) {z | scaleAdd (auxWord1 r (finProdFinEquiv (z0, b₁))) z s ∈ aOnlyWin r c₂} := by
    intro c₁ c₂ hc₁ hc₂
    have hchar : ∀ c : Fin m, c ≠ b₁ →
        {z : Fin (m * m + 1) → ℝ |
          scaleAdd (auxWord1 r (finProdFinEquiv (z0, b₁))) z s ∈ aOnlyWin r c} =
        {z : Fin (m * m + 1) → ℝ |
          z ⟨b₁.1, lt_sq_succ_of_lt b₁.2⟩ + (Real.sqrt s / 2) * uParam m < z ⟨c.1, lt_sq_succ_of_lt c.2⟩ ∧
          ∀ d : Fin m, d ≠ b₁ → d ≠ c → z ⟨d.1, lt_sq_succ_of_lt d.2⟩ < z ⟨c.1, lt_sq_succ_of_lt c.2⟩} := by
      intro c hcb₁
      ext z
      simp only [Set.mem_setOf_eq, aOnlyWin]
      constructor
      · intro h
        refine ⟨?_, fun d hdb₁ hdc => ?_⟩
        · have h1 := (distSq_auxWord1_AA_lt_iff hr b₁ c b₁ hcb₁.symm z hs).mp (h b₁ hcb₁.symm)
          simpa [m] using h1
        · have h2 := (distSq_auxWord1_AA_lt_iff hr b₁ c d hdc z hs).mp (h d hdc)
          simpa [m, hdb₁, hcb₁] using h2
      · rintro ⟨h1, h2⟩ d hdc
        have hz0' : (0 : Fin (2 ^ r)) = ⟨0, hm0⟩ := Fin.ext rfl
        rw [hz0']
        dsimp only [z0]
        rw [distSq_auxWord1_AA_lt_iff hr b₁ c d hdc z hs]
        by_cases hdb₁ : d = b₁
        · subst hdb₁; simpa [m] using h1
        · simpa [m, hdb₁, hcb₁] using h2 d hdb₁ hdc
    rw [hchar c₁ hc₁, hchar c₂ hc₂]
    let i₁ : Fin (m * m + 1) := ⟨c₁.1, lt_sq_succ_of_lt c₁.2⟩
    let i₂ : Fin (m * m + 1) := ⟨c₂.1, lt_sq_succ_of_lt c₂.2⟩
    let ib : Fin (m * m + 1) := ⟨b₁.1, lt_sq_succ_of_lt b₁.2⟩
    let S₂ : Set (Fin (m * m + 1) → ℝ) :=
      {z | z ib + (Real.sqrt s / 2) * uParam m < z i₂ ∧
        ∀ d : Fin m, d ≠ b₁ → d ≠ c₂ → z ⟨d.1, lt_sq_succ_of_lt d.2⟩ < z i₂}
    have hS₂_meas : MeasurableSet S₂ := by
      have h1 : MeasurableSet {z : Fin (m * m + 1) → ℝ |
          z ib + (Real.sqrt s / 2) * uParam m < z i₂} :=
        measurableSet_lt ((measurable_pi_apply ib).add measurable_const) (measurable_pi_apply i₂)
      have h2 : MeasurableSet {z : Fin (m * m + 1) → ℝ |
          ∀ d : Fin m, d ≠ b₁ → d ≠ c₂ → z ⟨d.1, lt_sq_succ_of_lt d.2⟩ < z i₂} := by
        have heq : {z : Fin (m * m + 1) → ℝ |
            ∀ d : Fin m, d ≠ b₁ → d ≠ c₂ → z ⟨d.1, lt_sq_succ_of_lt d.2⟩ < z i₂} =
            ⋂ d ∈ ((Finset.univ.erase b₁).erase c₂ : Finset (Fin m)),
              {z | z ⟨d.1, lt_sq_succ_of_lt d.2⟩ < z i₂} := by
          ext z
          simp only [Set.mem_setOf_eq, Set.mem_iInter, Finset.mem_erase, Finset.mem_univ, and_true]
          constructor
          · intro h d ⟨hdc₂, hdb₁⟩; exact h d hdb₁ hdc₂
          · intro h d hdb₁ hdc₂; exact h d ⟨hdc₂, hdb₁⟩
        rw [heq]
        exact Finset.measurableSet_biInter _ fun d _ =>
          measurableSet_lt (measurable_pi_apply _) (measurable_pi_apply i₂)
      exact h1.inter h2
    have hpre : (fun z : Fin (m * m + 1) → ℝ => z ∘ Equiv.swap i₁ i₂) ⁻¹' S₂ =
        {z | z ib + (Real.sqrt s / 2) * uParam m < z i₁ ∧
          ∀ d : Fin m, d ≠ b₁ → d ≠ c₁ → z ⟨d.1, lt_sq_succ_of_lt d.2⟩ < z i₁} := by
      have hib1 : ib ≠ i₁ := fun h => hc₁ (Fin.ext (by simpa using congrArg Fin.val h)).symm
      have hib2 : ib ≠ i₂ := fun h => hc₂ (Fin.ext (by simpa using congrArg Fin.val h)).symm
      ext z
      simp only [Set.mem_preimage, Set.mem_setOf_eq, Function.comp_apply, S₂,
        Equiv.swap_apply_of_ne_of_ne hib1 hib2, Equiv.swap_apply_right]
      constructor
      · rintro ⟨h1, h2⟩
        refine ⟨h1, fun d hdb₁ hdc₁ => ?_⟩
        by_cases hdc₂ : d = c₂
        · subst hdc₂
          have := h2 c₁ hc₁ (fun h => hdc₁ h.symm)
          simpa [i₁, Equiv.swap_apply_left] using this
        · have hdi1 : (⟨d.1, lt_sq_succ_of_lt d.2⟩ : Fin (m * m + 1)) ≠ i₁ := fun h => hdc₁ (Fin.ext (by simpa using congrArg Fin.val h))
          have hdi2 : (⟨d.1, lt_sq_succ_of_lt d.2⟩ : Fin (m * m + 1)) ≠ i₂ := fun h => hdc₂ (Fin.ext (by simpa using congrArg Fin.val h))
          have := h2 d hdb₁ hdc₂
          rwa [Equiv.swap_apply_of_ne_of_ne hdi1 hdi2] at this
      · rintro ⟨h1, h2⟩
        refine ⟨h1, fun d hdb₁ hdc₂ => ?_⟩
        by_cases hdc₁ : d = c₁
        · subst hdc₁
          have := h2 c₂ hc₂ (fun h => hdc₂ h.symm)
          simpa [i₁, Equiv.swap_apply_left] using this
        · have hdi1 : (⟨d.1, lt_sq_succ_of_lt d.2⟩ : Fin (m * m + 1)) ≠ i₁ := fun h => hdc₁ (Fin.ext (by simpa using congrArg Fin.val h))
          have hdi2 : (⟨d.1, lt_sq_succ_of_lt d.2⟩ : Fin (m * m + 1)) ≠ i₂ := fun h => hdc₂ (Fin.ext (by simpa using congrArg Fin.val h))
          have := h2 d hdb₁ hdc₁
          rwa [Equiv.swap_apply_of_ne_of_ne hdi1 hdi2]
    rw [← hpre, stdGauss_swap_measure i₁ i₂ S₂ hS₂_meas]
  -- Step 2: Sum over `c ∈ Finset.univ.erase b₁` equals `pGroupA r s` (A-only ties have measure 0).
  let subA : EqualEnergyCode (m * m + 1) m :=
    { codeword := fun c => auxWord1 r (finProdFinEquiv (z0, c))
      injective := fun c₁ c₂ h => by
        have h1 := auxWord1_injective hr h
        exact congrArg Prod.snd (finProdFinEquiv.injective h1)
      energy := fun c => normSq_auxWord1 hr _ }
  have hsubA_vor : ∀ c : Fin m, mlVoronoi subA c = aOnlyWin r c := fun _ => rfl
  have hsum := serOf_eq_sum_pep subA b₁ hs
  have hser_eq : serOf subA b₁ s = pGroupA r s := by
    unfold serOf
    rw [hsubA_vor b₁]
    exact aOnly_err_eq_pGroupA hr b₁ hs
  rw [hser_eq] at hsum
  have hpep_eq : ∀ c ∈ Finset.univ.erase b₁,
      pep subA b₁ c s =
        ((stdGauss (m * m + 1)) {z | scaleAdd (auxWord1 r (finProdFinEquiv (z0, b₁))) z s ∈ aOnlyWin r b₂}).toReal := by
    intro c hc
    unfold pep
    rw [hsubA_vor c]
    exact congrArg ENNReal.toReal (hwin_eq c b₂ (Finset.mem_erase.mp hc).1 hne)
  rw [Finset.sum_congr rfl hpep_eq, Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ b₁),
    Finset.card_fin, nsmul_eq_mul] at hsum
  have hcast : ((m - 1 : ℕ) : ℝ) = (m : ℝ) - 1 := by
    rw [Nat.cast_sub (by omega : 1 ≤ m), Nat.cast_one]
  have hm1_pos : (0 : ℝ) < (m : ℝ) - 1 := by
    have : (2 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm2
    linarith
  have hm_cast : (m : ℝ) = (2 : ℝ) ^ r := by simp [m]
  rw [hcast] at hsum
  rw [← hm_cast]
  field_simp [hm1_pos.ne']
  linarith

/-- Uniform cross-group error bound: for any `i ∈ A` and `s ≥ 1`, the probability that
any Group-B codeword beats `i` is at most `m² exp(-m² / 8)`. -/
lemma crossGroup_beats_A_le {r : ℕ} (hr : 6 ≤ r) {i : Fin (2 ^ r * 2 ^ r)}
    (hi : i.1 < 2 ^ r) {s : ℝ} (hs : 1 ≤ s) :
    ((stdGauss (2 ^ r * 2 ^ r + 1))
      {z | ∃ j : Fin (2 ^ r * 2 ^ r), ¬ j.1 < 2 ^ r ∧
        distSq (scaleAdd (auxWord1 r i) z s) (auxWord1 r j) ≤
          distSq (scaleAdd (auxWord1 r i) z s) (auxWord1 r i)}).toReal ≤
      ((2 ^ r : ℝ) ^ 2) * Real.exp (-((2 ^ r : ℝ) ^ 2) / 8) := by
  let m := 2 ^ r
  have hm_cast : (m : ℝ) = (2 : ℝ) ^ r := by simp [m]
  let D : ℝ := ((m * m + 1 : ℕ) : ℝ)
  have hs0 : 0 < s := by linarith
  let Bset : Finset (Fin (m * m)) := Finset.univ.filter (fun j => ¬ j.1 < m)
  have hsub : {z : Fin (m * m + 1) → ℝ |
      ∃ j : Fin (m * m), ¬ j.1 < m ∧
        distSq (scaleAdd (auxWord1 r i) z s) (auxWord1 r j) ≤
          distSq (scaleAdd (auxWord1 r i) z s) (auxWord1 r i)} ⊆
      ⋃ j ∈ Bset, {z | Real.sqrt s * distSq (auxWord1 r i) (auxWord1 r j) / 2 ≤
        dot (auxWord1 r j - auxWord1 r i) z} := by
    intro z ⟨j, hjB, hle⟩
    refine Set.mem_biUnion (Finset.mem_filter.mpr ⟨Finset.mem_univ j, hjB⟩) ?_
    have hdot := (distSq_scaleAdd_le_iff (auxWord1 r i) (auxWord1 r j) z hs0).mp hle
    change Real.sqrt s * distSq (auxWord1 r i) (auxWord1 r j) / 2 ≤
      dot (auxWord1 r j - auxWord1 r i) z
    linarith
  have hmu := le_trans (measure_mono (μ := stdGauss (m * m + 1)) hsub)
    (measure_biUnion_finset_le (μ := stdGauss (m * m + 1)) _ _)
  have hto := ENNReal.toReal_mono
    (ENNReal.sum_ne_top.mpr fun _ _ => measure_ne_top _ _) hmu
  rw [ENNReal.toReal_sum (fun _ _ => measure_ne_top _ _)] at hto
  refine le_trans hto ?_
  have hterm : ∀ j ∈ Bset,
      ((stdGauss (m * m + 1)) {z | Real.sqrt s * distSq (auxWord1 r i) (auxWord1 r j) / 2 ≤
        dot (auxWord1 r j - auxWord1 r i) z}).toReal ≤
        Real.exp (-((m : ℝ) ^ 2) / 8) := by
    intro j hj
    have hjB : ¬ j.1 < m := (Finset.mem_filter.mp hj).2
    have hji : j ≠ i := fun h => hjB (h ▸ hi)
    have hdiff_ne : auxWord1 r j - auxWord1 r i ≠ 0 := by
      intro h0
      apply hji
      apply auxWord1_injective hr
      funext t
      have ht := congrFun h0 t
      simp only [Pi.sub_apply, Pi.zero_apply] at ht
      linarith
    have hnorm : normSq (auxWord1 r j - auxWord1 r i) = distSq (auxWord1 r i) (auxWord1 r j) := by
      rw [normSq_sub, distSq_symm]
    rw [stdGauss_dot_ge hdiff_ne, hnorm]
    have hD_le := distSq_auxWord1_AB hr hi hjB
    have hd_pos : 0 < distSq (auxWord1 r i) (auxWord1 r j) := lt_of_lt_of_le (by positivity) hD_le
    have hsqrt_ne : Real.sqrt (distSq (auxWord1 r i) (auxWord1 r j)) ≠ 0 :=
      (Real.sqrt_pos.mpr hd_pos).ne'
    have harg : Real.sqrt s * distSq (auxWord1 r i) (auxWord1 r j) / 2 /
        Real.sqrt (distSq (auxWord1 r i) (auxWord1 r j)) =
        Real.sqrt s * Real.sqrt (distSq (auxWord1 r i) (auxWord1 r j)) / 2 := by
      have hsq := Real.sq_sqrt hd_pos.le
      field_simp [hsqrt_ne]
      nlinarith
    rw [harg]
    have harg_ge : (m : ℝ) / 2 ≤
        Real.sqrt s * Real.sqrt (distSq (auxWord1 r i) (auxWord1 r j)) / 2 := by
      have h1 : 1 ≤ Real.sqrt s := by rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt hs
      have h2 : (m : ℝ) ≤ Real.sqrt (distSq (auxWord1 r i) (auxWord1 r j)) := by
        have hm2 : (m : ℝ) ^ 2 ≤ distSq (auxWord1 r i) (auxWord1 r j) := by
          have : (m : ℝ) ^ 2 ≤ D := by dsimp only [D]; push_cast; nlinarith
          linarith
        calc (m : ℝ) = Real.sqrt ((m : ℝ) ^ 2) := (Real.sqrt_sq (Nat.cast_nonneg m)).symm
          _ ≤ Real.sqrt (distSq (auxWord1 r i) (auxWord1 r j)) := Real.sqrt_le_sqrt hm2
      nlinarith
    calc gaussTail (Real.sqrt s * Real.sqrt (distSq (auxWord1 r i) (auxWord1 r j)) / 2)
        ≤ gaussTail ((m : ℝ) / 2) := gaussTail_antitone harg_ge
      _ ≤ Real.exp (-((m : ℝ) / 2) ^ 2 / 2) := gaussTail_le_exp (by positivity)
      _ = Real.exp (-((m : ℝ) ^ 2) / 8) := by congr 1; ring
  calc ∑ j ∈ Bset, ((stdGauss (m * m + 1)) {z | Real.sqrt s * distSq (auxWord1 r i) (auxWord1 r j) / 2 ≤
          dot (auxWord1 r j - auxWord1 r i) z}).toReal
      ≤ ∑ _j ∈ Bset, Real.exp (-((m : ℝ) ^ 2) / 8) := Finset.sum_le_sum hterm
    _ = (Bset.card : ℝ) * Real.exp (-((m : ℝ) ^ 2) / 8) := by simp
    _ ≤ ((m : ℝ) ^ 2) * Real.exp (-((m : ℝ) ^ 2) / 8) := by
        refine mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le
        have hle : Bset.card ≤ m * m := by
          calc Bset.card ≤ (Finset.univ : Finset (Fin (m * m))).card := Finset.card_filter_le _ _
            _ = m * m := Finset.card_fin _
        have hcast : (Bset.card : ℝ) ≤ ((m * m : ℕ) : ℝ) := Nat.cast_le.mpr hle
        push_cast at hcast
        nlinarith
    _ = ((2 ^ r : ℝ) ^ 2) * Real.exp (-((2 ^ r : ℝ) ^ 2) / 8) := by rw [hm_cast]

/-- Uniform Group-B symbol error bound for `s ≥ 1`:
`serOf (auxCode1 r hr) i s ≤ m² exp(-m² / 8) + m⁻⁶`. -/
lemma serOf_auxCode1_B_le {r : ℕ} (hr : 6 ≤ r) {i : Fin (2 ^ r * 2 ^ r)}
    (hi : ¬ i.1 < 2 ^ r) {s : ℝ} (hs : 1 ≤ s) :
    serOf (auxCode1 r hr) i s ≤
      ((2 ^ r : ℝ) ^ 2) * Real.exp (-((2 ^ r : ℝ) ^ 2) / 8) + ((2 ^ r : ℝ)) ^ (-6 : ℝ) := by
  let m := 2 ^ r
  have hm_cast : (m : ℝ) = (2 : ℝ) ^ r := by simp [m]
  have hm1 : 1 ≤ m := Nat.one_le_pow r 2 (by norm_num)
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm1
  have hs0 : 0 < s := by linarith
  have h1 : 1 ≤ Real.sqrt s := by rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt hs
  have hsum := serOf_le_sum_gaussTail (auxCode1 r hr) i hs0
  refine le_trans hsum ?_
  have hsplit : ∑ k ∈ Finset.univ.erase i,
      gaussTail (Real.sqrt s * Real.sqrt (distSq (auxWord1 r i) (auxWord1 r k)) / 2) =
      (∑ k ∈ (Finset.univ.erase i).filter (fun k => k.1 < m),
        gaussTail (Real.sqrt s * Real.sqrt (distSq (auxWord1 r i) (auxWord1 r k)) / 2)) +
      (∑ k ∈ (Finset.univ.erase i).filter (fun k => ¬ k.1 < m),
        gaussTail (Real.sqrt s * Real.sqrt (distSq (auxWord1 r i) (auxWord1 r k)) / 2)) :=
    (Finset.sum_filter_add_sum_filter_not _ _ _).symm
  change ∑ k ∈ Finset.univ.erase i,
      gaussTail (Real.sqrt s * Real.sqrt (distSq (auxWord1 r i) (auxWord1 r k)) / 2) ≤ _
  rw [hsplit]
  refine add_le_add ?_ ?_
  · have htermA : ∀ k ∈ (Finset.univ.erase i).filter (fun k => k.1 < m),
        gaussTail (Real.sqrt s * Real.sqrt (distSq (auxWord1 r i) (auxWord1 r k)) / 2) ≤
          Real.exp (-((m : ℝ) ^ 2) / 8) := by
      intro k hk
      have hkA : k.1 < m := (Finset.mem_filter.mp hk).2
      have hD_le := distSq_auxWord1_AB hr hkA hi
      rw [distSq_symm] at hD_le
      have hm2 : (m : ℝ) ^ 2 ≤ distSq (auxWord1 r i) (auxWord1 r k) := by
        have : (m : ℝ) ^ 2 ≤ ((m * m + 1 : ℕ) : ℝ) := by push_cast; nlinarith
        linarith
      have harg_ge : (m : ℝ) / 2 ≤
          Real.sqrt s * Real.sqrt (distSq (auxWord1 r i) (auxWord1 r k)) / 2 := by
        have h2 : (m : ℝ) ≤ Real.sqrt (distSq (auxWord1 r i) (auxWord1 r k)) := by
          calc (m : ℝ) = Real.sqrt ((m : ℝ) ^ 2) := (Real.sqrt_sq (Nat.cast_nonneg m)).symm
            _ ≤ Real.sqrt (distSq (auxWord1 r i) (auxWord1 r k)) := Real.sqrt_le_sqrt hm2
        nlinarith
      calc gaussTail (Real.sqrt s * Real.sqrt (distSq (auxWord1 r i) (auxWord1 r k)) / 2)
          ≤ gaussTail ((m : ℝ) / 2) := gaussTail_antitone harg_ge
        _ ≤ Real.exp (-((m : ℝ) / 2) ^ 2 / 2) := gaussTail_le_exp (by positivity)
        _ = Real.exp (-((m : ℝ) ^ 2) / 8) := by congr 1; ring
    calc ∑ k ∈ (Finset.univ.erase i).filter (fun k => k.1 < m),
          gaussTail (Real.sqrt s * Real.sqrt (distSq (auxWord1 r i) (auxWord1 r k)) / 2)
        ≤ ∑ _k ∈ (Finset.univ.erase i).filter (fun k => k.1 < m),
            Real.exp (-((m : ℝ) ^ 2) / 8) := Finset.sum_le_sum htermA
      _ = (((Finset.univ.erase i).filter (fun k => k.1 < m)).card : ℝ) *
            Real.exp (-((m : ℝ) ^ 2) / 8) := by simp
      _ ≤ ((m : ℝ) ^ 2) * Real.exp (-((m : ℝ) ^ 2) / 8) := by
          refine mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le
          have hcard : ((Finset.univ.erase i).filter (fun k => k.1 < m)).card ≤ m * m := by
            calc ((Finset.univ.erase i).filter (fun k => k.1 < m)).card
                ≤ (Finset.univ.erase i).card := Finset.card_filter_le _ _
              _ ≤ (Finset.univ : Finset (Fin (m * m))).card := Finset.card_le_card (Finset.erase_subset _ _)
              _ = m * m := Finset.card_fin _
          have hc : (((Finset.univ.erase i).filter (fun k => k.1 < m)).card : ℝ) ≤ ((m * m : ℕ) : ℝ) :=
            Nat.cast_le.mpr hcard
          push_cast at hc
          nlinarith
      _ = ((2 ^ r : ℝ) ^ 2) * Real.exp (-((2 ^ r : ℝ) ^ 2) / 8) := by rw [hm_cast]
  · have htermB : ∀ k ∈ (Finset.univ.erase i).filter (fun k => ¬ k.1 < m),
        gaussTail (Real.sqrt s * Real.sqrt (distSq (auxWord1 r i) (auxWord1 r k)) / 2) ≤
          (m : ℝ) ^ (-8 : ℝ) := by
      intro k hk
      have hki : k ≠ i := (Finset.mem_erase.mp (Finset.mem_filter.mp hk).1).1
      have hkB : ¬ k.1 < m := (Finset.mem_filter.mp hk).2
      rw [distSq_auxWord1_BB hi hkB hki.symm]
      have harg_ge : (2 * Real.sqrt 2) * uParam m ≤
          Real.sqrt s * Real.sqrt (32 * (uParam m) ^ 2) / 2 := by
        have hsq : Real.sqrt (32 * (uParam m) ^ 2) = 4 * Real.sqrt 2 * uParam m := by
          have hu_nn : 0 ≤ uParam m := Real.sqrt_nonneg _
          have h32 : 32 * (uParam m) ^ 2 = (4 * Real.sqrt 2 * uParam m) ^ 2 := by
            rw [mul_pow, mul_pow, Real.sq_sqrt (by norm_num)]
            ring
          rw [h32, Real.sqrt_sq (by positivity)]
        rw [hsq]
        have hu_nn : 0 ≤ uParam m := Real.sqrt_nonneg _
        nlinarith [mul_nonneg (Real.sqrt_nonneg 2) hu_nn]
      calc gaussTail (Real.sqrt s * Real.sqrt (32 * (uParam m) ^ 2) / 2)
          ≤ gaussTail ((2 * Real.sqrt 2) * uParam m) := gaussTail_antitone harg_ge
        _ ≤ (m : ℝ) ^ (-(2 * Real.sqrt 2) ^ 2) := gaussTail_mul_uParam_le hm1 (by positivity)
        _ = (m : ℝ) ^ (-8 : ℝ) := by
            congr 1
            rw [mul_pow, Real.sq_sqrt (by norm_num)]
            norm_num
    calc ∑ k ∈ (Finset.univ.erase i).filter (fun k => ¬ k.1 < m),
          gaussTail (Real.sqrt s * Real.sqrt (distSq (auxWord1 r i) (auxWord1 r k)) / 2)
        ≤ ∑ _k ∈ (Finset.univ.erase i).filter (fun k => ¬ k.1 < m), (m : ℝ) ^ (-8 : ℝ) :=
          Finset.sum_le_sum htermB
      _ = (((Finset.univ.erase i).filter (fun k => ¬ k.1 < m)).card : ℝ) * (m : ℝ) ^ (-8 : ℝ) := by simp
      _ ≤ ((m : ℝ) ^ 2) * (m : ℝ) ^ (-8 : ℝ) := by
          refine mul_le_mul_of_nonneg_right ?_ (Real.rpow_nonneg hm_pos.le _)
          have hcard : ((Finset.univ.erase i).filter (fun k => ¬ k.1 < m)).card ≤ m * m := by
            calc ((Finset.univ.erase i).filter (fun k => ¬ k.1 < m)).card
                ≤ (Finset.univ.erase i).card := Finset.card_filter_le _ _
              _ ≤ (Finset.univ : Finset (Fin (m * m))).card := Finset.card_le_card (Finset.erase_subset _ _)
              _ = m * m := Finset.card_fin _
          have hc : (((Finset.univ.erase i).filter (fun k => ¬ k.1 < m)).card : ℝ) ≤ ((m * m : ℕ) : ℝ) :=
            Nat.cast_le.mpr hcard
          push_cast at hc
          nlinarith
      _ = (m : ℝ) ^ (-6 : ℝ) := by
          rw [← Real.rpow_natCast (m : ℝ) 2, ← Real.rpow_add hm_pos]
          norm_num
      _ = ((2 ^ r : ℝ)) ^ (-6 : ℝ) := by rw [hm_cast]

/-- Sharp bounds on `avgSER (auxCode1 r hr) s` for `s ≥ 1` in terms of `pGroupA r s`. -/
lemma avgSER_auxCode1_bounds {r : ℕ} (hr : 6 ≤ r) {s : ℝ} (hs : 1 ≤ s) :
    pGroupA r s / (2 ^ r : ℝ) ≤ avgSER (auxCode1 r hr) s ∧
      avgSER (auxCode1 r hr) s ≤
        pGroupA r s / (2 ^ r : ℝ) +
          2 * ((2 ^ r : ℝ) ^ 2) * Real.exp (-((2 ^ r : ℝ) ^ 2) / 8) + ((2 ^ r : ℝ)) ^ (-6 : ℝ) := by
  let m := 2 ^ r
  have hm_cast : (m : ℝ) = (2 : ℝ) ^ r := by simp [m]
  have hm0 : 0 < m := pow_pos (by norm_num) r
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm0
  have hs0 : 0 < s := by linarith
  let errAB : ℝ := ((m : ℝ) ^ 2) * Real.exp (-((m : ℝ) ^ 2) / 8)
  -- For each `i ∈ A`, `pGroupA r s ≤ serOf (auxCode1 r hr) i s ≤ pGroupA r s + errAB`.
  have hA_bounds : ∀ i : Fin (m * m), i.1 < m →
      pGroupA r s ≤ serOf (auxCode1 r hr) i s ∧ serOf (auxCode1 r hr) i s ≤ pGroupA r s + errAB := by
    intro i hi
    let b : Fin m := ⟨i.1, hi⟩
    have hi_eq : i = finProdFinEquiv (⟨0, hm0⟩, b) := by
      ext
      simp [finProdFinEquiv, b]
    have hsub_low : {z | scaleAdd (auxWord1 r i) z s ∉ aOnlyWin r b} ⊆
        {z | scaleAdd (auxWord1 r i) z s ∉ mlVoronoi (auxCode1 r hr) i} := by
      intro z hz hmem
      apply hz
      intro c hcb
      have hne : finProdFinEquiv (⟨0, hm0⟩, c) ≠ i := by
        intro heq
        rw [hi_eq] at heq
        exact hcb (congrArg Prod.snd (finProdFinEquiv.injective heq))
      have hlt := hmem (finProdFinEquiv (⟨0, hm0⟩, c)) hne
      simpa [auxCode1, hi_eq] using hlt
    have hsub_high : {z | scaleAdd (auxWord1 r i) z s ∉ mlVoronoi (auxCode1 r hr) i} ⊆
        {z | scaleAdd (auxWord1 r i) z s ∉ aOnlyWin r b} ∪
        {z | ∃ j : Fin (m * m), ¬ j.1 < m ∧
          distSq (scaleAdd (auxWord1 r i) z s) (auxWord1 r j) ≤
            distSq (scaleAdd (auxWord1 r i) z s) (auxWord1 r i)} := by
      intro z hz
      by_cases hAwin : scaleAdd (auxWord1 r i) z s ∈ aOnlyWin r b
      · right
        simp only [mlVoronoi, auxCode1, Set.mem_ofPred_eq, not_forall] at hz
        obtain ⟨j, hji, hnotlt⟩ := hz
        have hle : distSq (scaleAdd (auxWord1 r i) z s) (auxWord1 r j) ≤
            distSq (scaleAdd (auxWord1 r i) z s) (auxWord1 r i) :=
          le_of_not_gt hnotlt
        by_cases hjA : j.1 < m
        · let c : Fin m := ⟨j.1, hjA⟩
          have hj_eq : j = finProdFinEquiv (⟨0, hm0⟩, c) := by ext; simp [finProdFinEquiv, c]
          have hcb : c ≠ b := fun h => hji (by rw [hj_eq, hi_eq, h])
          have hlt := hAwin c hcb
          change distSq (scaleAdd (auxWord1 r i) z s) (auxWord1 r (finProdFinEquiv (⟨0, hm0⟩, b))) <
            distSq (scaleAdd (auxWord1 r i) z s) (auxWord1 r (finProdFinEquiv (⟨0, hm0⟩, c))) at hlt
          rw [← hi_eq, ← hj_eq] at hlt
          linarith
        · exact ⟨j, hjA, hle⟩
      · exact Or.inl hAwin
    have hlow : pGroupA r s ≤ serOf (auxCode1 r hr) i s := by
      rw [← aOnly_err_eq_pGroupA hr b hs0, ← hi_eq]
      exact ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono hsub_low)
    have hhigh : serOf (auxCode1 r hr) i s ≤ pGroupA r s + errAB := by
      have hmu := le_trans (measure_mono (μ := stdGauss (m * m + 1)) hsub_high)
        (measure_union_le (μ := stdGauss (m * m + 1)) _ _)
      have hto := ENNReal.toReal_mono
        (ENNReal.add_ne_top.mpr ⟨measure_ne_top _ _, measure_ne_top _ _⟩) hmu
      rw [ENNReal.toReal_add (measure_ne_top _ _) (measure_ne_top _ _)] at hto
      have h1 : ((stdGauss (m * m + 1)) {z | scaleAdd (auxWord1 r i) z s ∉ aOnlyWin r b}).toReal =
          pGroupA r s := by
        rw [hi_eq]
        exact aOnly_err_eq_pGroupA hr b hs0
      have h2 : ((stdGauss (m * m + 1)) {z | ∃ j : Fin (m * m), ¬ j.1 < m ∧
          distSq (scaleAdd (auxWord1 r i) z s) (auxWord1 r j) ≤
          distSq (scaleAdd (auxWord1 r i) z s) (auxWord1 r i)}).toReal ≤ errAB := by
        simpa [m, errAB] using crossGroup_beats_A_le hr hi hs
      change ((stdGauss (m * m + 1)) {z | scaleAdd (auxWord1 r i) z s ∉ mlVoronoi (auxCode1 r hr) i}).toReal ≤
        pGroupA r s + errAB
      linarith
    exact ⟨hlow, hhigh⟩
  -- Split `avgSER` into Group A (`card = m`) and Group B (`card = m^2 - m`).
  unfold avgSER
  have hsplit : ∑ i : Fin (m * m), serOf (auxCode1 r hr) i s =
      (∑ i ∈ Finset.univ.filter (fun i : Fin (m * m) => i.1 < m), serOf (auxCode1 r hr) i s) +
      (∑ i ∈ Finset.univ.filter (fun i : Fin (m * m) => ¬ i.1 < m), serOf (auxCode1 r hr) i s) :=
    (Finset.sum_filter_add_sum_filter_not _ _ _).symm
  have hcardA : (Finset.univ.filter (fun i : Fin (m * m) => i.1 < m)).card = m := by
    have heq : Finset.univ.filter (fun i : Fin (m * m) => i.1 < m) =
        Finset.univ.image (fun b : Fin m => finProdFinEquiv (⟨0, hm0⟩, b)) := by
      ext i
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
      constructor
      · intro hi
        refine ⟨⟨i.1, hi⟩, ?_⟩
        ext; simp [finProdFinEquiv]
      · rintro ⟨b, rfl⟩
        rw [finProdFinEquiv_zero_val]
        exact b.2
    rw [heq, Finset.card_image_of_injective _ (fun b₁ b₂ h => congrArg Prod.snd (finProdFinEquiv.injective h)),
      Finset.card_fin]
  have hcardB_le : (Finset.univ.filter (fun i : Fin (m * m) => ¬ i.1 < m)).card ≤ m * m := by
    calc (Finset.univ.filter (fun i : Fin (m * m) => ¬ i.1 < m)).card
        ≤ (Finset.univ : Finset (Fin (m * m))).card := Finset.card_filter_le _ _
      _ = m * m := Finset.card_fin _
  rw [hsplit]
  constructor
  · have hA_sum : (m : ℝ) * pGroupA r s ≤
        ∑ i ∈ Finset.univ.filter (fun i : Fin (m * m) => i.1 < m), serOf (auxCode1 r hr) i s := by
      calc (m : ℝ) * pGroupA r s
          = ∑ _i ∈ Finset.univ.filter (fun i : Fin (m * m) => i.1 < m), pGroupA r s := by
            rw [Finset.sum_const, hcardA, nsmul_eq_mul]
        _ ≤ ∑ i ∈ Finset.univ.filter (fun i : Fin (m * m) => i.1 < m), serOf (auxCode1 r hr) i s :=
            Finset.sum_le_sum fun i hi => (hA_bounds i (Finset.mem_filter.mp hi).2).1
    have hB_nn : 0 ≤ ∑ i ∈ Finset.univ.filter (fun i : Fin (m * m) => ¬ i.1 < m),
        serOf (auxCode1 r hr) i s :=
      Finset.sum_nonneg fun i _ => serOf_nonneg _ i s
    have hmul := mul_le_mul_of_nonneg_left (le_add_of_le_of_nonneg hA_sum hB_nn)
      (by positivity : (0 : ℝ) ≤ 1 / ((m * m : ℕ) : ℝ))
    have hlhs : 1 / ((m * m : ℕ) : ℝ) * ((m : ℝ) * pGroupA r s) = pGroupA r s / (m : ℝ) := by
      push_cast
      field_simp [hm_pos.ne']
    rw [← hm_cast]
    linarith
  · have hA_sum : ∑ i ∈ Finset.univ.filter (fun i : Fin (m * m) => i.1 < m),
        serOf (auxCode1 r hr) i s ≤ (m : ℝ) * (pGroupA r s + errAB) := by
      calc ∑ i ∈ Finset.univ.filter (fun i : Fin (m * m) => i.1 < m), serOf (auxCode1 r hr) i s
          ≤ ∑ _i ∈ Finset.univ.filter (fun i : Fin (m * m) => i.1 < m), (pGroupA r s + errAB) :=
            Finset.sum_le_sum fun i hi => (hA_bounds i (Finset.mem_filter.mp hi).2).2
        _ = (m : ℝ) * (pGroupA r s + errAB) := by rw [Finset.sum_const, hcardA, nsmul_eq_mul]
    have hB_sum : ∑ i ∈ Finset.univ.filter (fun i : Fin (m * m) => ¬ i.1 < m),
        serOf (auxCode1 r hr) i s ≤ ((m * m : ℕ) : ℝ) * (errAB + (m : ℝ) ^ (-6 : ℝ)) := by
      calc ∑ i ∈ Finset.univ.filter (fun i : Fin (m * m) => ¬ i.1 < m), serOf (auxCode1 r hr) i s
          ≤ ∑ _i ∈ Finset.univ.filter (fun i : Fin (m * m) => ¬ i.1 < m), (errAB + (m : ℝ) ^ (-6 : ℝ)) :=
            Finset.sum_le_sum fun i hi => by
              have h := serOf_auxCode1_B_le hr (Finset.mem_filter.mp hi).2 hs
              rwa [← hm_cast] at h
        _ = ((Finset.univ.filter (fun i : Fin (m * m) => ¬ i.1 < m)).card : ℝ) *
              (errAB + (m : ℝ) ^ (-6 : ℝ)) := by rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ ((m * m : ℕ) : ℝ) * (errAB + (m : ℝ) ^ (-6 : ℝ)) :=
            mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hcardB_le) (by positivity)
    have hmul := mul_le_mul_of_nonneg_left (add_le_add hA_sum hB_sum)
      (by positivity : (0 : ℝ) ≤ 1 / ((m * m : ℕ) : ℝ))
    have hm1 : (1 : ℝ) ≤ (m : ℝ) := Nat.one_le_cast.mpr hm0
    have herr_nn : 0 ≤ errAB := by positivity
    have hrhs : 1 / ((m * m : ℕ) : ℝ) *
        ((m : ℝ) * (pGroupA r s + errAB) + ((m * m : ℕ) : ℝ) * (errAB + (m : ℝ) ^ (-6 : ℝ))) ≤
        pGroupA r s / (m : ℝ) + 2 * errAB + (m : ℝ) ^ (-6 : ℝ) := by
      have hsimpl : 1 / ((m * m : ℕ) : ℝ) *
          ((m : ℝ) * (pGroupA r s + errAB) + ((m * m : ℕ) : ℝ) * (errAB + (m : ℝ) ^ (-6 : ℝ))) =
          pGroupA r s / (m : ℝ) + errAB / (m : ℝ) + errAB + (m : ℝ) ^ (-6 : ℝ) := by
        push_cast
        field_simp [hm_pos.ne']
        ring
      rw [hsimpl]
      have hdiv_le : errAB / (m : ℝ) ≤ errAB := div_le_self herr_nn hm1
      linarith
    rw [← hm_cast]
    linarith

/-- Reindexed `auxCode1` with message count `2 ^ (r + r)` and product binary labeling. -/
noncomputable def auxCode1Pow (r : ℕ) (hr : 6 ≤ r) :
    EqualEnergyCode (2 ^ r * 2 ^ r + 1) (2 ^ (r + r)) :=
  reindexCode (pow_add 2 r r).symm (auxCode1 r hr)

/-- Binary labeling for `auxCode1Pow`: first `r` bits identify the block (all equal to
`bitEquiv r 0` on Group A), second `r` bits label the `m = 2^r` points inside the block. -/
def auxLabel1 (r : ℕ) : Fin (2 ^ (r + r)) ≃ (Fin (r + r) → Bool) :=
  prodLabel (bitEquiv r) (bitEquiv r)

/-- Sharp bounds on `avgBER (auxCode1Pow r hr) (auxLabel1 r) s` for `s ≥ 1` in terms of
`pGroupA r s / (4 * (2^r - 1))`. -/
lemma avgBER_auxCode1Pow_bounds {r : ℕ} (hr : 6 ≤ r) {s : ℝ} (hs : 1 ≤ s) :
    let m : ℕ := 2 ^ r
    let errAB : ℝ := ((m : ℝ) ^ 2) * Real.exp (-((m : ℝ) ^ 2) / 8)
    pGroupA r s / (4 * ((m : ℝ) - 1)) - errAB ≤
      avgBER (auxCode1Pow r hr) (auxLabel1 r) s ∧
    avgBER (auxCode1Pow r hr) (auxLabel1 r) s ≤
      pGroupA r s / (4 * ((m : ℝ) - 1)) + 3 * errAB + (m : ℝ) ^ (-6 : ℝ) := by
  intro m errAB
  have hm_cast : (m : ℝ) = (2 : ℝ) ^ r := by simp [m]
  have hm0 : 0 < m := pow_pos (by norm_num) r
  have hm2 : 2 ≤ m := le_trans (by norm_num) (Nat.pow_le_pow_right (by norm_num) hr)
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm0
  have hr_pos : (0 : ℝ) < (r : ℝ) := by positivity
  have hs0 : 0 < s := by linarith
  let e : Fin (m * m) ≃ Fin (2 ^ (r + r)) := finCastEquiv (pow_add 2 r r).symm
  let z0 : Fin m := ⟨0, hm0⟩
  have hz0_eq : z0 = (0 : Fin m) := rfl
  -- For any Group-A codeword `i = finProdFinEquiv (0, b₁)`, estimate its expected Hamming error.
  have hrowA : ∀ b₁ : Fin m,
      let i : Fin (m * m) := finProdFinEquiv (z0, b₁)
      ((r : ℝ) * (m : ℝ) / (2 * ((m : ℝ) - 1))) * pGroupA r s - (r : ℝ) * errAB ≤
        ∑ j : Fin (m * m),
          (hammingDist (auxLabel1 r (e i)) (auxLabel1 r (e j)) : ℝ) * pep (auxCode1 r hr) i j s ∧
      ∑ j : Fin (m * m),
          (hammingDist (auxLabel1 r (e i)) (auxLabel1 r (e j)) : ℝ) * pep (auxCode1 r hr) i j s ≤
        ((r : ℝ) * (m : ℝ) / (2 * ((m : ℝ) - 1))) * pGroupA r s + 2 * (r : ℝ) * errAB := by
    intro b₁ i
    have hiA : i.1 < m := by rw [finProdFinEquiv_zero_val]; exact b₁.2
    let q : ℝ := pGroupA r s / ((m : ℝ) - 1)
    -- Split `j` into Group A (`j.1 < m`) and Group B (`¬ j.1 < m`).
    have hsplit : ∑ j : Fin (m * m),
        (hammingDist (auxLabel1 r (e i)) (auxLabel1 r (e j)) : ℝ) * pep (auxCode1 r hr) i j s =
        (∑ b₂ : Fin m,
          (hammingDist (auxLabel1 r (e i)) (auxLabel1 r (e (finProdFinEquiv (z0, b₂)))) : ℝ) *
            pep (auxCode1 r hr) i (finProdFinEquiv (z0, b₂)) s) +
        (∑ j ∈ Finset.univ.filter (fun j : Fin (m * m) => ¬ j.1 < m),
          (hammingDist (auxLabel1 r (e i)) (auxLabel1 r (e j)) : ℝ) * pep (auxCode1 r hr) i j s) := by
      rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun j : Fin (m * m) => j.1 < m)]
      congr 1
      have hA_img : Finset.univ.filter (fun j : Fin (m * m) => j.1 < m) =
          Finset.univ.image (fun b₂ : Fin m => finProdFinEquiv (z0, b₂)) := by
        ext j
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
        constructor
        · intro hj; exact ⟨⟨j.1, hj⟩, by ext; simp [finProdFinEquiv, z0]⟩
        · rintro ⟨b₂, rfl⟩; rw [finProdFinEquiv_zero_val]; exact b₂.2
      rw [hA_img, Finset.sum_image (fun x _ y _ h => congrArg Prod.snd (finProdFinEquiv.injective h))]
    -- Group B destination part is in `[0, 2 r * errAB]`.
    have hB_nn : 0 ≤ ∑ j ∈ Finset.univ.filter (fun j : Fin (m * m) => ¬ j.1 < m),
        (hammingDist (auxLabel1 r (e i)) (auxLabel1 r (e j)) : ℝ) * pep (auxCode1 r hr) i j s :=
      Finset.sum_nonneg fun j _ => mul_nonneg (Nat.cast_nonneg _) (pep_nonneg _ i j s)
    have hB_le : ∑ j ∈ Finset.univ.filter (fun j : Fin (m * m) => ¬ j.1 < m),
        (hammingDist (auxLabel1 r (e i)) (auxLabel1 r (e j)) : ℝ) * pep (auxCode1 r hr) i j s ≤
        2 * (r : ℝ) * errAB := by
      have hsum_pep_B : ∑ j ∈ Finset.univ.filter (fun j : Fin (m * m) => ¬ j.1 < m),
          pep (auxCode1 r hr) i j s ≤ errAB := by
        let Bset := Finset.univ.filter (fun j : Fin (m * m) => ¬ j.1 < m)
        let S : Fin (m * m) → Set (Fin (m * m + 1) → ℝ) := fun j =>
          {z | scaleAdd (auxWord1 r i) z s ∈ mlVoronoi (auxCode1 r hr) j}
        have hdisj : Set.PairwiseDisjoint (Bset : Set (Fin (m * m))) S := fun a _ b _ hab =>
          (mlVoronoi_disjoint (auxCode1 r hr) hab).preimage _
        have hmeas : ∀ j ∈ Bset, MeasurableSet (S j) := fun j _ =>
          (measurable_scaleAdd _ s) (mlVoronoi_measurableSet _ j)
        have hsub : (⋃ j ∈ Bset, S j) ⊆ {z | ∃ j : Fin (m * m), ¬ j.1 < m ∧
            distSq (scaleAdd (auxWord1 r i) z s) (auxWord1 r j) ≤
              distSq (scaleAdd (auxWord1 r i) z s) (auxWord1 r i)} := by
          intro z hz
          obtain ⟨j, hjB, hjmem⟩ := Set.mem_iUnion₂.mp hz
          have hj_notA : ¬ j.1 < m := (Finset.mem_filter.mp hjB).2
          have hji : j ≠ i := fun h => hj_notA (h ▸ hiA)
          exact ⟨j, hj_notA, (hjmem i hji.symm).le⟩
        have hmu : ∑ j ∈ Bset, (stdGauss (m * m + 1)) (S j) ≤
            (stdGauss (m * m + 1)) {z | ∃ j : Fin (m * m), ¬ j.1 < m ∧
              distSq (scaleAdd (auxWord1 r i) z s) (auxWord1 r j) ≤
                distSq (scaleAdd (auxWord1 r i) z s) (auxWord1 r i)} := by
          rw [← measure_biUnion_finset hdisj hmeas]
          exact measure_mono hsub
        have hto := ENNReal.toReal_mono (measure_ne_top _ _) hmu
        rw [ENNReal.toReal_sum (fun _ _ => measure_ne_top _ _)] at hto
        have hcross := crossGroup_beats_A_le hr hiA hs
        rw [← hm_cast] at hcross
        exact le_trans hto hcross
      calc ∑ j ∈ Finset.univ.filter (fun j : Fin (m * m) => ¬ j.1 < m),
            (hammingDist (auxLabel1 r (e i)) (auxLabel1 r (e j)) : ℝ) * pep (auxCode1 r hr) i j s
          ≤ ∑ j ∈ Finset.univ.filter (fun j : Fin (m * m) => ¬ j.1 < m),
              (2 * (r : ℝ)) * pep (auxCode1 r hr) i j s := by
            refine Finset.sum_le_sum fun j _ => ?_
            have hd : hammingDist (auxLabel1 r (e i)) (auxLabel1 r (e j)) ≤ r + r :=
              hammingDist_le _ _
            have hd_r : (hammingDist (auxLabel1 r (e i)) (auxLabel1 r (e j)) : ℝ) ≤ 2 * (r : ℝ) := by
              have h1 : (hammingDist (auxLabel1 r (e i)) (auxLabel1 r (e j)) : ℝ) ≤ ((r + r : ℕ) : ℝ) :=
                Nat.cast_le.mpr hd
              push_cast at h1
              linarith
            exact mul_le_mul_of_nonneg_right hd_r (pep_nonneg _ i j s)
        _ = (2 * (r : ℝ)) * ∑ j ∈ Finset.univ.filter (fun j : Fin (m * m) => ¬ j.1 < m),
              pep (auxCode1 r hr) i j s := (Finset.mul_sum _ _ _).symm
        _ ≤ (2 * (r : ℝ)) * errAB := mul_le_mul_of_nonneg_left hsum_pep_B (by positivity)
    -- Group A destination part: exact Hamming distance inside A and transitivity difference bound.
    have hhdA : ∀ b₂ : Fin m,
        hammingDist (auxLabel1 r (e i)) (auxLabel1 r (e (finProdFinEquiv (z0, b₂)))) =
          hammingDist (bitEquiv r b₁) (bitEquiv r b₂) := by
      intro b₂
      have h := hammingDist_prodLabel (bitEquiv r) (bitEquiv r) z0 z0 b₁ b₂
      rw [hammingDist_self, zero_add] at h
      exact h
    have hsum_hdA : (∑ b₂ ∈ Finset.univ.erase b₁,
        (hammingDist (bitEquiv r b₁) (bitEquiv r b₂) : ℝ)) * q =
        ((r : ℝ) * (m : ℝ) / (2 * ((m : ℝ) - 1))) * pGroupA r s := by
      have htot_nat : 2 * ∑ b₂ : Fin m, hammingDist (bitEquiv r b₁) (bitEquiv r b₂) = r * m := by
        have h1 := two_mul_sum_hammingDist r (bitEquiv r b₁)
        rw [← (bitEquiv r).sum_comp] at h1
        exact h1
      have herase_nat : ∑ b₂ ∈ Finset.univ.erase b₁, hammingDist (bitEquiv r b₁) (bitEquiv r b₂) =
          ∑ b₂ : Fin m, hammingDist (bitEquiv r b₁) (bitEquiv r b₂) := by
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ b₁), hammingDist_self, zero_add]
      have htot_r : 2 * (∑ b₂ ∈ Finset.univ.erase b₁,
          (hammingDist (bitEquiv r b₁) (bitEquiv r b₂) : ℝ)) = (r : ℝ) * (m : ℝ) := by
        rw [← Nat.cast_sum, herase_nat]
        exact_mod_cast htot_nat
      have hm1_ne : (m : ℝ) - 1 ≠ 0 := by
        have : (2 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm2
        linarith
      dsimp only [q]
      field_simp [hm1_ne]
      have hmul := congrArg (· * pGroupA r s) htot_r
      linarith
    -- For each `b₂ ≠ b₁`, `pep i (0, b₂) ≤ q`.
    have hpep_le_q : ∀ b₂ ∈ Finset.univ.erase b₁,
        pep (auxCode1 r hr) i (finProdFinEquiv (z0, b₂)) s ≤ q := by
      intro b₂ hb₂
      have hne : b₂ ≠ b₁ := (Finset.mem_erase.mp hb₂).1
      have hwin := aOnly_win_prob_eq hr hne hs0
      rw [← hm_cast] at hwin
      dsimp only [q]
      rw [← hwin]
      refine ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono ?_)
      intro z hz c hc
      have hne_c : finProdFinEquiv (z0, c) ≠ finProdFinEquiv (z0, b₂) := fun h =>
        hc (congrArg Prod.snd (finProdFinEquiv.injective h))
      simpa [hz0_eq, i, auxCode1] using hz (finProdFinEquiv (z0, c)) hne_c
    -- Transitivity bound: `∑_{b₂ ≠ b₁} (q - pep i (0, b₂)) ≤ errAB`.
    have hdiff_sum : ∑ b₂ ∈ Finset.univ.erase b₁,
        (q - pep (auxCode1 r hr) i (finProdFinEquiv (z0, b₂)) s) ≤ errAB := by
      let W : Fin m → Set (Fin (m * m + 1) → ℝ) := fun b₂ =>
        {z | scaleAdd (auxWord1 r i) z s ∈ aOnlyWin r b₂} \
        {z | scaleAdd (auxWord1 r i) z s ∈ mlVoronoi (auxCode1 r hr) (finProdFinEquiv (z0, b₂))}
      have hterm_diff : ∀ b₂ ∈ Finset.univ.erase b₁,
          q - pep (auxCode1 r hr) i (finProdFinEquiv (z0, b₂)) s =
            ((stdGauss (m * m + 1)) (W b₂)).toReal := by
        intro b₂ hb₂
        have hne : b₂ ≠ b₁ := (Finset.mem_erase.mp hb₂).1
        have hwin := aOnly_win_prob_eq hr hne hs0
        rw [← hm_cast] at hwin
        dsimp only [q]
        rw [← hwin]
        have hsub : {z | scaleAdd (auxWord1 r i) z s ∈ mlVoronoi (auxCode1 r hr) (finProdFinEquiv (z0, b₂))} ⊆
            {z | scaleAdd (auxWord1 r i) z s ∈ aOnlyWin r b₂} := by
          intro z hz c hc
          have hne_c : finProdFinEquiv (z0, c) ≠ finProdFinEquiv (z0, b₂) := fun h =>
            hc (congrArg Prod.snd (finProdFinEquiv.injective h))
          simpa [hz0_eq, i, auxCode1] using hz (finProdFinEquiv (z0, c)) hne_c
        have hmeas_ml : MeasurableSet
            {z | scaleAdd (auxWord1 r i) z s ∈ mlVoronoi (auxCode1 r hr) (finProdFinEquiv (z0, b₂))} :=
          (measurable_scaleAdd _ s) (mlVoronoi_measurableSet _ _)
        have hdiff_mu := measure_diff (μ := stdGauss (m * m + 1)) hsub hmeas_ml.nullMeasurableSet
          (measure_ne_top (stdGauss (m * m + 1)) _)
        change _ - ((stdGauss (m * m + 1)) _).toReal = ((stdGauss (m * m + 1)) (W b₂)).toReal
        rw [show W b₂ = _ from rfl, hdiff_mu,
          ENNReal.toReal_sub_of_le (measure_mono hsub) (measure_ne_top _ _)]
        have hmk0 : (⟨0, pow_pos (by norm_num) r⟩ : Fin (2 ^ r)) = (0 : Fin (2 ^ r)) :=
          Fin.ext (by simp)
        simp only [m, i, hz0_eq, hmk0, auxCode1]
      rw [Finset.sum_congr rfl hterm_diff]
      have hdisj : Set.PairwiseDisjoint (Finset.univ.erase b₁ : Set (Fin m)) W := by
        intro c₁ _ c₂ _ hc
        change Disjoint (W c₁) (W c₂)
        rw [Set.disjoint_left]
        intro z hz₁ hz₂
        have h1 := hz₁.1 c₂ hc.symm
        have h2 := hz₂.1 c₁ hc
        linarith
      have hmeasW : ∀ b₂ ∈ Finset.univ.erase b₁, MeasurableSet (W b₂) := by
        intro b₂ _
        have hA_meas : MeasurableSet {z | scaleAdd (auxWord1 r i) z s ∈ aOnlyWin r b₂} := by
          have heq : {z | scaleAdd (auxWord1 r i) z s ∈ aOnlyWin r b₂} =
              ⋂ c ∈ (Finset.univ.erase b₂ : Finset (Fin m)),
                {z | distSq (scaleAdd (auxWord1 r i) z s) (auxWord1 r (finProdFinEquiv (z0, b₂))) <
                     distSq (scaleAdd (auxWord1 r i) z s) (auxWord1 r (finProdFinEquiv (z0, c)))} := by
            ext z; simp [aOnlyWin, Finset.mem_erase, hz0_eq, m]
          rw [heq]
          exact Finset.measurableSet_biInter _ fun c _ =>
            measurableSet_lt ((measurable_distSq_right _).comp (measurable_scaleAdd _ s))
              ((measurable_distSq_right _).comp (measurable_scaleAdd _ s))
        exact hA_meas.diff ((measurable_scaleAdd _ s) (mlVoronoi_measurableSet _ _))
      have hsub_B : (⋃ b₂ ∈ Finset.univ.erase b₁, W b₂) ⊆
          {z | ∃ j : Fin (m * m), ¬ j.1 < m ∧
            distSq (scaleAdd (auxWord1 r i) z s) (auxWord1 r j) ≤
              distSq (scaleAdd (auxWord1 r i) z s) (auxWord1 r i)} := by
        intro z hz
        obtain ⟨b₂, hb₂, hzW⟩ := Set.mem_iUnion₂.mp hz
        have hne : b₂ ≠ b₁ := (Finset.mem_erase.mp hb₂).1
        have hlt_b₁ : distSq (scaleAdd (auxWord1 r i) z s) (auxWord1 r (finProdFinEquiv (z0, b₂))) <
            distSq (scaleAdd (auxWord1 r i) z s) (auxWord1 r i) := by
          simpa [hz0_eq, i] using hzW.1 b₁ hne.symm
        have hnotml := hzW.2
        simp only [mlVoronoi, auxCode1, Set.mem_ofPred_eq, not_forall] at hnotml
        obtain ⟨j, hjb₂, hnotlt⟩ := hnotml
        have hle_j : distSq (scaleAdd (auxWord1 r i) z s) (auxWord1 r j) ≤
            distSq (scaleAdd (auxWord1 r i) z s) (auxWord1 r (finProdFinEquiv (z0, b₂))) :=
          le_of_not_gt hnotlt
        by_cases hjA : j.1 < m
        · let c : Fin m := ⟨j.1, hjA⟩
          have hj_eq : j = finProdFinEquiv (z0, c) := by ext; simp [finProdFinEquiv, z0, c]
          have hcb₂ : c ≠ b₂ := fun h => hjb₂ (by rw [hj_eq, h])
          have hlt_c := hzW.1 c hcb₂
          simp only [← hz0_eq] at hlt_c
          rw [← hj_eq] at hlt_c
          linarith
        · exact ⟨j, hjA, le_of_lt (lt_of_le_of_lt hle_j hlt_b₁)⟩
      have hmu : ∑ b₂ ∈ Finset.univ.erase b₁, (stdGauss (m * m + 1)) (W b₂) ≤
          (stdGauss (m * m + 1)) {z | ∃ j : Fin (m * m), ¬ j.1 < m ∧
            distSq (scaleAdd (auxWord1 r i) z s) (auxWord1 r j) ≤
              distSq (scaleAdd (auxWord1 r i) z s) (auxWord1 r i)} := by
        rw [← measure_biUnion_finset hdisj hmeasW]
        exact measure_mono hsub_B
      have hto := ENNReal.toReal_mono (measure_ne_top _ _) hmu
      rw [ENNReal.toReal_sum (fun _ _ => measure_ne_top _ _)] at hto
      have hcross := crossGroup_beats_A_le hr hiA hs
      rw [← hm_cast] at hcross
      exact le_trans hto hcross
    -- Combine Group A sum bounds.
    have hA_eq : ∑ b₂ : Fin m,
        (hammingDist (auxLabel1 r (e i)) (auxLabel1 r (e (finProdFinEquiv (z0, b₂)))) : ℝ) *
          pep (auxCode1 r hr) i (finProdFinEquiv (z0, b₂)) s =
        ∑ b₂ ∈ Finset.univ.erase b₁,
          (hammingDist (bitEquiv r b₁) (bitEquiv r b₂) : ℝ) *
            pep (auxCode1 r hr) i (finProdFinEquiv (z0, b₂)) s := by
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ b₁), hhdA b₁, hammingDist_self,
        Nat.cast_zero, zero_mul, zero_add]
      exact Finset.sum_congr rfl fun b₂ _ => by rw [hhdA b₂]
    have hA_upper : ∑ b₂ ∈ Finset.univ.erase b₁,
        (hammingDist (bitEquiv r b₁) (bitEquiv r b₂) : ℝ) *
          pep (auxCode1 r hr) i (finProdFinEquiv (z0, b₂)) s ≤
        ((r : ℝ) * (m : ℝ) / (2 * ((m : ℝ) - 1))) * pGroupA r s := by
      rw [← hsum_hdA, Finset.sum_mul]
      exact Finset.sum_le_sum fun b₂ hb₂ =>
        mul_le_mul_of_nonneg_left (hpep_le_q b₂ hb₂) (Nat.cast_nonneg _)
    have hA_lower : ((r : ℝ) * (m : ℝ) / (2 * ((m : ℝ) - 1))) * pGroupA r s - (r : ℝ) * errAB ≤
        ∑ b₂ ∈ Finset.univ.erase b₁,
          (hammingDist (bitEquiv r b₁) (bitEquiv r b₂) : ℝ) *
            pep (auxCode1 r hr) i (finProdFinEquiv (z0, b₂)) s := by
      have hdiff_hd : ((r : ℝ) * (m : ℝ) / (2 * ((m : ℝ) - 1))) * pGroupA r s -
          ∑ b₂ ∈ Finset.univ.erase b₁,
            (hammingDist (bitEquiv r b₁) (bitEquiv r b₂) : ℝ) *
              pep (auxCode1 r hr) i (finProdFinEquiv (z0, b₂)) s ≤ (r : ℝ) * errAB := by
        rw [← hsum_hdA, Finset.sum_mul, ← Finset.sum_sub_distrib]
        calc ∑ b₂ ∈ Finset.univ.erase b₁,
              ((hammingDist (bitEquiv r b₁) (bitEquiv r b₂) : ℝ) * q -
                (hammingDist (bitEquiv r b₁) (bitEquiv r b₂) : ℝ) *
                  pep (auxCode1 r hr) i (finProdFinEquiv (z0, b₂)) s)
            = ∑ b₂ ∈ Finset.univ.erase b₁,
                (hammingDist (bitEquiv r b₁) (bitEquiv r b₂) : ℝ) *
                  (q - pep (auxCode1 r hr) i (finProdFinEquiv (z0, b₂)) s) :=
              Finset.sum_congr rfl fun b₂ _ => by ring
          _ ≤ ∑ b₂ ∈ Finset.univ.erase b₁,
                (r : ℝ) * (q - pep (auxCode1 r hr) i (finProdFinEquiv (z0, b₂)) s) := by
              refine Finset.sum_le_sum fun b₂ hb₂ => ?_
              exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (hammingDist_le _ _))
                (sub_nonneg.mpr (hpep_le_q b₂ hb₂))
          _ = (r : ℝ) * ∑ b₂ ∈ Finset.univ.erase b₁,
                (q - pep (auxCode1 r hr) i (finProdFinEquiv (z0, b₂)) s) := (Finset.mul_sum _ _ _).symm
          _ ≤ (r : ℝ) * errAB := mul_le_mul_of_nonneg_left hdiff_sum hr_pos.le
      linarith
    rw [hsplit, hA_eq]
    exact ⟨by linarith, by linarith⟩
  -- For any Group-B codeword `i` (`¬ i.1 < m`), row sum is in `[0, 2 r * (errAB + m^{-6})]`.
  have hrowB : ∀ i : Fin (m * m), ¬ i.1 < m →
      ∑ j : Fin (m * m),
        (hammingDist (auxLabel1 r (e i)) (auxLabel1 r (e j)) : ℝ) * pep (auxCode1 r hr) i j s ≤
        2 * (r : ℝ) * (errAB + (m : ℝ) ^ (-6 : ℝ)) := by
    intro i hiB
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i), hammingDist_self, Nat.cast_zero,
      zero_mul, zero_add]
    calc ∑ j ∈ Finset.univ.erase i,
          (hammingDist (auxLabel1 r (e i)) (auxLabel1 r (e j)) : ℝ) * pep (auxCode1 r hr) i j s
        ≤ ∑ j ∈ Finset.univ.erase i, (2 * (r : ℝ)) * pep (auxCode1 r hr) i j s := by
          refine Finset.sum_le_sum fun j _ => ?_
          have hd : (hammingDist (auxLabel1 r (e i)) (auxLabel1 r (e j)) : ℝ) ≤ 2 * (r : ℝ) := by
            have h1 : (hammingDist (auxLabel1 r (e i)) (auxLabel1 r (e j)) : ℝ) ≤ ((r + r : ℕ) : ℝ) :=
              Nat.cast_le.mpr (hammingDist_le _ _)
            push_cast at h1; linarith
          exact mul_le_mul_of_nonneg_right hd (pep_nonneg _ i j s)
      _ = (2 * (r : ℝ)) * ∑ j ∈ Finset.univ.erase i, pep (auxCode1 r hr) i j s := (Finset.mul_sum _ _ _).symm
      _ = (2 * (r : ℝ)) * serOf (auxCode1 r hr) i s := by rw [← serOf_eq_sum_pep _ i hs0]
      _ ≤ (2 * (r : ℝ)) * (errAB + (m : ℝ) ^ (-6 : ℝ)) := by
          have hB := serOf_auxCode1_B_le hr hiB hs
          rw [← hm_cast] at hB
          exact mul_le_mul_of_nonneg_left hB (by positivity)
  -- Reindex `avgBER (auxCode1Pow r hr)` via `e` and combine Group A + Group B sums.
  unfold avgBER
  have hreindex_sum :
      ∑ i : Fin (2 ^ (r + r)), ∑ j : Fin (2 ^ (r + r)),
        (hammingDist (auxLabel1 r i) (auxLabel1 r j) : ℝ) * pep (auxCode1Pow r hr) i j s =
      ∑ i : Fin (m * m), ∑ j : Fin (m * m),
        (hammingDist (auxLabel1 r (e i)) (auxLabel1 r (e j)) : ℝ) * pep (auxCode1 r hr) i j s := by
    rw [← e.sum_comp]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← e.sum_comp]
    refine Finset.sum_congr rfl fun j _ => ?_
    congr 1
    unfold auxCode1Pow e finCastEquiv
    simp only [Equiv.coe_fn_mk]
    rw [pep_reindexCode]
    simp
  rw [hreindex_sum]
  have hsplit_all :
      ∑ i : Fin (m * m), ∑ j : Fin (m * m),
        (hammingDist (auxLabel1 r (e i)) (auxLabel1 r (e j)) : ℝ) * pep (auxCode1 r hr) i j s =
      (∑ b₁ : Fin m, ∑ j : Fin (m * m),
        (hammingDist (auxLabel1 r (e (finProdFinEquiv (z0, b₁)))) (auxLabel1 r (e j)) : ℝ) *
          pep (auxCode1 r hr) (finProdFinEquiv (z0, b₁)) j s) +
      (∑ i ∈ Finset.univ.filter (fun i : Fin (m * m) => ¬ i.1 < m), ∑ j : Fin (m * m),
        (hammingDist (auxLabel1 r (e i)) (auxLabel1 r (e j)) : ℝ) * pep (auxCode1 r hr) i j s) := by
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun i : Fin (m * m) => i.1 < m)]
    congr 1
    have hA_img : Finset.univ.filter (fun i : Fin (m * m) => i.1 < m) =
        Finset.univ.image (fun b₁ : Fin m => finProdFinEquiv (z0, b₁)) := by
      ext i
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
      constructor
      · intro hi; exact ⟨⟨i.1, hi⟩, by ext; simp [finProdFinEquiv, z0]⟩
      · rintro ⟨b₁, rfl⟩; rw [finProdFinEquiv_zero_val]; exact b₁.2
    rw [hA_img, Finset.sum_image (fun x _ y _ h => congrArg Prod.snd (finProdFinEquiv.injective h))]
  rw [hsplit_all]
  have hden_eq : ((2 ^ (r + r) : ℕ) : ℝ) * ((r + r : ℕ) : ℝ) = (m : ℝ) * (m : ℝ) * (2 * (r : ℝ)) := by
    rw [pow_add]
    push_cast
    rw [← hm_cast]
    ring
  have hden_pos : 0 < (m : ℝ) * (m : ℝ) * (2 * (r : ℝ)) := by positivity
  have hm1_ne : (m : ℝ) - 1 ≠ 0 := by
    have : (2 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm2
    linarith
  have hm_ge1 : (1 : ℝ) ≤ (m : ℝ) := Nat.one_le_cast.mpr hm0
  have herr_nn : 0 ≤ errAB := by positivity
  rw [hden_eq]
  constructor
  · have hA_low : (m : ℝ) * (((r : ℝ) * (m : ℝ) / (2 * ((m : ℝ) - 1))) * pGroupA r s - (r : ℝ) * errAB) ≤
        ∑ b₁ : Fin m, ∑ j : Fin (m * m),
          (hammingDist (auxLabel1 r (e (finProdFinEquiv (z0, b₁)))) (auxLabel1 r (e j)) : ℝ) *
            pep (auxCode1 r hr) (finProdFinEquiv (z0, b₁)) j s := by
      calc (m : ℝ) * _ = ∑ _b₁ : Fin m, _ := by simp [mul_sub]
        _ ≤ _ := Finset.sum_le_sum fun b₁ _ => (hrowA b₁).1
    have hB_nn : 0 ≤ ∑ i ∈ Finset.univ.filter (fun i : Fin (m * m) => ¬ i.1 < m),
        ∑ j : Fin (m * m),
          (hammingDist (auxLabel1 r (e i)) (auxLabel1 r (e j)) : ℝ) * pep (auxCode1 r hr) i j s :=
      Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ =>
        mul_nonneg (Nat.cast_nonneg _) (pep_nonneg _ i j s)
    have hmul := mul_le_mul_of_nonneg_left (le_add_of_le_of_nonneg hA_low hB_nn)
      (by positivity : (0 : ℝ) ≤ 1 / ((m : ℝ) * (m : ℝ) * (2 * (r : ℝ))))
    have hlhs : 1 / ((m : ℝ) * (m : ℝ) * (2 * (r : ℝ))) *
        ((m : ℝ) * (((r : ℝ) * (m : ℝ) / (2 * ((m : ℝ) - 1))) * pGroupA r s - (r : ℝ) * errAB)) =
        pGroupA r s / (4 * ((m : ℝ) - 1)) - errAB / (2 * (m : ℝ)) := by
      field_simp [hm_pos.ne', hr_pos.ne', hm1_ne] <;> ring
    have herr_div : errAB / (2 * (m : ℝ)) ≤ errAB :=
      div_le_self herr_nn (by linarith)
    linarith
  · have hA_high : ∑ b₁ : Fin m, ∑ j : Fin (m * m),
        (hammingDist (auxLabel1 r (e (finProdFinEquiv (z0, b₁)))) (auxLabel1 r (e j)) : ℝ) *
          pep (auxCode1 r hr) (finProdFinEquiv (z0, b₁)) j s ≤
        (m : ℝ) * (((r : ℝ) * (m : ℝ) / (2 * ((m : ℝ) - 1))) * pGroupA r s + 2 * (r : ℝ) * errAB) := by
      calc _ ≤ ∑ _b₁ : Fin m, _ := Finset.sum_le_sum fun b₁ _ => (hrowA b₁).2
        _ = (m : ℝ) * _ := by simp [mul_add]
    have hcardB_le : (Finset.univ.filter (fun i : Fin (m * m) => ¬ i.1 < m)).card ≤ m * m := by
      calc (Finset.univ.filter (fun i : Fin (m * m) => ¬ i.1 < m)).card
          ≤ (Finset.univ : Finset (Fin (m * m))).card := Finset.card_filter_le _ _
        _ = m * m := Finset.card_fin _
    have hB_high : ∑ i ∈ Finset.univ.filter (fun i : Fin (m * m) => ¬ i.1 < m),
        ∑ j : Fin (m * m),
          (hammingDist (auxLabel1 r (e i)) (auxLabel1 r (e j)) : ℝ) * pep (auxCode1 r hr) i j s ≤
        ((m : ℝ) * (m : ℝ)) * (2 * (r : ℝ) * (errAB + (m : ℝ) ^ (-6 : ℝ))) := by
      calc _ ≤ ∑ _i ∈ Finset.univ.filter (fun i : Fin (m * m) => ¬ i.1 < m),
              (2 * (r : ℝ) * (errAB + (m : ℝ) ^ (-6 : ℝ))) :=
            Finset.sum_le_sum fun i hi => hrowB i (Finset.mem_filter.mp hi).2
        _ = ((Finset.univ.filter (fun i : Fin (m * m) => ¬ i.1 < m)).card : ℝ) *
              (2 * (r : ℝ) * (errAB + (m : ℝ) ^ (-6 : ℝ))) := by rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ ((m : ℝ) * (m : ℝ)) * (2 * (r : ℝ) * (errAB + (m : ℝ) ^ (-6 : ℝ))) := by
            refine mul_le_mul_of_nonneg_right ?_ (by positivity)
            have hc : ((Finset.univ.filter (fun i : Fin (m * m) => ¬ i.1 < m)).card : ℝ) ≤
                ((m * m : ℕ) : ℝ) := Nat.cast_le.mpr hcardB_le
            push_cast at hc
            exact hc
    have hmul := mul_le_mul_of_nonneg_left (add_le_add hA_high hB_high)
      (by positivity : (0 : ℝ) ≤ 1 / ((m : ℝ) * (m : ℝ) * (2 * (r : ℝ))))
    have hrhs : 1 / ((m : ℝ) * (m : ℝ) * (2 * (r : ℝ))) *
        ((m : ℝ) * (((r : ℝ) * (m : ℝ) / (2 * ((m : ℝ) - 1))) * pGroupA r s + 2 * (r : ℝ) * errAB) +
          ((m : ℝ) * (m : ℝ)) * (2 * (r : ℝ) * (errAB + (m : ℝ) ^ (-6 : ℝ)))) =
        pGroupA r s / (4 * ((m : ℝ) - 1)) + errAB / (m : ℝ) + errAB + (m : ℝ) ^ (-6 : ℝ) := by
      field_simp [hm_pos.ne', hr_pos.ne', hm1_ne] <;> ring
    have herr_div : errAB / (m : ℝ) ≤ errAB := div_le_self herr_nn hm_ge1
    linarith

/-! ## Limits of `pGroupA r 3 → 1` and `pGroupA r 5 → 0` -/

lemma pGroupA_three_tendsto : Tendsto (fun r : ℕ => pGroupA r 3) atTop (𝓝 1) := by
  -- Show `1 - pGroupA r 3 ≤ Q(0.1 u) + exp(-(m - 1) Q(0.97 u)) → 0`.
  have hseq : Tendsto (fun r : ℕ => ((2 ^ r : ℕ) : ℝ)) atTop atTop := by
    have h1 : Tendsto (fun r : ℕ => (2 : ℝ) ^ r) atTop atTop :=
      tendsto_pow_atTop_atTop_of_one_lt (by norm_num)
    simpa [Nat.cast_pow] using h1
  have hbound : ∀ᶠ r in atTop,
      1 - ((2 ^ r : ℝ) ^ (-0.01 : ℝ) +
        Real.exp (-((2 ^ r : ℝ) - 1) * gaussTail ((97 / 100 : ℝ) * uParam (2 ^ r)))) ≤
      pGroupA r 3 := by
    filter_upwards [Filter.eventually_ge_atTop 6] with r hr
    let m := 2 ^ r
    have hm0 : 0 < m := pow_pos (by norm_num) r
    have hm2 : 2 ≤ m := le_trans (by norm_num) (Nat.pow_le_pow_right (by norm_num) hr)
    have hu_pos : 0 < uParam m := uParam_pos hm2
    let z0 : Fin m := ⟨0, hm0⟩
    have hz0_eq : z0 = (0 : Fin m) := rfl
    have hchar : {z : Fin (m * m + 1) → ℝ |
        scaleAdd (auxWord1 r (finProdFinEquiv (z0, z0))) z 3 ∈ aOnlyWin r z0} ⊆
        {z | (1 / 10 : ℝ) * uParam m < z ⟨0, Nat.zero_lt_succ _⟩} ∪
        {z | ∀ c : Fin m, c ≠ z0 → z ⟨c.1, lt_sq_succ_of_lt c.2⟩ ≤ (97 / 100 : ℝ) * uParam m} := by
      intro z hz
      by_cases h0 : (1 / 10 : ℝ) * uParam m < z ⟨0, Nat.zero_lt_succ _⟩
      · exact Or.inl h0
      · right
        intro c hcz0
        have hlt := (distSq_auxWord1_AA_lt_iff hr z0 z0 c hcz0 z (by norm_num)).mp (hz c hcz0)
        simp only [hcz0, ↓reduceIte] at hlt
        have hsqrt3 : Real.sqrt 3 / 2 < 87 / 100 := by
          have hsq : (Real.sqrt 3) ^ 2 = 3 := Real.sq_sqrt (by norm_num)
          nlinarith [Real.sqrt_nonneg 3]
        have hz0_le : z ⟨0, Nat.zero_lt_succ _⟩ ≤ (1 / 10 : ℝ) * uParam m := le_of_not_gt h0
        dsimp only [m] at *
        nlinarith
    have hcompl_eq : 1 - pGroupA r 3 =
        ((stdGauss (m * m + 1))
          {z | scaleAdd (auxWord1 r (finProdFinEquiv (z0, z0))) z 3 ∈ aOnlyWin r z0}).toReal := by
      unfold pGroupA
      have hmeas : MeasurableSet
          {z | scaleAdd (auxWord1 r (finProdFinEquiv (z0, z0))) z 3 ∈ aOnlyWin r z0} := by
        have heq : {z | scaleAdd (auxWord1 r (finProdFinEquiv (z0, z0))) z 3 ∈ aOnlyWin r z0} =
            ⋂ c ∈ (Finset.univ.erase z0 : Finset (Fin m)),
              {z | distSq (scaleAdd (auxWord1 r (finProdFinEquiv (z0, z0))) z 3)
                    (auxWord1 r (finProdFinEquiv (z0, z0))) <
                   distSq (scaleAdd (auxWord1 r (finProdFinEquiv (z0, z0))) z 3)
                    (auxWord1 r (finProdFinEquiv (z0, c)))} := by
          ext z; simp [aOnlyWin, Finset.mem_erase, hz0_eq, m]
        rw [heq]
        exact Finset.measurableSet_biInter _ fun c _ =>
          measurableSet_lt ((measurable_distSq_right _).comp (measurable_scaleAdd _ 3))
            ((measurable_distSq_right _).comp (measurable_scaleAdd _ 3))
      have hc : {z | scaleAdd (auxWord1 r (finProdFinEquiv (z0, z0))) z 3 ∉ aOnlyWin r z0} =
          {z | scaleAdd (auxWord1 r (finProdFinEquiv (z0, z0))) z 3 ∈ aOnlyWin r z0}ᶜ := rfl
      rw [hc, prob_compl_eq_one_sub hmeas,
        ENNReal.toReal_sub_of_le prob_le_one ENNReal.one_ne_top, ENNReal.toReal_one]
      ring
    have hmu := le_trans (measure_mono (μ := stdGauss (m * m + 1)) hchar)
      (measure_union_le (μ := stdGauss (m * m + 1)) _ _)
    have hto := ENNReal.toReal_mono
      (ENNReal.add_ne_top.mpr ⟨measure_ne_top _ _, measure_ne_top _ _⟩) hmu
    rw [ENNReal.toReal_add (measure_ne_top _ _) (measure_ne_top _ _)] at hto
    have hterm1 : ((stdGauss (m * m + 1)) {z | (1 / 10 : ℝ) * uParam m < z ⟨0, Nat.zero_lt_succ _⟩}).toReal ≤
        (m : ℝ) ^ (-0.01 : ℝ) := by
      have hpre : {z : Fin (m * m + 1) → ℝ | (1 / 10 : ℝ) * uParam m < z ⟨0, Nat.zero_lt_succ _⟩} =
          Function.eval ⟨0, Nat.zero_lt_succ _⟩ ⁻¹' Set.Ioi ((1 / 10 : ℝ) * uParam m) := rfl
      have hmp := measurePreserving_eval (fun _ : Fin (m * m + 1) => gaussianReal 0 1) ⟨0, Nat.zero_lt_succ _⟩
      rw [hpre, stdGauss, ← Measure.map_apply hmp.measurable measurableSet_Ioi, hmp.map_eq,
        ← gaussTail_eq_Ioi]
      have h := gaussTail_mul_uParam_le (by omega : 1 ≤ m) (by norm_num : (0 : ℝ) ≤ 1 / 10)
      change gaussTail ((1 / 10 : ℝ) * uParam m) ≤ _
      convert h using 2
      norm_num
    have hterm2 : ((stdGauss (m * m + 1))
        {z | ∀ c : Fin m, c ≠ z0 → z ⟨c.1, lt_sq_succ_of_lt c.2⟩ ≤ (97 / 100 : ℝ) * uParam m}).toReal ≤
        Real.exp (-((m : ℝ) - 1) * gaussTail ((97 / 100 : ℝ) * uParam m)) := by
      let idxSet : Finset (Fin (m * m + 1)) :=
        (Finset.univ.erase z0).image (fun c : Fin m => (⟨c.1, lt_sq_succ_of_lt c.2⟩ : Fin (m * m + 1)))
      have hcard_idx : idxSet.card = m - 1 := by
        rw [Finset.card_image_of_injective _ (fun a b h => Fin.ext (by simpa using congrArg Fin.val h)),
          Finset.card_erase_of_mem (Finset.mem_univ z0), Finset.card_fin]
      let box : (Fin (m * m + 1)) → Set ℝ := fun t =>
        if t ∈ idxSet then Set.Iic ((97 / 100 : ℝ) * uParam m) else Set.univ
      have hbox_eq : {z : Fin (m * m + 1) → ℝ |
          ∀ c : Fin m, c ≠ z0 → z ⟨c.1, lt_sq_succ_of_lt c.2⟩ ≤ (97 / 100 : ℝ) * uParam m} =
          Set.univ.pi box := by
        ext z
        simp only [Set.mem_setOf_eq, Set.mem_pi, Set.mem_univ, forall_true_left, box]
        constructor
        · intro hz t
          by_cases ht : t ∈ idxSet
          · simp only [ht, ↓reduceIte, Set.mem_Iic]
            obtain ⟨c, hc, rfl⟩ := Finset.mem_image.mp ht
            exact hz c (Finset.mem_erase.mp hc).1
          · simp [ht]
        · intro hz c hcz0
          have hmem : (⟨c.1, lt_sq_succ_of_lt c.2⟩ : Fin (m * m + 1)) ∈ idxSet :=
            Finset.mem_image.mpr ⟨c, Finset.mem_erase.mpr ⟨hcz0, Finset.mem_univ c⟩, rfl⟩
          have h := hz ⟨c.1, lt_sq_succ_of_lt c.2⟩
          simpa [hmem] using h
      rw [hbox_eq, stdGauss, Measure.pi_pi]
      have hprod : ∏ t : Fin (m * m + 1), (gaussianReal 0 1) (box t) =
          ((gaussianReal 0 1) (Set.Iic ((97 / 100 : ℝ) * uParam m))) ^ (m - 1) := by
        rw [← Finset.prod_filter_mul_prod_filter_not Finset.univ (fun t => t ∈ idxSet)]
        have h1 : ∏ t ∈ Finset.univ.filter (fun t => t ∈ idxSet), (gaussianReal 0 1) (box t) =
            ((gaussianReal 0 1) (Set.Iic ((97 / 100 : ℝ) * uParam m))) ^ (m - 1) := by
          have hcongr : ∀ t ∈ Finset.univ.filter (fun t => t ∈ idxSet),
              (gaussianReal 0 1) (box t) = (gaussianReal 0 1) (Set.Iic ((97 / 100 : ℝ) * uParam m)) := by
            intro t ht
            simp [box, (Finset.mem_filter.mp ht).2]
          rw [Finset.prod_congr rfl hcongr, Finset.prod_const]
          have hfilt : Finset.univ.filter (fun t => t ∈ idxSet) = idxSet := by ext t; simp
          rw [hfilt, hcard_idx]
        have h2 : ∏ t ∈ Finset.univ.filter (fun t => t ∉ idxSet), (gaussianReal 0 1) (box t) = 1 := by
          refine Finset.prod_eq_one fun t ht => ?_
          simp [box, (Finset.mem_filter.mp ht).2]
        rw [h1, h2, mul_one]
      rw [hprod, ENNReal.toReal_pow, gaussianReal_Iic_eq_one_sub_Ici]
      have hnn : 0 ≤ 1 - gaussTail ((97 / 100 : ℝ) * uParam m) :=
        sub_nonneg.mpr (gaussTail_le_one _)
      have h1 : 1 - gaussTail ((97 / 100 : ℝ) * uParam m) ≤
          Real.exp (-gaussTail ((97 / 100 : ℝ) * uParam m)) := by
        simpa [sub_eq_add_neg, add_comm] using Real.add_one_le_exp (-gaussTail ((97 / 100 : ℝ) * uParam m))
      calc (1 - gaussTail ((97 / 100 : ℝ) * uParam m)) ^ (m - 1)
          ≤ (Real.exp (-gaussTail ((97 / 100 : ℝ) * uParam m))) ^ (m - 1) :=
            pow_le_pow_left₀ hnn h1 (m - 1)
        _ = Real.exp (((m - 1 : ℕ) : ℝ) * (-gaussTail ((97 / 100 : ℝ) * uParam m))) :=
            (Real.exp_nat_mul _ (m - 1)).symm
        _ = Real.exp (-((m : ℝ) - 1) * gaussTail ((97 / 100 : ℝ) * uParam m)) := by
            rw [Nat.cast_sub (by omega : 1 ≤ m), Nat.cast_one]
            ring_nf
    have hm_cast : (m : ℝ) = (2 : ℝ) ^ r := by simp [m]
    rw [hm_cast] at hterm1 hterm2
    dsimp only [m] at hterm2
    linarith
  have h1_zero : Tendsto (fun r : ℕ => ((2 ^ r : ℕ) : ℝ) ^ (-0.01 : ℝ)) atTop (𝓝 0) :=
    (tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 0.01)).comp hseq
  have h2_zero : Tendsto (fun r : ℕ =>
      Real.exp (-(((2 ^ r : ℕ) : ℝ) - 1) * gaussTail ((97 / 100 : ℝ) * uParam (2 ^ r)))) atTop (𝓝 0) := by
    have hdiv_top := tendsto_sub_one_mul_gaussTail_uParam (c := 97 / 100) (by norm_num) (by norm_num) hseq
    have hmul_top : Tendsto (fun r : ℕ =>
        (((2 ^ r : ℕ) : ℝ) - 1) * gaussTail ((97 / 100 : ℝ) * uParam (2 ^ r))) atTop atTop := by
      have hev : ∀ᶠ r in atTop,
          (((2 ^ r : ℕ) : ℝ) - 1) * gaussTail ((97 / 100 : ℝ) * uParam (2 ^ r)) /
            Real.log ((2 ^ r : ℕ) : ℝ) ≤
          (((2 ^ r : ℕ) : ℝ) - 1) * gaussTail ((97 / 100 : ℝ) * uParam (2 ^ r)) := by
        filter_upwards [hseq.eventually (Filter.eventually_ge_atTop 4)] with r hr4
        have hlog1 : 1 ≤ Real.log ((2 ^ r : ℕ) : ℝ) := by
          have he : Real.exp 1 ≤ ((2 ^ r : ℕ) : ℝ) := le_trans (le_trans (Real.exp_one_lt_d9).le (by norm_num)) hr4
          rw [← Real.log_exp 1]
          exact Real.log_le_log (Real.exp_pos 1) he
        exact div_le_self (mul_nonneg (by linarith) (gaussTail_nonneg _)) hlog1
      exact Filter.tendsto_atTop_mono' atTop hev hdiv_top
    have hneg_bot : Tendsto (fun r : ℕ =>
        -((((2 ^ r : ℕ) : ℝ) - 1) * gaussTail ((97 / 100 : ℝ) * uParam (2 ^ r)))) atTop atBot :=
      Filter.tendsto_neg_atTop_atBot.comp hmul_top
    have hrew : (fun r : ℕ =>
        Real.exp (-(((2 ^ r : ℕ) : ℝ) - 1) * gaussTail ((97 / 100 : ℝ) * uParam (2 ^ r)))) =
        fun r => Real.exp (-((((2 ^ r : ℕ) : ℝ) - 1) * gaussTail ((97 / 100 : ℝ) * uParam (2 ^ r)))) := by
      funext r; congr 1; ring
    rw [hrew]
    exact Real.tendsto_exp_atBot.comp hneg_bot
  have hlow_tend : Tendsto (fun r : ℕ =>
      1 - (((2 ^ r : ℕ) : ℝ) ^ (-0.01 : ℝ) +
        Real.exp (-(((2 ^ r : ℕ) : ℝ) - 1) * gaussTail ((97 / 100 : ℝ) * uParam (2 ^ r))))) atTop (𝓝 1) := by
    have := (tendsto_const_nhds (x := (1 : ℝ))).sub (h1_zero.add h2_zero)
    simpa using this
  have hlow_tend' : Tendsto (fun r : ℕ =>
      1 - ((2 ^ r : ℝ) ^ (-0.01 : ℝ) +
        Real.exp (-((2 ^ r : ℝ) - 1) * gaussTail ((97 / 100 : ℝ) * uParam (2 ^ r))))) atTop (𝓝 1) := by
    simpa [Nat.cast_pow] using hlow_tend
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' hlow_tend' tendsto_const_nhds hbound
    (Filter.Eventually.of_forall fun r => pGroupA_le_one r 3)

lemma pGroupA_five_tendsto : Tendsto (fun r : ℕ => pGroupA r 5) atTop (𝓝 0) := by
  have hseq : Tendsto (fun r : ℕ => ((2 ^ r : ℕ) : ℝ)) atTop atTop := by
    have h1 : Tendsto (fun r : ℕ => (2 : ℝ) ^ r) atTop atTop :=
      tendsto_pow_atTop_atTop_of_one_lt (by norm_num)
    simpa [Nat.cast_pow] using h1
  have hbound : ∀ᶠ r in atTop,
      pGroupA r 5 ≤ ((2 ^ r : ℕ) : ℝ) ^ (-0.01 : ℝ) + ((2 ^ r : ℕ) : ℝ) ^ (-0.0201 : ℝ) := by
    filter_upwards [Filter.eventually_ge_atTop 6] with r hr
    let m := 2 ^ r
    have hm0 : 0 < m := pow_pos (by norm_num) r
    have hm2 : 2 ≤ m := le_trans (by norm_num) (Nat.pow_le_pow_right (by norm_num) hr)
    have hu_pos : 0 < uParam m := uParam_pos hm2
    let z0 : Fin m := ⟨0, hm0⟩
    have hsub : {z : Fin (m * m + 1) → ℝ |
        scaleAdd (auxWord1 r (finProdFinEquiv (z0, z0))) z 5 ∉ aOnlyWin r z0} ⊆
        {z | z ⟨0, Nat.zero_lt_succ _⟩ < -(1 / 10 : ℝ) * uParam m} ∪
        ⋃ c ∈ (Finset.univ.erase z0 : Finset (Fin m)),
          {z | (101 / 100 : ℝ) * uParam m < z ⟨c.1, lt_sq_succ_of_lt c.2⟩} := by
      intro z hz
      by_cases h0 : z ⟨0, Nat.zero_lt_succ _⟩ < -(1 / 10 : ℝ) * uParam m
      · exact Or.inl h0
      · right
        simp only [aOnlyWin, Set.mem_ofPred_eq, not_forall] at hz
        obtain ⟨c, hcz0, hnotlt⟩ := hz
        have hiff := distSq_auxWord1_AA_lt_iff hr z0 z0 c hcz0 z (s := 5) (by norm_num)
        simp only [hcz0, ↓reduceIte] at hiff
        rw [show (0 : Fin (2 ^ r)) = z0 from Fin.ext rfl] at hnotlt
        have hge : z ⟨0, Nat.zero_lt_succ _⟩ + (Real.sqrt 5 / 2) * uParam m ≤ z ⟨c.1, lt_sq_succ_of_lt c.2⟩ := by
          dsimp only [m]
          linarith [not_lt.mp (fun h => hnotlt (hiff.mpr h))]
        have hsqrt5 : (111 / 100 : ℝ) < Real.sqrt 5 / 2 := by
          have hsq : (Real.sqrt 5) ^ 2 = 5 := Real.sq_sqrt (by norm_num)
          nlinarith [Real.sqrt_nonneg 5]
        have hz0_ge : -(1 / 10 : ℝ) * uParam m ≤ z ⟨0, Nat.zero_lt_succ _⟩ := le_of_not_gt h0
        refine Set.mem_biUnion (Finset.mem_erase.mpr ⟨hcz0, Finset.mem_univ c⟩) ?_
        change (101 / 100 : ℝ) * uParam m < z ⟨c.1, lt_sq_succ_of_lt c.2⟩
        nlinarith
    have hmu := le_trans (measure_mono (μ := stdGauss (m * m + 1)) hsub)
      (le_trans (measure_union_le (μ := stdGauss (m * m + 1)) _ _)
        (add_le_add le_rfl (measure_biUnion_finset_le (μ := stdGauss (m * m + 1)) _ _)))
    have hto := ENNReal.toReal_mono
      (ENNReal.add_ne_top.mpr ⟨measure_ne_top _ _,
        ENNReal.sum_ne_top.mpr fun _ _ => measure_ne_top _ _⟩) hmu
    rw [ENNReal.toReal_add (measure_ne_top _ _) (ENNReal.sum_ne_top.mpr fun _ _ => measure_ne_top _ _),
      ENNReal.toReal_sum (fun _ _ => measure_ne_top _ _)] at hto
    have hterm1 : ((stdGauss (m * m + 1)) {z | z ⟨0, Nat.zero_lt_succ _⟩ < -(1 / 10 : ℝ) * uParam m}).toReal ≤
        (m : ℝ) ^ (-0.01 : ℝ) := by
      have hpre : {z : Fin (m * m + 1) → ℝ | z ⟨0, Nat.zero_lt_succ _⟩ < -(1 / 10 : ℝ) * uParam m} =
          Function.eval ⟨0, Nat.zero_lt_succ _⟩ ⁻¹' Set.Iio (-(1 / 10 : ℝ) * uParam m) := rfl
      have hmp := measurePreserving_eval (fun _ : Fin (m * m + 1) => gaussianReal 0 1) ⟨0, Nat.zero_lt_succ _⟩
      rw [hpre, stdGauss, ← Measure.map_apply hmp.measurable measurableSet_Iio, hmp.map_eq,
        gaussianReal_Iio_eq_Iic, show -(1 / 10 : ℝ) * uParam m = -((1 / 10 : ℝ) * uParam m) by ring,
        gaussianReal_Iic_neg_eq_Ici]
      have h := gaussTail_mul_uParam_le (by omega : 1 ≤ m) (by norm_num : (0 : ℝ) ≤ 1 / 10)
      change gaussTail ((1 / 10 : ℝ) * uParam m) ≤ _
      convert h using 2
      norm_num
    have hterm2 : ∑ c ∈ (Finset.univ.erase z0 : Finset (Fin m)),
        ((stdGauss (m * m + 1)) {z | (101 / 100 : ℝ) * uParam m < z ⟨c.1, lt_sq_succ_of_lt c.2⟩}).toReal ≤
        (m : ℝ) ^ (-0.0201 : ℝ) := by
      have heach : ∀ c ∈ (Finset.univ.erase z0 : Finset (Fin m)),
          ((stdGauss (m * m + 1)) {z | (101 / 100 : ℝ) * uParam m < z ⟨c.1, lt_sq_succ_of_lt c.2⟩}).toReal ≤
            (m : ℝ) ^ (-1.0201 : ℝ) := by
        intro c _
        have hpre : {z : Fin (m * m + 1) → ℝ | (101 / 100 : ℝ) * uParam m < z ⟨c.1, lt_sq_succ_of_lt c.2⟩} =
            Function.eval ⟨c.1, lt_sq_succ_of_lt c.2⟩ ⁻¹' Set.Ioi ((101 / 100 : ℝ) * uParam m) := rfl
        have hmp := measurePreserving_eval (fun _ : Fin (m * m + 1) => gaussianReal 0 1) ⟨c.1, lt_sq_succ_of_lt c.2⟩
        rw [hpre, stdGauss, ← Measure.map_apply hmp.measurable measurableSet_Ioi, hmp.map_eq,
          ← gaussTail_eq_Ioi]
        have h := gaussTail_mul_uParam_le (by omega : 1 ≤ m) (by norm_num : (0 : ℝ) ≤ 101 / 100)
        convert h using 2
        norm_num
      calc ∑ c ∈ (Finset.univ.erase z0 : Finset (Fin m)), _
          ≤ ∑ _c ∈ (Finset.univ.erase z0 : Finset (Fin m)), (m : ℝ) ^ (-1.0201 : ℝ) :=
            Finset.sum_le_sum heach
        _ = ((m - 1 : ℕ) : ℝ) * (m : ℝ) ^ (-1.0201 : ℝ) := by
            rw [Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ z0),
              Finset.card_fin, nsmul_eq_mul]
        _ ≤ (m : ℝ) * (m : ℝ) ^ (-1.0201 : ℝ) :=
            mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (Nat.sub_le m 1)) (by positivity)
        _ = (m : ℝ) ^ (-0.0201 : ℝ) := by
            have hmpos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm0
            rw [show (m : ℝ) * (m : ℝ) ^ (-1.0201 : ℝ) =
              (m : ℝ) ^ (1 : ℝ) * (m : ℝ) ^ (-1.0201 : ℝ) by rw [Real.rpow_one],
              ← Real.rpow_add hmpos]
            norm_num
    exact le_trans hto (add_le_add hterm1 hterm2)
  have h1_zero : Tendsto (fun r : ℕ => ((2 ^ r : ℕ) : ℝ) ^ (-0.01 : ℝ)) atTop (𝓝 0) :=
    (tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 0.01)).comp hseq
  have h2_zero : Tendsto (fun r : ℕ => ((2 ^ r : ℕ) : ℝ) ^ (-0.0201 : ℝ)) atTop (𝓝 0) :=
    (tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 0.0201)).comp hseq
  have hhigh : Tendsto (fun r : ℕ =>
      ((2 ^ r : ℕ) : ℝ) ^ (-0.01 : ℝ) + ((2 ^ r : ℕ) : ℝ) ^ (-0.0201 : ℝ)) atTop (𝓝 0) := by
    simpa using h1_zero.add h2_zero
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hhigh
    (Filter.Eventually.of_forall fun r => pGroupA_nonneg r 5) hbound

/-! ## Compared Theorem 5: Refutation of Average SER and BER Convexity -/

set_option maxHeartbeats 800000 in
/-- Construction 1 (Refutation of average SER and BER convexity under vanishing average
error): there exists a sequence of equal-energy binary-labeled codes with blocklength
`N n → ∞`, rates approaching `awgnCapacity 1 = 1/2` bits per use, and both `avgSER`
and `avgBER` vanishing at design SNR `s = 1`, such that for every code in the sequence
neither `avgSER` nor `avgBER` is convex on `[1, ∞)`. -/
theorem refutation_avg_ser_and_ber_convexity :
    ∃ (N B : ℕ → ℕ)
      (C : (n : ℕ) → EqualEnergyCode (N n) (2 ^ (B n)))
      (label : (n : ℕ) → Fin (2 ^ (B n)) ≃ (Fin (B n) → Bool)),
      (∀ n, 0 < N n) ∧
      (∀ n, 0 < B n) ∧
      Filter.Tendsto (fun n => (N n : ℝ)) Filter.atTop Filter.atTop ∧
      Filter.Tendsto (fun n => codeRate (N n) (2 ^ (B n))) Filter.atTop (nhds (awgnCapacity 1)) ∧
      Filter.Tendsto (fun n => avgSER (C n) 1) Filter.atTop (nhds 0) ∧
      Filter.Tendsto (fun n => avgBER (C n) (label n) 1) Filter.atTop (nhds 0) ∧
      (∀ n, ¬ ConvexOn ℝ (Set.Ici (1 : ℝ)) (avgSER (C n))) ∧
      (∀ n, ¬ ConvexOn ℝ (Set.Ici (1 : ℝ)) (avgBER (C n) (label n))) := by
  obtain ⟨L₀, hSph⟩ := spherical_capacity_code_exists
  -- Helper sequence `m r = 2^r`, `L r = m^3`, `D r = m^2 + 1`, `k r = ⌊L/2 - L^{7/8}⌋`.
  let m : ℕ → ℕ := fun r => 2 ^ r
  let L : ℕ → ℕ := fun r => (m r) ^ 3
  let D : ℕ → ℕ := fun r => m r * m r + 1
  let k : ℕ → ℕ := fun r => Nat.floor ((L r : ℝ) / 2 - (L r : ℝ) ^ ((7 : ℝ) / 8))
  have hm_top : Tendsto (fun r : ℕ => (m r : ℝ)) atTop atTop := by
    have h1 : Tendsto (fun r : ℕ => (2 : ℝ) ^ r) atTop atTop :=
      tendsto_pow_atTop_atTop_of_one_lt (by norm_num)
    simpa [m, Nat.cast_pow] using h1
  -- Pick `r₀` large enough that for all `r ≥ r₀`:
  -- (a) `6 ≤ r`, `L₀ ≤ L r`, `1 ≤ k r`,
  -- (b) `pGroupA r 3 > 4/5`, `pGroupA r 5 < 1/10`,
  -- (c) all auxiliary and first-factor error perturbations are `< 1/20`.
  have hev_L₀ : ∀ᶠ r in atTop, L₀ ≤ L r := by
    have hL_top : Tendsto (fun r : ℕ => (L r : ℝ)) atTop atTop := by
      have h3 := (tendsto_pow_atTop (by norm_num : 3 ≠ 0)).comp hm_top
      simpa [Function.comp_def, L, Nat.cast_pow] using h3
    filter_upwards [hL_top.eventually (Filter.eventually_ge_atTop (L₀ : ℝ))] with r hr
    exact_mod_cast hr
  have hev_k_pos : ∀ᶠ r in atTop, 1 ≤ k r := by
    filter_upwards [Filter.eventually_ge_atTop 14] with r hr
    have hm_ge : (2 ^ 14 : ℕ) ≤ m r := Nat.pow_le_pow_right (by norm_num) hr
    have hL_ge : (2 ^ 42 : ℕ) ≤ L r := by
      dsimp only [L]
      calc 2 ^ 42 = (2 ^ 14) ^ 3 := by norm_num
        _ ≤ (m r) ^ 3 := Nat.pow_le_pow_left hm_ge 3
    have hLpos : (0 : ℝ) < (L r : ℝ) := by positivity
    have hL_ge_r : (2 : ℝ) ^ (42 : ℝ) ≤ (L r : ℝ) := by exact_mod_cast hL_ge
    have hL18 : (2 : ℝ) ^ (42 / 8 : ℝ) ≤ (L r : ℝ) ^ ((1 : ℝ) / 8) := by
      have h1 : ((2 : ℝ) ^ (42 : ℝ)) ^ ((1 : ℝ) / 8) = (2 : ℝ) ^ (42 / 8 : ℝ) := by
        rw [← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
        norm_num
      rw [← h1]
      exact Real.rpow_le_rpow (by positivity) hL_ge_r (by norm_num)
    have h4 : (4 : ℝ) ≤ (L r : ℝ) ^ ((1 : ℝ) / 8) := by
      have h22 : (4 : ℝ) = (2 : ℝ) ^ (2 : ℝ) := by norm_num
      have hle : (2 : ℝ) ^ (2 : ℝ) ≤ (2 : ℝ) ^ (42 / 8 : ℝ) :=
        Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
      linarith
    have hL78_pos : (1 : ℝ) ≤ (L r : ℝ) ^ ((7 : ℝ) / 8) :=
      Real.one_le_rpow (by
        have : (1 : ℝ) ≤ (2 : ℝ) ^ (42 : ℝ) := by norm_num
        linarith) (by norm_num)
    have hprod : (L r : ℝ) = (L r : ℝ) ^ ((7 : ℝ) / 8) * (L r : ℝ) ^ ((1 : ℝ) / 8) := by
      rw [← Real.rpow_add hLpos]
      norm_num
    have hge1 : (1 : ℝ) ≤ (L r : ℝ) / 2 - (L r : ℝ) ^ ((7 : ℝ) / 8) := by nlinarith
    exact Nat.le_floor (by simpa using hge1)
  have hev_p3 : ∀ᶠ r in atTop, (4 / 5 : ℝ) < pGroupA r 3 :=
    pGroupA_three_tendsto.eventually (lt_mem_nhds (by norm_num))
  have hev_p5 : ∀ᶠ r in atTop, pGroupA r 5 < (1 / 10 : ℝ) :=
    pGroupA_five_tendsto.eventually (gt_mem_nhds (by norm_num))
  -- All scaled error terms tend to 0 as `r → ∞`.
  have herr_ser_tend : Tendsto (fun r : ℕ =>
      (m r : ℝ) * (Real.exp (-Real.sqrt (L r : ℝ) / 32) +
        2 * ((m r : ℝ) ^ 2) * Real.exp (-((m r : ℝ) ^ 2) / 8) + ((m r : ℝ)) ^ (-6 : ℝ)))
      atTop (𝓝 0) := by
    have h1 : Tendsto (fun r : ℕ => (m r : ℝ) * Real.exp (-Real.sqrt (L r : ℝ) / 32)) atTop (𝓝 0) := by
      have hdom : ∀ᶠ r in atTop,
          (m r : ℝ) * Real.exp (-Real.sqrt (L r : ℝ) / 32) ≤
            (m r : ℝ) * Real.exp (-(1 / 32 : ℝ) * (m r : ℝ)) := by
        filter_upwards [Filter.eventually_ge_atTop 2] with r hr
        have hm1 : (1 : ℝ) ≤ (m r : ℝ) := by
          have : 1 ≤ m r := Nat.one_le_pow r 2 (by norm_num)
          exact_mod_cast this
        have hsqrt_ge : (m r : ℝ) ≤ Real.sqrt (L r : ℝ) := by
          have hsq : (m r : ℝ) ^ 2 ≤ (L r : ℝ) := by
            dsimp only [L]
            push_cast
            nlinarith
          calc (m r : ℝ) = Real.sqrt ((m r : ℝ) ^ 2) := (Real.sqrt_sq (by positivity)).symm
            _ ≤ Real.sqrt (L r : ℝ) := Real.sqrt_le_sqrt hsq
        refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by positivity)
        linarith
      have ht := (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (1 : ℝ) (1 / 32 : ℝ) (by norm_num)).comp hm_top
      have ht' : Tendsto (fun r : ℕ => (m r : ℝ) * Real.exp (-(1 / 32 : ℝ) * (m r : ℝ))) atTop (𝓝 0) := by
        refine ht.congr' ?_
        filter_upwards [Filter.eventually_ge_atTop 1] with r _
        simp [Real.rpow_one]
      exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds ht'
        (Filter.Eventually.of_forall fun _ => by positivity) hdom
    have h2 : Tendsto (fun r : ℕ =>
        (m r : ℝ) * (2 * ((m r : ℝ) ^ 2) * Real.exp (-((m r : ℝ) ^ 2) / 8))) atTop (𝓝 0) := by
      have hdom : ∀ᶠ r in atTop,
          (m r : ℝ) * (2 * ((m r : ℝ) ^ 2) * Real.exp (-((m r : ℝ) ^ 2) / 8)) ≤
            2 * (((m r : ℝ) ^ (3 : ℝ)) * Real.exp (-(1 / 8 : ℝ) * (m r : ℝ))) := by
        filter_upwards [Filter.eventually_ge_atTop 2] with r _
        have hm1 : (1 : ℝ) ≤ (m r : ℝ) := by
          have : 1 ≤ m r := Nat.one_le_pow r 2 (by norm_num)
          exact_mod_cast this
        have hexp : Real.exp (-((m r : ℝ) ^ 2) / 8) ≤ Real.exp (-(1 / 8 : ℝ) * (m r : ℝ)) :=
          Real.exp_le_exp.mpr (by nlinarith)
        have hpow : (m r : ℝ) * (2 * (m r : ℝ) ^ 2) = 2 * (m r : ℝ) ^ (3 : ℝ) := by
          rw [show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
          ring
        calc (m r : ℝ) * (2 * ((m r : ℝ) ^ 2) * Real.exp (-((m r : ℝ) ^ 2) / 8))
            = (2 * (m r : ℝ) ^ (3 : ℝ)) * Real.exp (-((m r : ℝ) ^ 2) / 8) := by
              rw [← hpow]; ring
          _ ≤ (2 * (m r : ℝ) ^ (3 : ℝ)) * Real.exp (-(1 / 8 : ℝ) * (m r : ℝ)) :=
              mul_le_mul_of_nonneg_left hexp (by positivity)
          _ = 2 * (((m r : ℝ) ^ (3 : ℝ)) * Real.exp (-(1 / 8 : ℝ) * (m r : ℝ))) := by ring
      have ht := ((tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (3 : ℝ) (1 / 8 : ℝ)
        (by norm_num)).comp hm_top).const_mul 2
      rw [mul_zero] at ht
      exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds ht
        (Filter.Eventually.of_forall fun _ => by positivity) hdom
    have h3 : Tendsto (fun r : ℕ => (m r : ℝ) * ((m r : ℝ)) ^ (-6 : ℝ)) atTop (𝓝 0) := by
      have ht := (tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 5)).comp hm_top
      refine ht.congr' ?_
      filter_upwards [Filter.eventually_ge_atTop 1] with r _
      have hmpos : (0 : ℝ) < (m r : ℝ) := by positivity
      dsimp only [Function.comp_apply]
      rw [show (m r : ℝ) * (m r : ℝ) ^ (-6 : ℝ) =
        (m r : ℝ) ^ (1 : ℝ) * (m r : ℝ) ^ (-6 : ℝ) by rw [Real.rpow_one],
        ← Real.rpow_add hmpos]
      norm_num
    have hsum := (h1.add h2).add h3
    simp only [add_zero] at hsum
    refine hsum.congr fun r => by ring
  have herr_ber_tend : Tendsto (fun r : ℕ =>
      4 * ((m r : ℝ) - 1) * (((k r : ℝ) / (2 * (r : ℝ))) * Real.exp (-Real.sqrt (L r : ℝ) / 32) +
        3 * ((m r : ℝ) ^ 2) * Real.exp (-((m r : ℝ) ^ 2) / 8) + ((m r : ℝ)) ^ (-6 : ℝ)))
      atTop (𝓝 0) := by
    have h1 : Tendsto (fun r : ℕ =>
        4 * ((m r : ℝ) - 1) * (((k r : ℝ) / (2 * (r : ℝ))) * Real.exp (-Real.sqrt (L r : ℝ) / 32)))
        atTop (𝓝 0) := by
      have hdom : ∀ᶠ r in atTop,
          4 * ((m r : ℝ) - 1) * (((k r : ℝ) / (2 * (r : ℝ))) * Real.exp (-Real.sqrt (L r : ℝ) / 32)) ≤
            2 * (((m r : ℝ) ^ (4 : ℝ)) * Real.exp (-(1 / 32 : ℝ) * (m r : ℝ))) := by
        filter_upwards [Filter.eventually_ge_atTop 2] with r hr
        have hm1 : (1 : ℝ) ≤ (m r : ℝ) := by
          have : 1 ≤ m r := Nat.one_le_pow r 2 (by norm_num)
          exact_mod_cast this
        have hr1 : (1 : ℝ) ≤ (r : ℝ) := by exact_mod_cast (by omega : 1 ≤ r)
        have hk_le : (k r : ℝ) ≤ (L r : ℝ) := by
          by_cases h0 : (L r : ℝ) / 2 - (L r : ℝ) ^ ((7 : ℝ) / 8) ≤ 0
          · have hk0 : k r = 0 := Nat.floor_eq_zero.mpr (by linarith)
            rw [hk0, Nat.cast_zero]
            exact Nat.cast_nonneg _
          · have hfloor : (k r : ℝ) ≤ (L r : ℝ) / 2 - (L r : ℝ) ^ ((7 : ℝ) / 8) :=
              Nat.floor_le (le_of_not_ge h0)
            have hnn : 0 ≤ (L r : ℝ) ^ ((7 : ℝ) / 8) := Real.rpow_nonneg (by positivity) _
            linarith
        -- Wait: we can prove `(k r : ℝ) ≤ (L r : ℝ)` directly without sign check!
        have hk_le' : (k r : ℝ) ≤ (m r : ℝ) ^ 3 := by
          have : (L r : ℝ) = (m r : ℝ) ^ 3 := by dsimp only [L]; push_cast; rfl
          linarith
        have hsqrt_ge : (m r : ℝ) ≤ Real.sqrt (L r : ℝ) := by
          have hsq : (m r : ℝ) ^ 2 ≤ (L r : ℝ) := by dsimp only [L]; push_cast; nlinarith
          calc (m r : ℝ) = Real.sqrt ((m r : ℝ) ^ 2) := (Real.sqrt_sq (by positivity)).symm
            _ ≤ Real.sqrt (L r : ℝ) := Real.sqrt_le_sqrt hsq
        have hdiv_le : (k r : ℝ) / (2 * (r : ℝ)) ≤ (m r : ℝ) ^ 3 / 2 := by
          calc (k r : ℝ) / (2 * (r : ℝ))
              ≤ (m r : ℝ) ^ 3 / (2 * (r : ℝ)) := div_le_div_of_nonneg_right hk_le' (by positivity)
            _ ≤ (m r : ℝ) ^ 3 / 2 := div_le_div_of_nonneg_left (by positivity) (by norm_num) (by linarith)
        have hexp : Real.exp (-Real.sqrt (L r : ℝ) / 32) ≤ Real.exp (-(1 / 32 : ℝ) * (m r : ℝ)) :=
          Real.exp_le_exp.mpr (by linarith)
        have hpow4 : (m r : ℝ) ^ (4 : ℝ) = (m r : ℝ) * (m r : ℝ) ^ 3 := by
          rw [show (4 : ℝ) = ((4 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
          ring
        rw [hpow4]
        have hm1_le : (m r : ℝ) - 1 ≤ (m r : ℝ) := by linarith
        have h1' : 4 * ((m r : ℝ) - 1) * ((k r : ℝ) / (2 * (r : ℝ))) ≤ 2 * ((m r : ℝ) * (m r : ℝ) ^ 3) := by
          nlinarith [div_nonneg (Nat.cast_nonneg (k r)) (by positivity : (0 : ℝ) ≤ 2 * (r : ℝ))]
        calc 4 * ((m r : ℝ) - 1) * (((k r : ℝ) / (2 * (r : ℝ))) * Real.exp (-Real.sqrt (L r : ℝ) / 32))
            = (4 * ((m r : ℝ) - 1) * ((k r : ℝ) / (2 * (r : ℝ)))) * Real.exp (-Real.sqrt (L r : ℝ) / 32) := by ring
          _ ≤ (2 * ((m r : ℝ) * (m r : ℝ) ^ 3)) * Real.exp (-(1 / 32 : ℝ) * (m r : ℝ)) :=
              mul_le_mul h1' hexp (Real.exp_pos _).le (by positivity)
          _ = 2 * (((m r : ℝ) * (m r : ℝ) ^ 3) * Real.exp (-(1 / 32 : ℝ) * (m r : ℝ))) := by ring
      have ht := ((tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (4 : ℝ) (1 / 32 : ℝ)
        (by norm_num)).comp hm_top).const_mul 2
      rw [mul_zero] at ht
      exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds ht
        (by
          filter_upwards [Filter.eventually_ge_atTop 1] with r _
          have hm1 : (1 : ℝ) ≤ (m r : ℝ) := by
            have : 1 ≤ m r := Nat.one_le_pow r 2 (by norm_num)
            exact_mod_cast this
          have : 0 ≤ (m r : ℝ) - 1 := by linarith
          positivity) hdom
    have h2 : Tendsto (fun r : ℕ =>
        4 * ((m r : ℝ) - 1) * (3 * ((m r : ℝ) ^ 2) * Real.exp (-((m r : ℝ) ^ 2) / 8))) atTop (𝓝 0) := by
      have hdom : ∀ᶠ r in atTop,
          4 * ((m r : ℝ) - 1) * (3 * ((m r : ℝ) ^ 2) * Real.exp (-((m r : ℝ) ^ 2) / 8)) ≤
            12 * (((m r : ℝ) ^ (3 : ℝ)) * Real.exp (-(1 / 8 : ℝ) * (m r : ℝ))) := by
        filter_upwards [Filter.eventually_ge_atTop 1] with r _
        have hm1 : (1 : ℝ) ≤ (m r : ℝ) := by
          have : 1 ≤ m r := Nat.one_le_pow r 2 (by norm_num)
          exact_mod_cast this
        have hexp : Real.exp (-((m r : ℝ) ^ 2) / 8) ≤ Real.exp (-(1 / 8 : ℝ) * (m r : ℝ)) :=
          Real.exp_le_exp.mpr (by nlinarith)
        have hpow3 : (m r : ℝ) ^ (3 : ℝ) = (m r : ℝ) * (m r : ℝ) ^ 2 := by
          rw [show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
          ring
        rw [hpow3]
        have h1' : 4 * ((m r : ℝ) - 1) * (3 * (m r : ℝ) ^ 2) ≤ 12 * ((m r : ℝ) * (m r : ℝ) ^ 2) := by
          nlinarith
        calc 4 * ((m r : ℝ) - 1) * (3 * ((m r : ℝ) ^ 2) * Real.exp (-((m r : ℝ) ^ 2) / 8))
            = (4 * ((m r : ℝ) - 1) * (3 * (m r : ℝ) ^ 2)) * Real.exp (-((m r : ℝ) ^ 2) / 8) := by ring
          _ ≤ (12 * ((m r : ℝ) * (m r : ℝ) ^ 2)) * Real.exp (-(1 / 8 : ℝ) * (m r : ℝ)) :=
              mul_le_mul h1' hexp (Real.exp_pos _).le (by positivity)
          _ = 12 * (((m r : ℝ) * (m r : ℝ) ^ 2) * Real.exp (-(1 / 8 : ℝ) * (m r : ℝ))) := by ring
      have ht := ((tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (3 : ℝ) (1 / 8 : ℝ)
        (by norm_num)).comp hm_top).const_mul 12
      rw [mul_zero] at ht
      exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds ht
        (by
          filter_upwards [Filter.eventually_ge_atTop 1] with r _
          have hm1 : (1 : ℝ) ≤ (m r : ℝ) := by
            have : 1 ≤ m r := Nat.one_le_pow r 2 (by norm_num)
            exact_mod_cast this
          have : 0 ≤ (m r : ℝ) - 1 := by linarith
          positivity) hdom
    have h3 : Tendsto (fun r : ℕ =>
        4 * ((m r : ℝ) - 1) * ((m r : ℝ)) ^ (-6 : ℝ)) atTop (𝓝 0) := by
      have hdom : ∀ᶠ r in atTop,
          4 * ((m r : ℝ) - 1) * ((m r : ℝ)) ^ (-6 : ℝ) ≤ 4 * (m r : ℝ) ^ (-5 : ℝ) := by
        filter_upwards [Filter.eventually_ge_atTop 1] with r _
        have hmpos : (0 : ℝ) < (m r : ℝ) := by positivity
        have hmul : (m r : ℝ) * (m r : ℝ) ^ (-6 : ℝ) = (m r : ℝ) ^ (-5 : ℝ) := by
          rw [show (m r : ℝ) * (m r : ℝ) ^ (-6 : ℝ) =
            (m r : ℝ) ^ (1 : ℝ) * (m r : ℝ) ^ (-6 : ℝ) by rw [Real.rpow_one],
            ← Real.rpow_add hmpos]
          norm_num
        nlinarith [Real.rpow_nonneg hmpos.le (-6 : ℝ)]
      have ht := ((tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 5)).comp hm_top).const_mul 4
      rw [mul_zero] at ht
      exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds ht
        (by
          filter_upwards [Filter.eventually_ge_atTop 1] with r _
          have hm1 : (1 : ℝ) ≤ (m r : ℝ) := by
            have : 1 ≤ m r := Nat.one_le_pow r 2 (by norm_num)
            exact_mod_cast this
          have : 0 ≤ (m r : ℝ) - 1 := by linarith
          positivity) hdom
    have hsum := (h1.add h2).add h3
    simp only [add_zero] at hsum
    refine hsum.congr fun r => by ring
  have hev_all : ∀ᶠ r in atTop,
      6 ≤ r ∧ L₀ ≤ L r ∧ 1 ≤ k r ∧
      (4 / 5 : ℝ) < pGroupA r 3 ∧ pGroupA r 5 < (1 / 10 : ℝ) ∧
      (m r : ℝ) * (Real.exp (-Real.sqrt (L r : ℝ) / 32) +
        2 * ((m r : ℝ) ^ 2) * Real.exp (-((m r : ℝ) ^ 2) / 8) + ((m r : ℝ)) ^ (-6 : ℝ)) < 1 / 20 ∧
      4 * ((m r : ℝ) - 1) * (((k r : ℝ) / (2 * (r : ℝ))) * Real.exp (-Real.sqrt (L r : ℝ) / 32) +
        3 * ((m r : ℝ) ^ 2) * Real.exp (-((m r : ℝ) ^ 2) / 8) + ((m r : ℝ)) ^ (-6 : ℝ)) < 1 / 20 ∧
      Real.exp (-Real.sqrt (L r : ℝ) / 32) < 1 / 20 := by
    have hev_exp : ∀ᶠ r in atTop, Real.exp (-Real.sqrt (L r : ℝ) / 32) < 1 / 20 := by
      have h0 : Tendsto (fun r : ℕ => Real.exp (-Real.sqrt (L r : ℝ) / 32)) atTop (𝓝 0) := by
        have hsqrt_top : Tendsto (fun r : ℕ => Real.sqrt (L r : ℝ)) atTop atTop := by
          have hL_top : Tendsto (fun r : ℕ => (L r : ℝ)) atTop atTop := by
            have h3 := (tendsto_pow_atTop (by norm_num : 3 ≠ 0)).comp hm_top
            simpa [Function.comp_def, L, Nat.cast_pow] using h3
          exact Real.tendsto_sqrt_atTop.comp hL_top
        have hneg : Tendsto (fun r : ℕ => -Real.sqrt (L r : ℝ) / 32) atTop atBot :=
          (Filter.tendsto_neg_atTop_atBot.comp hsqrt_top).atBot_div_const (by norm_num : (0 : ℝ) < 32)
        exact Real.tendsto_exp_atBot.comp hneg
      exact h0.eventually (gt_mem_nhds (by norm_num))
    exact (Filter.eventually_ge_atTop 6).and (hev_L₀.and (hev_k_pos.and
      (hev_p3.and (hev_p5.and ((herr_ser_tend.eventually (gt_mem_nhds (by norm_num))).and
        ((herr_ber_tend.eventually (gt_mem_nhds (by norm_num))).and hev_exp))))))
  obtain ⟨r₀, hr₀⟩ := Filter.eventually_atTop.mp hev_all
  -- Define the sequence indexed by `n : ℕ` using `r = r₀ + n`.
  let seqR : ℕ → ℕ := fun n => r₀ + n
  have hseqR_top : Tendsto seqR atTop atTop :=
    Filter.tendsto_atTop_atTop.mpr fun b => ⟨b, fun n hn => by dsimp only [seqR]; omega⟩
  let Nseq : ℕ → ℕ := fun n => L (seqR n) + D (seqR n)
  let Bseq : ℕ → ℕ := fun n => k (seqR n) + (seqR n + seqR n)
  have hC1_ex : ∀ n : ℕ, ∃ C₁ : EqualEnergyCode (L (seqR n)) (2 ^ (k (seqR n))),
      ∀ s : ℝ, 1 ≤ s → ∀ i : Fin (2 ^ (k (seqR n))),
        serOf C₁ i s ≤ Real.exp (-Real.sqrt (L (seqR n) : ℝ) / 32) :=
    fun n => hSph (L (seqR n)) (hr₀ (seqR n) (Nat.le_add_right r₀ n)).2.1
  let C1 : (n : ℕ) → EqualEnergyCode (L (seqR n)) (2 ^ (k (seqR n))) :=
    fun n => Classical.choose (hC1_ex n)
  have hC1 : ∀ n : ℕ, ∀ s : ℝ, 1 ≤ s → ∀ i : Fin (2 ^ (k (seqR n))),
      serOf (C1 n) i s ≤ Real.exp (-Real.sqrt (L (seqR n) : ℝ) / 32) :=
    fun n => Classical.choose_spec (hC1_ex n)
  let C2 : (n : ℕ) → EqualEnergyCode (D (seqR n)) (2 ^ (seqR n + seqR n)) :=
    fun n => auxCode1Pow (seqR n) (hr₀ (seqR n) (Nat.le_add_right r₀ n)).1
  let Cseq : (n : ℕ) → EqualEnergyCode (Nseq n) (2 ^ (Bseq n)) :=
    fun n => prodCodePow (C1 n) (C2 n)
  let Lseq : (n : ℕ) → Fin (2 ^ (Bseq n)) ≃ (Fin (Bseq n) → Bool) :=
    fun n => prodLabel (bitEquiv (k (seqR n))) (auxLabel1 (seqR n))
  refine ⟨Nseq, Bseq, Cseq, Lseq, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro n; dsimp only [Nseq, D]; omega
  · intro n
    have hk1 := (hr₀ (seqR n) (Nat.le_add_right r₀ n)).2.2.1
    dsimp only [Bseq]; omega
  · -- `Nseq n → ∞`.
    have hL_top : Tendsto (fun n : ℕ => (L (seqR n) : ℝ)) atTop atTop := by
      have h3 := (tendsto_pow_atTop (by norm_num : 3 ≠ 0)).comp (hm_top.comp hseqR_top)
      simpa [Function.comp_def, L, seqR, Nat.cast_pow] using h3
    refine Filter.tendsto_atTop_mono (fun n => ?_) hL_top
    dsimp only [Nseq]; push_cast; linarith [Nat.cast_nonneg (α := ℝ) (D (seqR n))]
  · -- `codeRate (Nseq n) (2 ^ Bseq n) → awgnCapacity 1 = 1/2`.
    have hawgn : awgnCapacity 1 = 1 / 2 := by
      unfold awgnCapacity
      norm_num
    rw [hawgn]
    have hrate_eq : ∀ n : ℕ, codeRate (Nseq n) (2 ^ (Bseq n)) = (Bseq n : ℝ) / (Nseq n : ℝ) := by
      intro n
      unfold codeRate
      rw [Nat.cast_pow, Nat.cast_ofNat, Real.log_pow]
      have hlog2 : Real.log 2 ≠ 0 := (Real.log_pos (by norm_num)).ne'
      field_simp [hlog2]
    simp_rw [hrate_eq]
    have hshift : Tendsto (fun n : ℕ => (m (seqR n) : ℝ)) atTop atTop :=
      hm_top.comp hseqR_top
    have hL_top : Tendsto (fun n : ℕ => (L (seqR n) : ℝ)) atTop atTop := by
      have h3 := (tendsto_pow_atTop (by norm_num : 3 ≠ 0)).comp hshift
      simpa [Function.comp_def, L, Nat.cast_pow] using h3
    -- Show `|Bseq n / Nseq n - 1/2| ≤ 4 / (m (seqR n)) ^ (3/8) → 0`.
    have hdom_zero : Tendsto (fun n : ℕ =>
        |(Bseq n : ℝ) / (Nseq n : ℝ) - 1 / 2|) atTop (𝓝 0) := by
      have hbound : ∀ᶠ n in atTop,
          |(Bseq n : ℝ) / (Nseq n : ℝ) - 1 / 2| ≤
            (L (seqR n) : ℝ) ^ (-(1 : ℝ) / 8) + 2 / (m (seqR n) : ℝ) := by
        filter_upwards [Filter.eventually_ge_atTop 0] with n _
        let r := seqR n
        have hr6 : 6 ≤ r := (hr₀ r (Nat.le_add_right r₀ n)).1
        have hm64 : (64 : ℝ) ≤ (m r : ℝ) := by
          have : 64 ≤ m r := le_trans (by norm_num) (Nat.pow_le_pow_right (by norm_num) hr6)
          exact_mod_cast this
        have hLpos : (0 : ℝ) < (L r : ℝ) := by positivity
        have hNpos : (0 : ℝ) < (Nseq n : ℝ) := by dsimp only [Nseq, D]; positivity
        have hL_le_N : (L r : ℝ) ≤ (Nseq n : ℝ) := by dsimp only [Nseq]; push_cast; linarith
        have hN_eq : (Nseq n : ℝ) = (L r : ℝ) + (D r : ℝ) := by dsimp only [Nseq]; push_cast; rfl
        have hk_hi : (k r : ℝ) ≤ (L r : ℝ) / 2 - (L r : ℝ) ^ ((7 : ℝ) / 8) := by
          refine Nat.floor_le ?_
          have h1 : 1 ≤ k r := (hr₀ r (Nat.le_add_right r₀ n)).2.2.1
          by_contra hneg
          have h0 : k r = 0 := Nat.floor_eq_zero.mpr (by linarith)
          omega
        have hk_lo : (L r : ℝ) / 2 - (L r : ℝ) ^ ((7 : ℝ) / 8) - 1 ≤ (k r : ℝ) := by
          have := Nat.lt_floor_add_one ((L r : ℝ) / 2 - (L r : ℝ) ^ ((7 : ℝ) / 8))
          linarith
        have hD_le : (D r : ℝ) ≤ 2 * (m r : ℝ) ^ 2 := by
          dsimp only [D]; push_cast; nlinarith
        have h2r_le : (2 * (r : ℝ)) ≤ (m r : ℝ) := by
          have h : 2 * r ≤ 2 ^ r := by
            clear * -
            induction r with
            | zero => norm_num
            | succ d ih =>
              rcases d with _ | _ | d
              · norm_num
              · norm_num
              · have : 2 * (d + 2) ≤ 2 ^ (d + 2) := ih
                rw [pow_succ]; omega
          exact_mod_cast h
        have hB_eq : (Bseq n : ℝ) = (k r : ℝ) + 2 * (r : ℝ) := by
          dsimp only [Bseq]; push_cast; ring
        have hdiff_eq : (Bseq n : ℝ) / (Nseq n : ℝ) - 1 / 2 =
            (2 * (k r : ℝ) + 4 * (r : ℝ) - (L r : ℝ) - (D r : ℝ)) / (2 * (Nseq n : ℝ)) := by
          rw [hB_eq, hN_eq]
          field_simp [hNpos.ne'] <;> ring
        rw [hdiff_eq, abs_div, abs_of_pos (by positivity : (0 : ℝ) < 2 * (Nseq n : ℝ))]
        have hnum_abs : |2 * (k r : ℝ) + 4 * (r : ℝ) - (L r : ℝ) - (D r : ℝ)| ≤
            2 * (L r : ℝ) ^ ((7 : ℝ) / 8) + 4 * (m r : ℝ) ^ 2 := by
          have hL78_nn : 0 ≤ (L r : ℝ) ^ ((7 : ℝ) / 8) := by positivity
          have hD_nn : 0 ≤ (D r : ℝ) := by positivity
          rw [abs_le]
          constructor <;> nlinarith
        have hstep1 : |2 * (k r : ℝ) + 4 * (r : ℝ) - (L r : ℝ) - (D r : ℝ)| / (2 * (Nseq n : ℝ)) ≤
            (2 * (L r : ℝ) ^ ((7 : ℝ) / 8) + 4 * (m r : ℝ) ^ 2) / (2 * (L r : ℝ)) := by
          calc _ ≤ (2 * (L r : ℝ) ^ ((7 : ℝ) / 8) + 4 * (m r : ℝ) ^ 2) / (2 * (Nseq n : ℝ)) :=
                div_le_div_of_nonneg_right hnum_abs (by positivity)
            _ ≤ (2 * (L r : ℝ) ^ ((7 : ℝ) / 8) + 4 * (m r : ℝ) ^ 2) / (2 * (L r : ℝ)) :=
                div_le_div_of_nonneg_left (by positivity) (by positivity) (by linarith)
        have hrhs_eq : (2 * (L r : ℝ) ^ ((7 : ℝ) / 8) + 4 * (m r : ℝ) ^ 2) / (2 * (L r : ℝ)) =
            (L r : ℝ) ^ (-(1 : ℝ) / 8) + 2 / (m r : ℝ) := by
          have hL_eq : (L r : ℝ) = (m r : ℝ) ^ 3 := by dsimp only [L]; push_cast; rfl
          have hrpow : (L r : ℝ) ^ ((7 : ℝ) / 8) / (L r : ℝ) = (L r : ℝ) ^ (-(1 : ℝ) / 8) := by
            rw [show (L r : ℝ) ^ ((7 : ℝ) / 8) / (L r : ℝ) =
              (L r : ℝ) ^ ((7 : ℝ) / 8) / (L r : ℝ) ^ (1 : ℝ) by rw [Real.rpow_one],
              ← Real.rpow_sub hLpos]
            norm_num
          rw [add_div, mul_div_mul_left _ _ (by norm_num : (2 : ℝ) ≠ 0), hrpow]
          congr 1
          rw [hL_eq]
          have hmne : (m r : ℝ) ≠ 0 := by positivity
          field_simp [hmne] <;> ring
        linarith
      have ht1 : Tendsto (fun n : ℕ => (L (seqR n) : ℝ) ^ (-(1 : ℝ) / 8)) atTop (𝓝 0) :=
        ((tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1 / 8)).comp hL_top).congr fun n => by
          simp only [Function.comp_def]
          congr 1
          norm_num
      have ht2 : Tendsto (fun n : ℕ => 2 / (m (seqR n) : ℝ)) atTop (𝓝 0) :=
        tendsto_const_nhds.div_atTop hshift
      have hsum := ht1.add ht2
      rw [add_zero] at hsum
      exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hsum
        (Filter.Eventually.of_forall fun _ => abs_nonneg _) hbound
    rw [tendsto_iff_norm_sub_tendsto_zero]
    simpa [Real.norm_eq_abs] using hdom_zero
  · -- `avgSER (Cseq n) 1 → 0`.
    have hbound : ∀ n : ℕ,
        avgSER (Cseq n) 1 ≤
          Real.exp (-Real.sqrt (L (seqR n) : ℝ) / 32) +
            1 / (m (seqR n) : ℝ) +
            2 * ((m (seqR n) : ℝ) ^ 2) * Real.exp (-((m (seqR n) : ℝ) ^ 2) / 8) +
            ((m (seqR n) : ℝ)) ^ (-6 : ℝ) := by
      intro n
      let r := seqR n
      have hr6 : 6 ≤ r := (hr₀ r (Nat.le_add_right r₀ n)).1
      have hprod := (avgSER_prodCode_bounds (pow_pos (by norm_num) (k r)) (pow_pos (by norm_num) (r + r))
        (C1 n) (C2 n) (hC1 n 1 le_rfl)).2
      have hCseq : avgSER (Cseq n) 1 = avgSER (prodCode (C1 n) (C2 n)) 1 :=
        avgSER_reindexCode _ _ 1
      have hC2_eq : avgSER (C2 n) 1 = avgSER (auxCode1 r hr6) 1 :=
        avgSER_reindexCode _ _ 1
      have haux := (avgSER_auxCode1_bounds hr6 le_rfl).2
      have hm_cast : (m r : ℝ) = (2 : ℝ) ^ r := by simp [m]
      rw [← hm_cast] at haux
      have hp1 : pGroupA r 1 / (m r : ℝ) ≤ 1 / (m r : ℝ) :=
        div_le_div_of_nonneg_right (pGroupA_le_one r 1) (by positivity)
      linarith
    have hshift : Tendsto (fun n : ℕ => (m (seqR n) : ℝ)) atTop atTop :=
      hm_top.comp hseqR_top
    have hupper_tend : Tendsto (fun n : ℕ =>
        Real.exp (-Real.sqrt (L (seqR n) : ℝ) / 32) +
          1 / (m (seqR n) : ℝ) +
          2 * ((m (seqR n) : ℝ) ^ 2) * Real.exp (-((m (seqR n) : ℝ) ^ 2) / 8) +
          ((m (seqR n) : ℝ)) ^ (-6 : ℝ)) atTop (𝓝 0) := by
      have h1 : Tendsto (fun n : ℕ => 1 / (m (seqR n) : ℝ)) atTop (𝓝 0) :=
        tendsto_const_nhds.div_atTop hshift
      have h2 : Tendsto (fun n : ℕ =>
          Real.exp (-Real.sqrt (L (seqR n) : ℝ) / 32) +
            2 * ((m (seqR n) : ℝ) ^ 2) * Real.exp (-((m (seqR n) : ℝ) ^ 2) / 8) +
            ((m (seqR n) : ℝ)) ^ (-6 : ℝ)) atTop (𝓝 0) := by
        have hcomp := herr_ser_tend.comp hseqR_top
        refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hcomp
          (Filter.Eventually.of_forall fun _ => by positivity) ?_
        filter_upwards [Filter.eventually_ge_atTop 0] with n _
        have hm1 : (1 : ℝ) ≤ (m (seqR n) : ℝ) := by
          have : 1 ≤ m (seqR n) := Nat.one_le_pow _ 2 (by norm_num)
          exact_mod_cast this
        have hnn : 0 ≤ Real.exp (-Real.sqrt (L (seqR n) : ℝ) / 32) +
            2 * ((m (seqR n) : ℝ) ^ 2) * Real.exp (-((m (seqR n) : ℝ) ^ 2) / 8) +
            ((m (seqR n) : ℝ)) ^ (-6 : ℝ) := by positivity
        dsimp only [Function.comp_def]
        nlinarith
      have hsum := h1.add h2
      rw [add_zero] at hsum
      exact hsum.congr fun n => by ring
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hupper_tend
      (Filter.Eventually.of_forall fun n => by
        unfold avgSER
        exact mul_nonneg (by positivity) (Finset.sum_nonneg fun i _ => serOf_nonneg _ i 1))
      (Filter.Eventually.of_forall hbound)
  · -- `avgBER (Cseq n) (Lseq n) 1 → 0`.
    have hbound : ∀ n : ℕ, avgBER (Cseq n) (Lseq n) 1 ≤ avgSER (Cseq n) 1 := by
      intro n
      have hgen : ∀ i : Fin (2 ^ (Bseq n)),
          ∑ j : Fin (2 ^ (Bseq n)),
            (hammingDist (Lseq n i) (Lseq n j) : ℝ) * pep (Cseq n) i j 1 ≤
            (Bseq n : ℝ) * serOf (Cseq n) i 1 := by
        intro i
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i), hammingDist_self, Nat.cast_zero,
          zero_mul, zero_add]
        calc ∑ j ∈ Finset.univ.erase i, (hammingDist (Lseq n i) (Lseq n j) : ℝ) * pep (Cseq n) i j 1
            ≤ ∑ j ∈ Finset.univ.erase i, (Bseq n : ℝ) * pep (Cseq n) i j 1 :=
              Finset.sum_le_sum fun j _ =>
                mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (hammingDist_le _ _)) (pep_nonneg _ i j 1)
          _ = (Bseq n : ℝ) * serOf (Cseq n) i 1 := by
              rw [← Finset.mul_sum, ← serOf_eq_sum_pep _ i (by norm_num)]
      have htot := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) => hgen i
      rw [← Finset.mul_sum] at htot
      unfold avgBER avgSER
      have hBpos : (0 : ℝ) < (Bseq n : ℝ) := by
        have hk1 : 1 ≤ k (seqR n) := (hr₀ (seqR n) (Nat.le_add_right r₀ n)).2.2.1
        dsimp only [Bseq]; positivity
      have hMpos : (0 : ℝ) < ((2 ^ (Bseq n) : ℕ) : ℝ) := by positivity
      have hmul := mul_le_mul_of_nonneg_left htot
        (by positivity : (0 : ℝ) ≤ 1 / (((2 ^ (Bseq n) : ℕ) : ℝ) * (Bseq n : ℝ)))
      have hrhs : 1 / (((2 ^ (Bseq n) : ℕ) : ℝ) * (Bseq n : ℝ)) *
          ((Bseq n : ℝ) * ∑ i : Fin (2 ^ (Bseq n)), serOf (Cseq n) i 1) =
          1 / ((2 ^ (Bseq n) : ℕ) : ℝ) * ∑ i : Fin (2 ^ (Bseq n)), serOf (Cseq n) i 1 := by
        field_simp [hBpos.ne', hMpos.ne']
      linarith
    -- Re-use `avgSER (Cseq n) 1 → 0` via squeeze!
    have hser0 : Tendsto (fun n => avgSER (Cseq n) 1) atTop (𝓝 0) := by
      have hshift : Tendsto (fun n : ℕ => (m (seqR n) : ℝ)) atTop atTop :=
        hm_top.comp hseqR_top
      have hupper_tend : Tendsto (fun n : ℕ =>
          Real.exp (-Real.sqrt (L (seqR n) : ℝ) / 32) +
            1 / (m (seqR n) : ℝ) +
            2 * ((m (seqR n) : ℝ) ^ 2) * Real.exp (-((m (seqR n) : ℝ) ^ 2) / 8) +
            ((m (seqR n) : ℝ)) ^ (-6 : ℝ)) atTop (𝓝 0) := by
        have h1 : Tendsto (fun n : ℕ => 1 / (m (seqR n) : ℝ)) atTop (𝓝 0) :=
          tendsto_const_nhds.div_atTop hshift
        have h2 : Tendsto (fun n : ℕ =>
            Real.exp (-Real.sqrt (L (seqR n) : ℝ) / 32) +
              2 * ((m (seqR n) : ℝ) ^ 2) * Real.exp (-((m (seqR n) : ℝ) ^ 2) / 8) +
              ((m (seqR n) : ℝ)) ^ (-6 : ℝ)) atTop (𝓝 0) := by
          have hcomp := herr_ser_tend.comp hseqR_top
          refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hcomp
            (Filter.Eventually.of_forall fun _ => by positivity) ?_
          filter_upwards [Filter.eventually_ge_atTop 0] with n _
          have hm1 : (1 : ℝ) ≤ (m (seqR n) : ℝ) := by
            have : 1 ≤ m (seqR n) := Nat.one_le_pow _ 2 (by norm_num)
            exact_mod_cast this
          have hnn : 0 ≤ Real.exp (-Real.sqrt (L (seqR n) : ℝ) / 32) +
              2 * ((m (seqR n) : ℝ) ^ 2) * Real.exp (-((m (seqR n) : ℝ) ^ 2) / 8) +
              ((m (seqR n) : ℝ)) ^ (-6 : ℝ) := by positivity
          dsimp only [Function.comp_def]
          nlinarith
        have hsum := h1.add h2
        rw [add_zero] at hsum
        exact hsum.congr fun n => by ring
      exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hupper_tend
        (Filter.Eventually.of_forall fun n => by
          unfold avgSER
          exact mul_nonneg (by positivity) (Finset.sum_nonneg fun i _ => serOf_nonneg _ i 1))
        (Filter.Eventually.of_forall fun n => by
          let r := seqR n
          have hr6 : 6 ≤ r := (hr₀ r (Nat.le_add_right r₀ n)).1
          have hprod := (avgSER_prodCode_bounds (pow_pos (by norm_num) (k r)) (pow_pos (by norm_num) (r + r))
            (C1 n) (C2 n) (hC1 n 1 le_rfl)).2
          have hCseq : avgSER (Cseq n) 1 = avgSER (prodCode (C1 n) (C2 n)) 1 :=
            avgSER_reindexCode _ _ 1
          have hC2_eq : avgSER (C2 n) 1 = avgSER (auxCode1 r hr6) 1 :=
            avgSER_reindexCode _ _ 1
          have haux := (avgSER_auxCode1_bounds hr6 le_rfl).2
          have hm_cast : (m r : ℝ) = (2 : ℝ) ^ r := by simp [m]
          rw [← hm_cast] at haux
          have hp1 : pGroupA r 1 / (m r : ℝ) ≤ 1 / (m r : ℝ) :=
            div_le_div_of_nonneg_right (pGroupA_le_one r 1) (by positivity)
          linarith)
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hser0
      (Filter.Eventually.of_forall fun n => avgBER_nonneg _ _ 1)
      (Filter.Eventually.of_forall hbound)
  · -- Midpoint convexity violation for `avgSER (Cseq n)` at `s = 1, 3, 5`.
    intro n hconv
    let r := seqR n
    obtain ⟨hr6, _, _, hp3, hp5, hser_err, _, hexp_small⟩ := hr₀ r (Nat.le_add_right r₀ n)
    have hmid := hconv.2 (by norm_num : (1 : ℝ) ∈ Set.Ici (1 : ℝ))
      (by norm_num : (5 : ℝ) ∈ Set.Ici (1 : ℝ)) (by norm_num : (0 : ℝ) ≤ 1 / 2)
      (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
    simp only [smul_eq_mul] at hmid
    have harg : (1 / 2 : ℝ) * 1 + (1 / 2 : ℝ) * 5 = 3 := by norm_num
    rw [harg] at hmid
    let eps1 := Real.exp (-Real.sqrt (L r : ℝ) / 32)
    let errAB := ((m r : ℝ) ^ 2) * Real.exp (-((m r : ℝ) ^ 2) / 8)
    have hm_pos : (0 : ℝ) < (m r : ℝ) := by positivity
    -- Bound `m * avgSER (Cseq n)` at `s = 1, 3, 5`.
    have hSER_hi : ∀ s : ℝ, 1 ≤ s →
        (m r : ℝ) * avgSER (Cseq n) s ≤ pGroupA r s + 1 / 20 := by
      intro s hs
      have h1 : avgSER (Cseq n) s = avgSER (prodCode (C1 n) (C2 n)) s := avgSER_reindexCode _ _ s
      have h2 := (avgSER_prodCode_bounds (pow_pos (by norm_num) (k r)) (pow_pos (by norm_num) (r + r))
        (C1 n) (C2 n) (hC1 n s hs)).2
      have h3 : avgSER (C2 n) s = avgSER (auxCode1 r hr6) s := avgSER_reindexCode _ _ s
      have h4 := (avgSER_auxCode1_bounds hr6 hs).2
      have hm_cast : (m r : ℝ) = (2 : ℝ) ^ r := by simp [m]
      rw [← hm_cast] at h4
      have hcomb : avgSER (Cseq n) s ≤
          pGroupA r s / (m r : ℝ) + (eps1 + 2 * errAB + (m r : ℝ) ^ (-6 : ℝ)) := by linarith
      have hmul := mul_le_mul_of_nonneg_left hcomb hm_pos.le
      have hcancel : (m r : ℝ) * (pGroupA r s / (m r : ℝ) + (eps1 + 2 * errAB + (m r : ℝ) ^ (-6 : ℝ))) =
          pGroupA r s + (m r : ℝ) * (eps1 + 2 * errAB + (m r : ℝ) ^ (-6 : ℝ)) := by
        field_simp [hm_pos.ne']
      linarith
    have hSER_lo3 : (1 - 1 / 20 : ℝ) * (4 / 5 : ℝ) < (m r : ℝ) * avgSER (Cseq n) 3 := by
      have h1 : avgSER (Cseq n) 3 = avgSER (prodCode (C1 n) (C2 n)) 3 := avgSER_reindexCode _ _ 3
      have h2 := (avgSER_prodCode_bounds (pow_pos (by norm_num) (k r)) (pow_pos (by norm_num) (r + r))
        (C1 n) (C2 n) (hC1 n 3 (by norm_num))).1
      have h3 : avgSER (C2 n) 3 = avgSER (auxCode1 r hr6) 3 := avgSER_reindexCode _ _ 3
      have h4 := (avgSER_auxCode1_bounds hr6 (s := 3) (by norm_num)).1
      have hm_cast : (m r : ℝ) = (2 : ℝ) ^ r := by simp [m]
      rw [← hm_cast] at h4
      have h5 : (1 - eps1) * (pGroupA r 3 / (m r : ℝ)) ≤ avgSER (Cseq n) 3 := by
        have hnn : 0 ≤ 1 - eps1 := by linarith
        calc (1 - eps1) * (pGroupA r 3 / (m r : ℝ))
            ≤ (1 - eps1) * avgSER (auxCode1 r hr6) 3 := mul_le_mul_of_nonneg_left h4 hnn
          _ = (1 - eps1) * avgSER (C2 n) 3 := by rw [h3]
          _ ≤ avgSER (Cseq n) 3 := by linarith
      have hmul := mul_le_mul_of_nonneg_left h5 hm_pos.le
      have hcancel : (m r : ℝ) * ((1 - eps1) * (pGroupA r 3 / (m r : ℝ))) = (1 - eps1) * pGroupA r 3 := by
        field_simp [hm_pos.ne']
      rw [hcancel] at hmul
      nlinarith
    have h1 := hSER_hi 1 le_rfl
    have h5 := hSER_hi 5 (by norm_num)
    have h1' : (m r : ℝ) * avgSER (Cseq n) 1 ≤ 1 + 1 / 20 := by linarith [pGroupA_le_one r 1]
    have h5' : (m r : ℝ) * avgSER (Cseq n) 5 < 1 / 10 + 1 / 20 := by linarith
    have hmid_mul := mul_le_mul_of_nonneg_left hmid hm_pos.le
    linarith
  · -- Midpoint convexity violation for `avgBER (Cseq n) (Lseq n)` at `s = 1, 3, 5`.
    intro n hconv
    let r := seqR n
    obtain ⟨hr6, _, hk1, hp3, hp5, _, hber_err, _⟩ := hr₀ r (Nat.le_add_right r₀ n)
    have hmid := hconv.2 (by norm_num : (1 : ℝ) ∈ Set.Ici (1 : ℝ))
      (by norm_num : (5 : ℝ) ∈ Set.Ici (1 : ℝ)) (by norm_num : (0 : ℝ) ≤ 1 / 2)
      (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
    simp only [smul_eq_mul] at hmid
    have harg : (1 / 2 : ℝ) * 1 + (1 / 2 : ℝ) * 5 = 3 := by norm_num
    rw [harg] at hmid
    let eps1 := Real.exp (-Real.sqrt (L r : ℝ) / 32)
    let errAB := ((m r : ℝ) ^ 2) * Real.exp (-((m r : ℝ) ^ 2) / 8)
    have hm2 : (2 : ℝ) ≤ (m r : ℝ) := by
      have : 2 ≤ m r := le_trans (by norm_num) (Nat.pow_le_pow_right (by norm_num) hr6)
      exact_mod_cast this
    have hm1_pos : (0 : ℝ) < (m r : ℝ) - 1 := by linarith
    have hr_pos : (0 : ℝ) < (r : ℝ) := by positivity
    have hB_pos : (0 : ℝ) < ((k r + (r + r) : ℕ) : ℝ) := by positivity
    let scale : ℝ := 4 * ((m r : ℝ) - 1) * (((k r + (r + r) : ℕ) : ℝ) / (2 * (r : ℝ)))
    have hscale_pos : 0 < scale := by positivity
    have hBER_bounds : ∀ s : ℝ, 1 ≤ s →
        pGroupA r s - 1 / 20 < scale * avgBER (Cseq n) (Lseq n) s ∧
          scale * avgBER (Cseq n) (Lseq n) s < pGroupA r s + 1 / 20 := by
      intro s hs
      have hprod := avgBER_prodCodePow (by omega : 0 < k r) (by omega : 0 < r + r)
        (C1 n) (C2 n) (bitEquiv (k r)) (auxLabel1 r) (by linarith : (0 : ℝ) < s)
      have h1_nn : 0 ≤ avgBER (C1 n) (bitEquiv (k r)) s := avgBER_nonneg _ _ s
      have h1_hi : avgBER (C1 n) (bitEquiv (k r)) s ≤ eps1 :=
        avgBER_le_maxSER (pow_pos (by norm_num) (k r)) (by omega) (C1 n) _ (by linarith) (hC1 n s hs)
      have h2 : pGroupA r s / (4 * ((m r : ℝ) - 1)) - errAB ≤ avgBER (C2 n) (auxLabel1 r) s ∧
          avgBER (C2 n) (auxLabel1 r) s ≤
            pGroupA r s / (4 * ((m r : ℝ) - 1)) + 3 * errAB + (m r : ℝ) ^ (-6 : ℝ) :=
        avgBER_auxCode1Pow_bounds hr6 hs
      have hscale_eq : scale * avgBER (Cseq n) (Lseq n) s =
          4 * ((m r : ℝ) - 1) * (((k r : ℝ) / (2 * (r : ℝ))) * avgBER (C1 n) (bitEquiv (k r)) s +
            avgBER (C2 n) (auxLabel1 r) s) := by
        change scale * avgBER (prodCodePow (C1 n) (C2 n)) (prodLabel (bitEquiv (k r)) (auxLabel1 r)) s = _
        rw [hprod]
        dsimp only [scale]
        have hrr : ((r + r : ℕ) : ℝ) = 2 * (r : ℝ) := by push_cast; ring
        rw [hrr]
        field_simp [hr_pos.ne', hB_pos.ne']
      rw [hscale_eq]
      have hlo : pGroupA r s - 4 * ((m r : ℝ) - 1) * errAB ≤
          4 * ((m r : ℝ) - 1) * (((k r : ℝ) / (2 * (r : ℝ))) * avgBER (C1 n) (bitEquiv (k r)) s +
            avgBER (C2 n) (auxLabel1 r) s) := by
        have hstep : pGroupA r s / (4 * ((m r : ℝ) - 1)) - errAB ≤
            ((k r : ℝ) / (2 * (r : ℝ))) * avgBER (C1 n) (bitEquiv (k r)) s +
              avgBER (C2 n) (auxLabel1 r) s := by
          have hnn : 0 ≤ ((k r : ℝ) / (2 * (r : ℝ))) * avgBER (C1 n) (bitEquiv (k r)) s :=
            mul_nonneg (by positivity) h1_nn
          linarith [h2.1]
        have hmul := mul_le_mul_of_nonneg_left hstep (by positivity : (0 : ℝ) ≤ 4 * ((m r : ℝ) - 1))
        have hcancel : 4 * ((m r : ℝ) - 1) * (pGroupA r s / (4 * ((m r : ℝ) - 1)) - errAB) =
            pGroupA r s - 4 * ((m r : ℝ) - 1) * errAB := by
          field_simp [hm1_pos.ne']
        linarith
      have hhi : 4 * ((m r : ℝ) - 1) * (((k r : ℝ) / (2 * (r : ℝ))) * avgBER (C1 n) (bitEquiv (k r)) s +
            avgBER (C2 n) (auxLabel1 r) s) ≤
          pGroupA r s + 4 * ((m r : ℝ) - 1) * (((k r : ℝ) / (2 * (r : ℝ))) * eps1 +
            3 * errAB + (m r : ℝ) ^ (-6 : ℝ)) := by
        have hstep : ((k r : ℝ) / (2 * (r : ℝ))) * avgBER (C1 n) (bitEquiv (k r)) s +
            avgBER (C2 n) (auxLabel1 r) s ≤
            pGroupA r s / (4 * ((m r : ℝ) - 1)) +
              (((k r : ℝ) / (2 * (r : ℝ))) * eps1 + 3 * errAB + (m r : ℝ) ^ (-6 : ℝ)) := by
          have h1' : ((k r : ℝ) / (2 * (r : ℝ))) * avgBER (C1 n) (bitEquiv (k r)) s ≤
              ((k r : ℝ) / (2 * (r : ℝ))) * eps1 :=
            mul_le_mul_of_nonneg_left h1_hi (by positivity)
          linarith [h2.2]
        have hmul := mul_le_mul_of_nonneg_left hstep (by positivity : (0 : ℝ) ≤ 4 * ((m r : ℝ) - 1))
        have hcancel : 4 * ((m r : ℝ) - 1) * (pGroupA r s / (4 * ((m r : ℝ) - 1)) +
            (((k r : ℝ) / (2 * (r : ℝ))) * eps1 + 3 * errAB + (m r : ℝ) ^ (-6 : ℝ))) =
            pGroupA r s + 4 * ((m r : ℝ) - 1) * (((k r : ℝ) / (2 * (r : ℝ))) * eps1 +
              3 * errAB + (m r : ℝ) ^ (-6 : ℝ)) := by
          field_simp [hm1_pos.ne']
        linarith
      have herr_lo : 4 * ((m r : ℝ) - 1) * errAB < 1 / 20 := by
        have h1 : errAB ≤ ((k r : ℝ) / (2 * (r : ℝ))) * eps1 + 3 * errAB + (m r : ℝ) ^ (-6 : ℝ) := by
          have : 0 ≤ ((k r : ℝ) / (2 * (r : ℝ))) * eps1 := by positivity
          have : 0 ≤ errAB := by positivity
          have : 0 ≤ (m r : ℝ) ^ (-6 : ℝ) := by positivity
          linarith
        have h2' := mul_le_mul_of_nonneg_left h1 (by positivity : (0 : ℝ) ≤ 4 * ((m r : ℝ) - 1))
        linarith
      exact ⟨by linarith, by linarith⟩
    have h1 := (hBER_bounds 1 le_rfl).2
    have h3 := (hBER_bounds 3 (by norm_num)).1
    have h5 := (hBER_bounds 5 (by norm_num)).2
    have h1' : scale * avgBER (Cseq n) (Lseq n) 1 < 1 + 1 / 20 := by
      linarith [pGroupA_le_one r 1]
    have hmid_mul := mul_le_mul_of_nonneg_left hmid hscale_pos.le
    linarith

end ErrorProbConvexity
