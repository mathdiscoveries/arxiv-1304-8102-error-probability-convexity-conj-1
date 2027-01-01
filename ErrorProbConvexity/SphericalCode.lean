/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import ErrorProbConvexity.GaussianTools

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Data.Finset.Sort
import Mathlib.MeasureTheory.Integral.Lebesgue.Map
import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.SplitIfs

/-!
# Existence of Capacity-Achieving Spherical Codes via Random Coding & Expurgation

Non-axiomatic pure-kernel proof of `spherical_capacity_code_exists`:
for all `L ≥ 2^40` and `k = ⌊L / 2 - L^{7/8}⌋`, sampling `2^{k+1}` i.i.d. isotropic
Gaussian vectors in `ℝ^L`, projecting deterministically to the sphere of squared
radius `L`, applying the Gaussian/chi-squared good-noise bounds together with the
spherical-cap tail bound `stdGauss_spherical_cap_bound`, choosing a realization whose
mean error at `s = 1` is at most `exp(-√L / 32) / 2`, and keeping `2^k` indices whose
error there is at most `exp(-√L / 32)` yields an `EqualEnergyCode L (2^k)` with maximal
symbol error probability at most `exp(-√L / 32)` uniformly for all `s ≥ 1`.
-/

@[expose] public section

namespace ErrorProbConvexity

open scoped BigOperators ENNReal NNReal
open MeasureTheory ProbabilityTheory

/-! ## Deterministic Normalization onto the Sphere of Squared Radius `L` -/

/-- Project `g : Fin L → ℝ` onto the sphere of squared norm `L`, falling back to
`√L • e₀` on the null event `g = 0` so every realization has exact squared norm `L`. -/
noncomputable def normToSphere (L : ℕ) (hL : 0 < L) (g : Fin L → ℝ) : Fin L → ℝ :=
  if normSq g = 0 then
    fun i => if i = ⟨0, hL⟩ then Real.sqrt (L : ℝ) else 0
  else
    fun i => Real.sqrt (L : ℝ) * g i / Real.sqrt (normSq g)

lemma normSq_normToSphere (L : ℕ) (hL : 0 < L) (g : Fin L → ℝ) :
    normSq (normToSphere L hL g) = (L : ℝ) := by
  unfold normToSphere
  split_ifs with h0
  · unfold normSq
    rw [Finset.sum_eq_single ⟨0, hL⟩]
    · simp [Real.sq_sqrt (Nat.cast_nonneg L)]
    · intro b _ hb
      simp [hb]
    · intro h
      exact absurd (Finset.mem_univ _) h
  · have hpos : 0 < normSq g := lt_of_le_of_ne (normSq_nonneg g) (Ne.symm h0)
    have hsq_g : Real.sqrt (normSq g) ^ 2 = normSq g := Real.sq_sqrt hpos.le
    have hsq_L : Real.sqrt (L : ℝ) ^ 2 = (L : ℝ) := Real.sq_sqrt (Nat.cast_nonneg L)
    change ∑ i : Fin L, (Real.sqrt (L : ℝ) * g i / Real.sqrt (normSq g)) ^ 2 = (L : ℝ)
    have hterm : ∀ i : Fin L, (Real.sqrt (L : ℝ) * g i / Real.sqrt (normSq g)) ^ 2 =
        ((L : ℝ) / normSq g) * (g i) ^ 2 := by
      intro i
      rw [div_pow, mul_pow, hsq_L, hsq_g]
      ring
    simp_rw [hterm]
    rw [← Finset.mul_sum]
    change ((L : ℝ) / normSq g) * normSq g = (L : ℝ)
    exact div_mul_cancel₀ _ h0

lemma measurable_normToSphere (L : ℕ) (hL : 0 < L) :
    Measurable (normToSphere L hL) := by
  unfold normToSphere
  refine Measurable.ite (measurableSet_eq_fun (measurable_normSq L) measurable_const)
    measurable_const ?_
  refine measurable_pi_iff.mpr fun i => ?_
  exact (measurable_const.mul (measurable_pi_apply i)).div
    (Real.continuous_sqrt.measurable.comp (measurable_normSq L))

lemma stdGauss_normSq_eq_zero_null {L : ℕ} (hL : 0 < L) :
    (stdGauss L) {g | normSq g = 0} = 0 := by
  have hsub : {g : Fin L → ℝ | normSq g = 0} ⊆ {g : Fin L → ℝ | g ⟨0, hL⟩ = 0} := by
    intro g hg
    have hg0 : g = 0 := (normSq_eq_zero_iff g).mp hg
    simp [hg0]
  refine measure_mono_null hsub ?_
  have hpre : {g : Fin L → ℝ | g ⟨0, hL⟩ = 0} =
      (Function.eval (⟨0, hL⟩ : Fin L) : (Fin L → ℝ) → ℝ) ⁻¹' ({0} : Set ℝ) := rfl
  have hmp := measurePreserving_eval (fun _ : Fin L => gaussianReal 0 1) ⟨0, hL⟩
  rw [hpre, stdGauss, ← Measure.map_apply hmp.measurable (measurableSet_singleton (0 : ℝ)), hmp.map_eq]
  haveI : NullSingletonClass (gaussianReal 0 1) := nullSingletonClass_gaussianReal one_ne_zero
  exact measure_singleton 0

/-! ## Random Codebook Law and Good-Noise / Competitor Decomposition -/

/-- Product probability measure of `M` i.i.d. standard Gaussian vectors in `ℝ^L`. -/
noncomputable def codeLaw (L M : ℕ) : Measure (Fin M → (Fin L → ℝ)) :=
  Measure.pi (fun _ : Fin M => stdGauss L)

instance instIsProbabilityMeasureCodeLaw (L M : ℕ) : IsProbabilityMeasure (codeLaw L M) := by
  unfold codeLaw
  infer_instance

/-- Raw (not-yet-verified-injective) spherical codebook induced by `G`. -/
noncomputable def rawCode (L M : ℕ) (hL : 0 < L) (G : Fin M → (Fin L → ℝ)) :
    Fin M → (Fin L → ℝ) :=
  fun a => normToSphere L hL (G a)

/-- Raw decoding error event at design SNR `s = 1` for codeword `a`. -/
def rawErr {L M : ℕ} (X : Fin M → (Fin L → ℝ)) (a : Fin M) (z : Fin L → ℝ) : Prop :=
  ∃ b : Fin M, b ≠ a ∧ distSq (X a + z) (X b) ≤ distSq (X a + z) (X a)

/-- Raw error probability (in `ℝ≥0∞`) at design SNR `s = 1` for codeword `a`. -/
noncomputable def rawErrProb {L M : ℕ} (X : Fin M → (Fin L → ℝ)) (a : Fin M) : ℝ≥0∞ :=
  (stdGauss L) {z | rawErr X a z}

/-- Good-noise event relative to a sphere codeword `x` of squared norm `L`:
`|⟨x / √L, z⟩| ≤ L^{1/4}` and `‖z‖² ≤ L + L^{3/4}`. -/
def goodNoise (L : ℕ) (x z : Fin L → ℝ) : Prop :=
  |dot (fun i => x i / Real.sqrt (L : ℝ)) z| ≤ (L : ℝ) ^ ((1 : ℝ) / 4) ∧
    normSq z ≤ (L : ℝ) + (L : ℝ) ^ ((3 : ℝ) / 4)

lemma measurableSet_goodNoise_uncurry (L : ℕ) :
    MeasurableSet {p : (Fin L → ℝ) × (Fin L → ℝ) | goodNoise L p.1 p.2} := by
  have hdot : Measurable (fun p : (Fin L → ℝ) × (Fin L → ℝ) =>
      dot (fun i => p.1 i / Real.sqrt (L : ℝ)) p.2) := by
    unfold dot
    refine Finset.measurable_sum Finset.univ fun i _ => ?_
    exact (((measurable_pi_apply i).comp measurable_fst).div_const _).mul
      ((measurable_pi_apply i).comp measurable_snd)
  have h1 : MeasurableSet {p : (Fin L → ℝ) × (Fin L → ℝ) |
      |dot (fun i => p.1 i / Real.sqrt (L : ℝ)) p.2| ≤ (L : ℝ) ^ ((1 : ℝ) / 4)} :=
    measurableSet_le (continuous_abs.measurable.comp hdot) measurable_const
  have h2 : MeasurableSet {p : (Fin L → ℝ) × (Fin L → ℝ) |
      normSq p.2 ≤ (L : ℝ) + (L : ℝ) ^ ((3 : ℝ) / 4)} :=
    measurableSet_le ((measurable_normSq L).comp measurable_snd) measurable_const
  exact h1.inter h2

lemma stdGauss_not_goodNoise_le {L : ℕ} (hL : 1 ≤ L) {x : Fin L → ℝ} (hx : normSq x = (L : ℝ)) :
    (stdGauss L) {z | ¬ goodNoise L x z} ≤
      ENNReal.ofReal (2 * Real.exp (-Real.sqrt (L : ℝ) / 2) +
        Real.exp (-(3 / 32 : ℝ) * Real.sqrt (L : ℝ))) := by
  have hLpos : (0 : ℝ) < (L : ℝ) := Nat.cast_pos.mpr hL
  let v : Fin L → ℝ := fun i => x i / Real.sqrt (L : ℝ)
  have hv_norm : normSq v = 1 := by
    unfold normSq v
    have hsqL : Real.sqrt (L : ℝ) ^ 2 = (L : ℝ) := Real.sq_sqrt hLpos.le
    have hterm : ∀ i : Fin L, (x i / Real.sqrt (L : ℝ)) ^ 2 = (x i) ^ 2 / (L : ℝ) := by
      intro i
      rw [div_pow, hsqL]
    simp_rw [hterm, ← Finset.sum_div]
    change normSq x / (L : ℝ) = 1
    rw [hx, div_self hLpos.ne']
  have hv_ne : v ≠ 0 := by
    intro h0
    have : normSq v = 0 := (normSq_eq_zero_iff v).mpr h0
    linarith
  have hsub : {z : Fin L → ℝ | ¬ goodNoise L x z} ⊆
      {z | (L : ℝ) ^ ((1 : ℝ) / 4) < |dot v z|} ∪
      {z | (L : ℝ) + (L : ℝ) ^ ((3 : ℝ) / 4) < normSq z} := by
    intro z hz
    by_cases h1 : |dot v z| ≤ (L : ℝ) ^ ((1 : ℝ) / 4)
    · right
      by_contra hle
      exact hz ⟨h1, le_of_not_gt hle⟩
    · left
      exact lt_of_not_ge h1
  have hmu := le_trans (measure_mono (μ := stdGauss L) hsub) (measure_union_le (μ := stdGauss L) _ _)
  have h1_real : ((stdGauss L) {z | (L : ℝ) ^ ((1 : ℝ) / 4) < |dot v z|}).toReal ≤
      2 * Real.exp (-Real.sqrt (L : ℝ) / 2) := by
    have hpow_nn : 0 ≤ (L : ℝ) ^ ((1 : ℝ) / 4) := Real.rpow_nonneg hLpos.le _
    have hstep := stdGauss_abs_dot_gt hv_ne hpow_nn
    rw [hv_norm, Real.sqrt_one, div_one] at hstep
    have htail := gaussTail_le_exp hpow_nn
    have hsq : ((L : ℝ) ^ ((1 : ℝ) / 4)) ^ 2 = Real.sqrt (L : ℝ) := by
      rw [← Real.rpow_natCast ((L : ℝ) ^ ((1 : ℝ) / 4)) 2, ← Real.rpow_mul hLpos.le,
        Real.sqrt_eq_rpow]
      norm_num
    rw [hsq] at htail
    linarith
  have h2_real := stdGauss_normSq_tail hL
  have hsum_real : ((stdGauss L) {z | ¬ goodNoise L x z}).toReal ≤
      2 * Real.exp (-Real.sqrt (L : ℝ) / 2) +
        Real.exp (-(3 / 32 : ℝ) * Real.sqrt (L : ℝ)) := by
    have hto := ENNReal.toReal_mono
      (ENNReal.add_ne_top.mpr ⟨measure_ne_top _ _, measure_ne_top _ _⟩) hmu
    rw [ENNReal.toReal_add (measure_ne_top _ _) (measure_ne_top _ _)] at hto
    linarith
  calc (stdGauss L) {z | ¬ goodNoise L x z}
      = ENNReal.ofReal ((stdGauss L) {z | ¬ goodNoise L x z}).toReal :=
        (ENNReal.ofReal_toReal (measure_ne_top _ _)).symm
    _ ≤ ENNReal.ofReal (2 * Real.exp (-Real.sqrt (L : ℝ) / 2) +
          Real.exp (-(3 / 32 : ℝ) * Real.sqrt (L : ℝ))) :=
        ENNReal.ofReal_le_ofReal hsum_real

/-- Cosine threshold `τ(L) = (1 - L^{-1/4}) / √(2 + 3 L^{-1/4})` on the good-noise event. -/
noncomputable def capTau (L : ℕ) : ℝ :=
  (1 - (L : ℝ) ^ (-(1 : ℝ) / 4)) / Real.sqrt (2 + 3 * (L : ℝ) ^ (-(1 : ℝ) / 4))

lemma capTau_bounds {L : ℕ} (hL : 16 ≤ L) :
    0 < capTau L ∧ capTau L < 1 ∧
      1 - (capTau L) ^ 2 ≤ (1 / 2 : ℝ) * Real.exp (5 * (L : ℝ) ^ (-(1 : ℝ) / 4)) := by
  have hLpos : (0 : ℝ) < (L : ℝ) := by positivity
  have h16 : (16 : ℝ) ≤ (L : ℝ) := by exact_mod_cast hL
  let eps : ℝ := (L : ℝ) ^ (-(1 : ℝ) / 4)
  have heps_pos : 0 < eps := Real.rpow_pos_of_pos hLpos _
  have heps_le : eps ≤ 1 / 2 := by
    have h1 : (2 : ℝ) ^ (4 : ℝ) = 16 := by norm_num
    have h2 : (16 : ℝ) ^ ((1 : ℝ) / 4) = 2 := by
      rw [← h1, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
      norm_num
    have h3 : (2 : ℝ) ≤ (L : ℝ) ^ ((1 : ℝ) / 4) := by
      rw [← h2]
      exact Real.rpow_le_rpow (by norm_num) h16 (by norm_num)
    have hinv : eps = ((L : ℝ) ^ ((1 : ℝ) / 4))⁻¹ := by
      dsimp only [eps]
      rw [← Real.rpow_neg hLpos.le]
      congr 1
      norm_num
    rw [hinv]
    exact (inv_le_comm₀ (by linarith) (by norm_num)).mpr (by norm_num; exact h3)
  have hden_pos : 0 < 2 + 3 * eps := by linarith
  have hnum_pos : 0 < 1 - eps := by linarith
  have htau_pos : 0 < capTau L := div_pos hnum_pos (Real.sqrt_pos.mpr hden_pos)
  have hsq : (capTau L) ^ 2 = (1 - eps) ^ 2 / (2 + 3 * eps) := by
    unfold capTau
    rw [div_pow, Real.sq_sqrt hden_pos.le]
  have htau_lt1 : capTau L < 1 := by
    have hsq_lt : (capTau L) ^ 2 < 1 := by
      rw [hsq, div_lt_one hden_pos]
      nlinarith
    nlinarith
  have h1sub : 1 - (capTau L) ^ 2 ≤ (1 / 2 : ℝ) * (1 + 5 * eps) := by
    rw [hsq]
    have heq : 1 - (1 - eps) ^ 2 / (2 + 3 * eps) =
        (1 + 5 * eps - eps ^ 2) / (2 + 3 * eps) := by
      field_simp [hden_pos.ne'] <;> ring
    rw [heq]
    have hnum_le : 1 + 5 * eps - eps ^ 2 ≤ 1 + 5 * eps := by nlinarith
    calc (1 + 5 * eps - eps ^ 2) / (2 + 3 * eps)
        ≤ (1 + 5 * eps) / (2 + 3 * eps) := div_le_div_of_nonneg_right hnum_le hden_pos.le
      _ ≤ (1 + 5 * eps) / 2 :=
          div_le_div_of_nonneg_left (by linarith) (by norm_num) (by linarith)
      _ = (1 / 2 : ℝ) * (1 + 5 * eps) := by ring
  have hexp : 1 + 5 * eps ≤ Real.exp (5 * eps) := by
    simpa [add_comm] using Real.add_one_le_exp (5 * eps)
  refine ⟨htau_pos, htau_lt1, ?_⟩
  calc 1 - (capTau L) ^ 2
      ≤ (1 / 2 : ℝ) * (1 + 5 * eps) := h1sub
    _ ≤ (1 / 2 : ℝ) * Real.exp (5 * eps) := by linarith

lemma goodNoise_competitor_implies_cap {L : ℕ} (hL : 16 ≤ L)
    {x z g : Fin L → ℝ} (hx : normSq x = (L : ℝ)) (hgood : goodNoise L x z)
    (hg : normSq g ≠ 0)
    (hbeat : distSq (x + z) (normToSphere L (by omega) g) ≤ distSq (x + z) x) :
    0 < normSq (x + z) ∧
      (capTau L) ^ 2 * normSq g ≤
        (dot g (fun i => (x i + z i) / Real.sqrt (normSq (x + z)))) ^ 2 := by
  have hL0 : 0 < L := by omega
  have hLpos : (0 : ℝ) < (L : ℝ) := Nat.cast_pos.mpr hL0
  have h16 : (16 : ℝ) ≤ (L : ℝ) := by exact_mod_cast hL
  let eps : ℝ := (L : ℝ) ^ (-(1 : ℝ) / 4)
  have heps_le : eps ≤ 1 / 2 := by
    have h1 : (2 : ℝ) ^ (4 : ℝ) = 16 := by norm_num
    have h2 : (16 : ℝ) ^ ((1 : ℝ) / 4) = 2 := by
      rw [← h1, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
      norm_num
    have h3 : (2 : ℝ) ≤ (L : ℝ) ^ ((1 : ℝ) / 4) := by
      rw [← h2]
      exact Real.rpow_le_rpow (by norm_num) h16 (by norm_num)
    have hinv : eps = ((L : ℝ) ^ ((1 : ℝ) / 4))⁻¹ := by
      dsimp only [eps]
      rw [← Real.rpow_neg hLpos.le]
      congr 1
      norm_num
    rw [hinv]
    exact (inv_le_comm₀ (by linarith) (by norm_num)).mpr (by norm_num; exact h3)
  have hdot_abs : |dot x z| ≤ (L : ℝ) ^ ((3 : ℝ) / 4) := by
    have hrel : dot x z = Real.sqrt (L : ℝ) * dot (fun i => x i / Real.sqrt (L : ℝ)) z := by
      unfold dot
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      have hsq_ne : Real.sqrt (L : ℝ) ≠ 0 := (Real.sqrt_pos.mpr hLpos).ne'
      field_simp [hsq_ne]
    rw [hrel, abs_mul, abs_of_nonneg (Real.sqrt_nonneg _)]
    have hmul := mul_le_mul_of_nonneg_left hgood.1 (Real.sqrt_nonneg (L : ℝ))
    have hpow : Real.sqrt (L : ℝ) * (L : ℝ) ^ ((1 : ℝ) / 4) = (L : ℝ) ^ ((3 : ℝ) / 4) := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_add hLpos]
      norm_num
    rwa [hpow] at hmul
  have hdot_ge : -(L : ℝ) ^ ((3 : ℝ) / 4) ≤ dot x z := (abs_le.mp hdot_abs).1
  have hdot_le : dot x z ≤ (L : ℝ) ^ ((3 : ℝ) / 4) := (abs_le.mp hdot_abs).2
  have hL34 : (L : ℝ) ^ ((3 : ℝ) / 4) = (L : ℝ) * eps := by
    dsimp only [eps]
    rw [show (L : ℝ) * (L : ℝ) ^ (-(1 : ℝ) / 4) =
      (L : ℝ) ^ (1 : ℝ) * (L : ℝ) ^ (-(1 : ℝ) / 4) by rw [Real.rpow_one],
      ← Real.rpow_add hLpos]
    norm_num
  have heps_nn : 0 ≤ eps := Real.rpow_nonneg hLpos.le _
  have hyx_ge : (L : ℝ) * (1 - eps) ≤ dot (x + z) x := by
    rw [dot_add_left, dot_comm z x]
    have hxx : dot x x = normSq x := by
      unfold dot normSq
      refine Finset.sum_congr rfl fun i _ => (sq (x i)).symm
    rw [hxx, hx]
    linarith [hL34]
  have hyx_pos : 0 < dot (x + z) x := lt_of_lt_of_le (by nlinarith) hyx_ge
  have hy_norm_le : normSq (x + z) ≤ (L : ℝ) * (2 + 3 * eps) := by
    rw [normSq_add, hx]
    linarith [hgood.2, hL34]
  have hy_pos : 0 < normSq (x + z) := by
    refine lt_of_le_of_ne (normSq_nonneg _) ?_
    intro h0
    have hy0 : x + z = 0 := (normSq_eq_zero_iff _).mp h0.symm
    have : dot (x + z) x = 0 := by rw [hy0]; simp [dot]
    linarith
  refine ⟨hy_pos, ?_⟩
  let x' : Fin L → ℝ := normToSphere L hL0 g
  have hx'_norm : normSq x' = (L : ℝ) := normSq_normToSphere L hL0 g
  have hdot_beat : dot (x + z) x ≤ dot (x + z) x' := by
    rw [distSq_expand, distSq_expand, hx, hx'_norm] at hbeat
    linarith
  have hg_pos : 0 < normSq g := lt_of_le_of_ne (normSq_nonneg g) (Ne.symm hg)
  have hx'_eq : x' = fun i => Real.sqrt (L : ℝ) * g i / Real.sqrt (normSq g) := by
    simp [x', normToSphere, hg]
  have hdot_x' : dot (x + z) x' =
      (Real.sqrt (L : ℝ) * Real.sqrt (normSq (x + z)) / Real.sqrt (normSq g)) *
        dot g (fun i => (x i + z i) / Real.sqrt (normSq (x + z))) := by
    rw [hx'_eq]
    unfold dot
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    have hsq_y : Real.sqrt (normSq (x + z)) ≠ 0 := (Real.sqrt_pos.mpr hy_pos).ne'
    have hsq_g : Real.sqrt (normSq g) ≠ 0 := (Real.sqrt_pos.mpr hg_pos).ne'
    simp only [Pi.add_apply]
    field_simp [hsq_y, hsq_g]
  have hsq_beat : (dot (x + z) x) ^ 2 ≤ (dot (x + z) x') ^ 2 := by
    nlinarith
  rw [hdot_x', mul_pow, div_pow, mul_pow, Real.sq_sqrt hLpos.le,
    Real.sq_sqrt hy_pos.le, Real.sq_sqrt hg_pos.le] at hsq_beat
  have htau_sq : (capTau L) ^ 2 = (1 - eps) ^ 2 / (2 + 3 * eps) := by
    unfold capTau
    rw [div_pow, Real.sq_sqrt (by linarith [heps_nn] : (0 : ℝ) ≤ 2 + 3 * eps)]
  have hlhs_ge : (capTau L) ^ 2 * ((L : ℝ) * normSq (x + z)) ≤ (dot (x + z) x) ^ 2 := by
    rw [htau_sq]
    have hden_pos : 0 < 2 + 3 * eps := by linarith [heps_nn]
    have h1 : (1 - eps) ^ 2 / (2 + 3 * eps) * ((L : ℝ) * normSq (x + z)) ≤
        (1 - eps) ^ 2 / (2 + 3 * eps) * ((L : ℝ) * ((L : ℝ) * (2 + 3 * eps))) := by
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      exact mul_le_mul_of_nonneg_left hy_norm_le hLpos.le
    have h2 : (1 - eps) ^ 2 / (2 + 3 * eps) * ((L : ℝ) * ((L : ℝ) * (2 + 3 * eps))) =
        ((L : ℝ) * (1 - eps)) ^ 2 := by
      have hre : (1 - eps) ^ 2 / (2 + 3 * eps) * ((L : ℝ) * ((L : ℝ) * (2 + 3 * eps))) =
          ((L : ℝ) * (1 - eps)) ^ 2 * ((2 + 3 * eps) / (2 + 3 * eps)) := by ring
      rw [hre, div_self hden_pos.ne', mul_one]
    have h3 : ((L : ℝ) * (1 - eps)) ^ 2 ≤ (dot (x + z) x) ^ 2 := by
      have hnn : 0 ≤ (L : ℝ) * (1 - eps) := by nlinarith
      nlinarith
    linarith
  have hcomb : (capTau L) ^ 2 * ((L : ℝ) * normSq (x + z)) ≤
      (L : ℝ) * normSq (x + z) / normSq g *
        (dot g (fun i => (x i + z i) / Real.sqrt (normSq (x + z)))) ^ 2 :=
    le_trans hlhs_ge hsq_beat
  have hmul_g := mul_le_mul_of_nonneg_right hcomb hg_pos.le
  have hcancel : (L : ℝ) * normSq (x + z) / normSq g *
      (dot g (fun i => (x i + z i) / Real.sqrt (normSq (x + z)))) ^ 2 * normSq g =
      ((L : ℝ) * normSq (x + z)) *
        (dot g (fun i => (x i + z i) / Real.sqrt (normSq (x + z)))) ^ 2 := by
    field_simp [hg_pos.ne']
  rw [hcancel] at hmul_g
  have hLy_pos : 0 < (L : ℝ) * normSq (x + z) := mul_pos hLpos hy_pos
  have hfinal : ((L : ℝ) * normSq (x + z)) * ((capTau L) ^ 2 * normSq g) ≤
      ((L : ℝ) * normSq (x + z)) *
        (dot g (fun i => (x i + z i) / Real.sqrt (normSq (x + z)))) ^ 2 := by
    linarith
  exact le_of_mul_le_mul_left hfinal hLy_pos

/-- Peel off coordinate `b` from `codeLaw L M` as a product measure. -/
lemma lintegral_codeLaw_split (L M : ℕ) (b : Fin M)
    (F : (Fin L → ℝ) → ({c : Fin M // c ≠ b} → (Fin L → ℝ)) → ℝ≥0∞)
    (hF : Measurable (Function.uncurry F)) :
    ∫⁻ G, F (G b) (fun c => G c.1) ∂(codeLaw L M) =
      ∫⁻ Grest, ∫⁻ gb, F gb Grest ∂(stdGauss L)
        ∂(Measure.pi fun _ : {c : Fin M // c ≠ b} => stdGauss L) := by
  let e₁ := MeasurableEquiv.piEquivPiSubtypeProd (fun _ : Fin M => Fin L → ℝ) (fun c => c = b)
  have hmp₁ : MeasurePreserving e₁ (codeLaw L M)
      ((Measure.pi fun _ : {c : Fin M // c = b} => stdGauss L).prod
        (Measure.pi fun _ : {c : Fin M // c ≠ b} => stdGauss L)) := by
    unfold codeLaw
    convert measurePreserving_piEquivPiSubtypeProd (fun _ : Fin M => stdGauss L) (fun c => c = b)
  let F₁ : ({c : Fin M // c = b} → (Fin L → ℝ)) × ({c : Fin M // c ≠ b} → (Fin L → ℝ)) → ℝ≥0∞ :=
    fun p => F (p.1 ⟨b, rfl⟩) p.2
  have hF₁ : Measurable F₁ := by
    have harg : Measurable (fun p : ({c : Fin M // c = b} → (Fin L → ℝ)) ×
        ({c : Fin M // c ≠ b} → (Fin L → ℝ)) => (p.1 ⟨b, rfl⟩, p.2)) :=
      ((measurable_pi_apply (⟨b, rfl⟩ : {c : Fin M // c = b})).comp measurable_fst).prodMk
        measurable_snd
    exact hF.comp harg
  have hcomp : ∀ G : Fin M → (Fin L → ℝ), F (G b) (fun c => G c.1) = F₁ (e₁ G) := by
    intro G
    simp only [F₁, e₁, MeasurableEquiv.piEquivPiSubtypeProd_apply]
  simp_rw [hcomp]
  rw [← lintegral_map hF₁ e₁.measurable, hmp₁.map_eq, lintegral_prod_symm' _ hF₁]
  refine lintegral_congr fun Grest => ?_
  have hmp₂ := measurePreserving_eval (fun _ : {c : Fin M // c = b} => stdGauss L) ⟨b, rfl⟩
  have hFg : Measurable (fun gb : Fin L → ℝ => F gb Grest) :=
    hF.comp (measurable_id.prodMk measurable_const)
  change ∫⁻ f, (fun gb => F gb Grest) (Function.eval ⟨b, rfl⟩ f)
      ∂(Measure.pi fun _ : {c : Fin M // c = b} => stdGauss L) = _
  rw [← lintegral_map hFg hmp₂.measurable, hmp₂.map_eq]

/-- Expected pairwise competitor probability on the good-noise event for any `b ≠ a`. -/
lemma lintegral_competitor_le {L M : ℕ} (hL : 16 ≤ L) {a b : Fin M} (hab : b ≠ a) :
    ∫⁻ G, ∫⁻ z,
      Set.indicator {z | goodNoise L (rawCode L M (by omega) G a) z ∧
        distSq (rawCode L M (by omega) G a + z) (rawCode L M (by omega) G b) ≤
          distSq (rawCode L M (by omega) G a + z) (rawCode L M (by omega) G a)} 1 z
      ∂(stdGauss L) ∂(codeLaw L M) ≤
      ENNReal.ofReal (2 * Real.sqrt (L : ℝ) * (1 - (capTau L) ^ 2) ^ (((L : ℝ) - 1) / 2)) := by
  have hL0 : 0 < L := by omega
  let S : Set (((Fin L → ℝ) × ({c : Fin M // c ≠ b} → (Fin L → ℝ))) × (Fin L → ℝ)) :=
    {q | goodNoise L (normToSphere L hL0 (q.1.2 ⟨a, hab.symm⟩)) q.2 ∧
      distSq (normToSphere L hL0 (q.1.2 ⟨a, hab.symm⟩) + q.2) (normToSphere L hL0 q.1.1) ≤
        distSq (normToSphere L hL0 (q.1.2 ⟨a, hab.symm⟩) + q.2)
          (normToSphere L hL0 (q.1.2 ⟨a, hab.symm⟩))}
  have hxa_meas : Measurable (fun q : ((Fin L → ℝ) × ({c : Fin M // c ≠ b} → (Fin L → ℝ))) × (Fin L → ℝ) =>
      normToSphere L hL0 (q.1.2 ⟨a, hab.symm⟩)) :=
    (measurable_normToSphere L hL0).comp ((measurable_pi_apply (⟨a, hab.symm⟩ : {c : Fin M // c ≠ b})).comp
      (measurable_snd.comp measurable_fst))
  have hxb_meas : Measurable (fun q : ((Fin L → ℝ) × ({c : Fin M // c ≠ b} → (Fin L → ℝ))) × (Fin L → ℝ) =>
      normToSphere L hL0 q.1.1) :=
    (measurable_normToSphere L hL0).comp (measurable_fst.comp measurable_fst)
  have hdist_meas : ∀ (f₁ f₂ : ((Fin L → ℝ) × ({c : Fin M // c ≠ b} → (Fin L → ℝ))) × (Fin L → ℝ) → Fin L → ℝ),
      Measurable f₁ → Measurable f₂ →
      Measurable (fun q => distSq (f₁ q) (f₂ q)) := fun f₁ f₂ hf₁ hf₂ => by
    unfold distSq
    refine Finset.measurable_sum Finset.univ fun i _ => ?_
    exact (((measurable_pi_apply i).comp hf₁).sub ((measurable_pi_apply i).comp hf₂)).pow_const 2
  have hS_meas : MeasurableSet S := by
    have h1 : MeasurableSet {q : ((Fin L → ℝ) × ({c : Fin M // c ≠ b} → (Fin L → ℝ))) × (Fin L → ℝ) |
        goodNoise L (normToSphere L hL0 (q.1.2 ⟨a, hab.symm⟩)) q.2} :=
      (hxa_meas.prodMk measurable_snd) (measurableSet_goodNoise_uncurry L)
    have hy_meas : Measurable (fun q : ((Fin L → ℝ) × ({c : Fin M // c ≠ b} → (Fin L → ℝ))) × (Fin L → ℝ) =>
        normToSphere L hL0 (q.1.2 ⟨a, hab.symm⟩) + q.2) :=
      hxa_meas.add measurable_snd
    have h2 : MeasurableSet {q : ((Fin L → ℝ) × ({c : Fin M // c ≠ b} → (Fin L → ℝ))) × (Fin L → ℝ) |
        distSq (normToSphere L hL0 (q.1.2 ⟨a, hab.symm⟩) + q.2) (normToSphere L hL0 q.1.1) ≤
          distSq (normToSphere L hL0 (q.1.2 ⟨a, hab.symm⟩) + q.2)
            (normToSphere L hL0 (q.1.2 ⟨a, hab.symm⟩))} :=
      measurableSet_le (hdist_meas _ _ hy_meas hxb_meas) (hdist_meas _ _ hy_meas hxa_meas)
    exact h1.inter h2
  let F : (Fin L → ℝ) → ({c : Fin M // c ≠ b} → (Fin L → ℝ)) → ℝ≥0∞ := fun gb Grest =>
    ∫⁻ z, S.indicator 1 ((gb, Grest), z) ∂(stdGauss L)
  have hF_meas : Measurable (Function.uncurry F) :=
    (measurable_const.indicator hS_meas).lintegral_prod_right'
  have hrewrite :
      (∫⁻ G, ∫⁻ z,
        Set.indicator {z | goodNoise L (rawCode L M hL0 G a) z ∧
          distSq (rawCode L M hL0 G a + z) (rawCode L M hL0 G b) ≤
            distSq (rawCode L M hL0 G a + z) (rawCode L M hL0 G a)} 1 z
        ∂(stdGauss L) ∂(codeLaw L M)) =
      ∫⁻ G, F (G b) (fun c => G c.1) ∂(codeLaw L M) := by
    refine lintegral_congr fun G => lintegral_congr fun z => ?_
    change Set.indicator {z | goodNoise L (rawCode L M hL0 G a) z ∧
        distSq (rawCode L M hL0 G a + z) (rawCode L M hL0 G b) ≤
          distSq (rawCode L M hL0 G a + z) (rawCode L M hL0 G a)} 1 z =
      S.indicator 1 ((G b, fun c => G c.1), z)
    by_cases h : ((G b, fun c => G c.1), z) ∈ S
    · have hz : z ∈ {z | goodNoise L (rawCode L M hL0 G a) z ∧
          distSq (rawCode L M hL0 G a + z) (rawCode L M hL0 G b) ≤
            distSq (rawCode L M hL0 G a + z) (rawCode L M hL0 G a)} := h
      simp only [Set.indicator, hz, h, ↓reduceIte, Pi.one_apply]
    · have hz : z ∉ {z | goodNoise L (rawCode L M hL0 G a) z ∧
          distSq (rawCode L M hL0 G a + z) (rawCode L M hL0 G b) ≤
            distSq (rawCode L M hL0 G a + z) (rawCode L M hL0 G a)} := h
      simp only [Set.indicator, hz, h, ↓reduceIte]
  rw [hrewrite, lintegral_codeLaw_split L M b F hF_meas]
  let capBound : ℝ≥0∞ :=
    ENNReal.ofReal (2 * Real.sqrt (L : ℝ) * (1 - (capTau L) ^ 2) ^ (((L : ℝ) - 1) / 2))
  -- Bound the inner double integral over `(gb, z)` by swapping to `(z, gb)`.
  have hinner : ∀ Grest : {c : Fin M // c ≠ b} → (Fin L → ℝ),
      ∫⁻ gb, F gb Grest ∂(stdGauss L) ≤ capBound := by
    intro Grest
    let T : Set ((Fin L → ℝ) × (Fin L → ℝ)) := {p | ((p.1, Grest), p.2) ∈ S}
    have hT_meas : MeasurableSet T :=
      ((measurable_fst.prodMk measurable_const).prodMk measurable_snd) hS_meas
    have hF_eq : (fun gb => F gb Grest) = fun gb => ∫⁻ z, T.indicator 1 (gb, z) ∂(stdGauss L) := by
      funext gb
      refine lintegral_congr fun z => ?_
      by_cases h : ((gb, Grest), z) ∈ S <;> simp [T, h]
    have hT_ind_meas : Measurable (T.indicator (1 : ((Fin L → ℝ) × (Fin L → ℝ)) → ℝ≥0∞)) :=
      measurable_const.indicator hT_meas
    rw [hF_eq, ← lintegral_prod _ hT_ind_meas.aemeasurable, lintegral_prod_symm' _ hT_ind_meas]
    have hper_z : ∀ z : Fin L → ℝ,
        ∫⁻ gb, T.indicator 1 (gb, z) ∂(stdGauss L) ≤ capBound := by
      intro z
      let x := normToSphere L hL0 (Grest ⟨a, hab.symm⟩)
      have hx_norm : normSq x = (L : ℝ) := normSq_normToSphere L hL0 _
      by_cases hgood : goodNoise L x z
      · have hsub : {gb : Fin L → ℝ | (gb, z) ∈ T} ⊆
            {gb | normSq gb = 0} ∪
              {gb | (capTau L) ^ 2 * normSq gb ≤
                (dot gb (fun i => (x i + z i) / Real.sqrt (normSq (x + z)))) ^ 2} := by
          intro gb hgb
          by_cases hg0 : normSq gb = 0
          · exact Or.inl hg0
          · right
            exact (goodNoise_competitor_implies_cap hL hx_norm hgood hg0 hgb.2).2
        have hy_pos : 0 < normSq (x + z) := by
          by_cases hg_ex : ∃ gb : Fin L → ℝ, (gb, z) ∈ T ∧ normSq gb ≠ 0
          · obtain ⟨gb, hgb, hne⟩ := hg_ex
            exact (goodNoise_competitor_implies_cap hL hx_norm hgood hne hgb.2).1
          · -- Even if no `gb` satisfies the event, `goodNoise` alone guarantees `0 < normSq (x + z)`.
            have hLpos : (0 : ℝ) < (L : ℝ) := Nat.cast_pos.mpr hL0
            have h16 : (16 : ℝ) ≤ (L : ℝ) := by exact_mod_cast hL
            have hdot_abs : |dot x z| ≤ (L : ℝ) ^ ((3 : ℝ) / 4) := by
              have hrel : dot x z = Real.sqrt (L : ℝ) * dot (fun i => x i / Real.sqrt (L : ℝ)) z := by
                unfold dot
                rw [Finset.mul_sum]
                refine Finset.sum_congr rfl fun i _ => ?_
                have hsq_ne : Real.sqrt (L : ℝ) ≠ 0 := (Real.sqrt_pos.mpr hLpos).ne'
                field_simp [hsq_ne]
              rw [hrel, abs_mul, abs_of_nonneg (Real.sqrt_nonneg _)]
              have hmul := mul_le_mul_of_nonneg_left hgood.1 (Real.sqrt_nonneg (L : ℝ))
              have hpow : Real.sqrt (L : ℝ) * (L : ℝ) ^ ((1 : ℝ) / 4) = (L : ℝ) ^ ((3 : ℝ) / 4) := by
                rw [Real.sqrt_eq_rpow, ← Real.rpow_add hLpos]
                norm_num
              rwa [hpow] at hmul
            have hL34_lt : (L : ℝ) ^ ((3 : ℝ) / 4) < (L : ℝ) := by
              have h1 : (L : ℝ) ^ ((3 : ℝ) / 4) < (L : ℝ) ^ (1 : ℝ) :=
                Real.rpow_lt_rpow_of_exponent_lt (by linarith) (by norm_num)
              simpa using h1
            have hyx_pos : 0 < dot (x + z) x := by
              rw [dot_add_left, dot_comm z x]
              have hxx : dot x x = normSq x := by
                unfold dot normSq
                exact Finset.sum_congr rfl fun i _ => (sq (x i)).symm
              rw [hxx, hx_norm]
              linarith [(abs_le.mp hdot_abs).1]
            refine lt_of_le_of_ne (normSq_nonneg _) ?_
            intro h0
            have hy0 : x + z = 0 := (normSq_eq_zero_iff _).mp h0.symm
            have : dot (x + z) x = 0 := by rw [hy0]; simp [dot]
            linarith
        let v : Fin L → ℝ := fun i => (x i + z i) / Real.sqrt (normSq (x + z))
        have hv_norm : normSq v = 1 := by
          unfold normSq v
          have hsqy : Real.sqrt (normSq (x + z)) ^ 2 = normSq (x + z) := Real.sq_sqrt hy_pos.le
          have hterm : ∀ i : Fin L,
              ((x i + z i) / Real.sqrt (normSq (x + z))) ^ 2 = (x i + z i) ^ 2 / normSq (x + z) := by
            intro i
            rw [div_pow, hsqy]
          simp_rw [hterm, ← Finset.sum_div]
          change normSq (x + z) / normSq (x + z) = 1
          exact div_self hy_pos.ne'
        have htau := capTau_bounds hL
        have hcap := stdGauss_spherical_cap_bound (by omega : 2 ≤ L) hv_norm htau.1 htau.2.1
        have hind_le : ∫⁻ gb, T.indicator 1 (gb, z) ∂(stdGauss L) ≤
            (stdGauss L) {gb | (gb, z) ∈ T} := by
          have heq : (fun gb => T.indicator (1 : ((Fin L → ℝ) × (Fin L → ℝ)) → ℝ≥0∞) (gb, z)) =
              {gb | (gb, z) ∈ T}.indicator (1 : (Fin L → ℝ) → ℝ≥0∞) := by
            funext gb
            by_cases h : (gb, z) ∈ T <;> simp [h]
          rw [heq]
          exact lintegral_indicator_one_le _
        have hmeas_le : (stdGauss L) {gb | (gb, z) ∈ T} ≤
            (stdGauss L) {gb | (capTau L) ^ 2 * normSq gb ≤ (dot gb v) ^ 2} := by
          calc (stdGauss L) {gb | (gb, z) ∈ T}
              ≤ (stdGauss L) ({gb | normSq gb = 0} ∪
                  {gb | (capTau L) ^ 2 * normSq gb ≤ (dot gb v) ^ 2}) := measure_mono hsub
            _ ≤ (stdGauss L) {gb | normSq gb = 0} +
                  (stdGauss L) {gb | (capTau L) ^ 2 * normSq gb ≤ (dot gb v) ^ 2} :=
                measure_union_le _ _
            _ = (stdGauss L) {gb | (capTau L) ^ 2 * normSq gb ≤ (dot gb v) ^ 2} := by
                rw [stdGauss_normSq_eq_zero_null hL0, zero_add]
        calc ∫⁻ gb, T.indicator 1 (gb, z) ∂(stdGauss L)
            ≤ (stdGauss L) {gb | (capTau L) ^ 2 * normSq gb ≤ (dot gb v) ^ 2} :=
              le_trans hind_le hmeas_le
          _ = ENNReal.ofReal ((stdGauss L) {gb | (capTau L) ^ 2 * normSq gb ≤ (dot gb v) ^ 2}).toReal :=
              (ENNReal.ofReal_toReal (measure_ne_top _ _)).symm
          _ ≤ capBound := ENNReal.ofReal_le_ofReal hcap
      · have hzero : ∀ gb : Fin L → ℝ,
            T.indicator (1 : ((Fin L → ℝ) × (Fin L → ℝ)) → ℝ≥0∞) (gb, z) = 0 := by
          intro gb
          have hnot : (gb, z) ∉ T := fun h => hgood h.1
          simp [hnot]
        simp_rw [hzero]
        simp
    calc ∫⁻ z, ∫⁻ gb, T.indicator 1 (gb, z) ∂(stdGauss L) ∂(stdGauss L)
        ≤ ∫⁻ _, capBound ∂(stdGauss L) := lintegral_mono hper_z
      _ = capBound := by simp
  calc ∫⁻ Grest, ∫⁻ gb, F gb Grest ∂(stdGauss L)
        ∂(Measure.pi fun _ : {c : Fin M // c ≠ b} => stdGauss L)
      ≤ ∫⁻ _, capBound ∂(Measure.pi fun _ : {c : Fin M // c ≠ b} => stdGauss L) :=
        lintegral_mono hinner
    _ = capBound := by simp

/-! ## Quantitative Exponential Domination for `L ≥ 2^40` -/

lemma exp_ge_sq_div_four {x : ℝ} (hx : 0 ≤ x) : x ^ 2 / 4 ≤ Real.exp x := by
  have h1 : 1 + x / 2 ≤ Real.exp (x / 2) := by
    simpa [add_comm] using Real.add_one_le_exp (x / 2)
  have hsq : (1 + x / 2) ^ 2 ≤ Real.exp (x / 2) ^ 2 := by nlinarith
  have hexp : Real.exp (x / 2) ^ 2 = Real.exp x := by
    rw [← Real.exp_nat_mul]
    congr 1
    ring
  rw [hexp] at hsq
  nlinarith

lemma spherical_error_budget {L : ℕ} (hL : 2 ^ 40 ≤ L) :
    let k := Nat.floor ((L : ℝ) / 2 - (L : ℝ) ^ ((7 : ℝ) / 8))
    2 * Real.exp (-Real.sqrt (L : ℝ) / 2) +
      Real.exp (-(3 / 32 : ℝ) * Real.sqrt (L : ℝ)) +
      ((2 ^ (k + 1) : ℕ) : ℝ) *
        (2 * Real.sqrt (L : ℝ) * (1 - (capTau L) ^ 2) ^ (((L : ℝ) - 1) / 2)) ≤
      (1 / 2 : ℝ) * Real.exp (-Real.sqrt (L : ℝ) / 32) := by
  intro k
  have hLpos : (0 : ℝ) < (L : ℝ) := by positivity
  have hL16 : 16 ≤ L := le_trans (by norm_num) hL
  let t : ℝ := (L : ℝ) ^ ((1 : ℝ) / 8)
  have ht_ge : (32 : ℝ) ≤ t := by
    have h240 : ((2 ^ 40 : ℕ) : ℝ) ≤ (L : ℝ) := by exact_mod_cast hL
    have hpow : (((2 ^ 40 : ℕ) : ℝ)) ^ ((1 : ℝ) / 8) = 32 := by
      have hcast : ((2 ^ 40 : ℕ) : ℝ) = (2 : ℝ) ^ (40 : ℝ) := by norm_num
      rw [hcast, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
      norm_num
    rw [← hpow]
    exact Real.rpow_le_rpow (by positivity) h240 (by norm_num)
  have ht_pos : 0 < t := by linarith
  have hL_eq : (L : ℝ) = t ^ 8 := by
    dsimp only [t]
    rw [← Real.rpow_natCast ((L : ℝ) ^ ((1 : ℝ) / 8)) 8, ← Real.rpow_mul hLpos.le]
    norm_num
  have hsqrt_eq : Real.sqrt (L : ℝ) = t ^ 4 := by
    dsimp only [t]
    rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast ((L : ℝ) ^ ((1 : ℝ) / 8)) 4,
      ← Real.rpow_mul hLpos.le]
    norm_num
  have hL34_eq : (L : ℝ) ^ ((3 : ℝ) / 4) = t ^ 6 := by
    dsimp only [t]
    rw [← Real.rpow_natCast ((L : ℝ) ^ ((1 : ℝ) / 8)) 6, ← Real.rpow_mul hLpos.le]
    norm_num
  have hL78_eq : (L : ℝ) ^ ((7 : ℝ) / 8) = t ^ 7 := by
    dsimp only [t]
    rw [← Real.rpow_natCast ((L : ℝ) ^ ((1 : ℝ) / 8)) 7, ← Real.rpow_mul hLpos.le]
    norm_num
  -- Term 1: `2 exp(-t^4/2) ≤ (1/6) exp(-t^4/32)`.
  have hterm1 : 2 * Real.exp (-Real.sqrt (L : ℝ) / 2) ≤
      (1 / 6 : ℝ) * Real.exp (-Real.sqrt (L : ℝ) / 32) := by
    rw [hsqrt_eq]
    have hdiff : Real.exp (-t ^ 4 / 32) = Real.exp (-t ^ 4 / 2) * Real.exp ((15 / 32 : ℝ) * t ^ 4) := by
      rw [← Real.exp_add]
      congr 1
      ring
    rw [hdiff]
    have h12 : (12 : ℝ) ≤ Real.exp ((15 / 32 : ℝ) * t ^ 4) := by
      have hlin := Real.add_one_le_exp ((15 / 32 : ℝ) * t ^ 4)
      have ht4 : (32 : ℝ) ^ 4 ≤ t ^ 4 := pow_le_pow_left₀ (by norm_num) ht_ge 4
      linarith
    have hexp_pos : 0 < Real.exp (-t ^ 4 / 2) := Real.exp_pos _
    nlinarith
  -- Term 2: `exp(-(3/32) t^4) ≤ (1/6) exp(-t^4/32)`.
  have hterm2 : Real.exp (-(3 / 32 : ℝ) * Real.sqrt (L : ℝ)) ≤
      (1 / 6 : ℝ) * Real.exp (-Real.sqrt (L : ℝ) / 32) := by
    rw [hsqrt_eq]
    have hdiff : Real.exp (-t ^ 4 / 32) =
        Real.exp (-(3 / 32 : ℝ) * t ^ 4) * Real.exp ((1 / 16 : ℝ) * t ^ 4) := by
      rw [← Real.exp_add]
      congr 1
      ring
    rw [hdiff]
    have h6 : (6 : ℝ) ≤ Real.exp ((1 / 16 : ℝ) * t ^ 4) := by
      have hlin := Real.add_one_le_exp ((1 / 16 : ℝ) * t ^ 4)
      have ht4 : (32 : ℝ) ^ 4 ≤ t ^ 4 := pow_le_pow_left₀ (by norm_num) ht_ge 4
      linarith
    have hexp_pos : 0 < Real.exp (-(3 / 32 : ℝ) * t ^ 4) := Real.exp_pos _
    nlinarith
  -- Term 3: competitor union bound `≤ (1/6) exp(-t^4/32)`.
  have hterm3 : ((2 ^ (k + 1) : ℕ) : ℝ) *
      (2 * Real.sqrt (L : ℝ) * (1 - (capTau L) ^ 2) ^ (((L : ℝ) - 1) / 2)) ≤
      (1 / 6 : ℝ) * Real.exp (-Real.sqrt (L : ℝ) / 32) := by
    have htau := capTau_bounds hL16
    have h1τ_pos : 0 < 1 - (capTau L) ^ 2 := by nlinarith [htau.1, htau.2.1]
    have hLm1_nn : 0 ≤ ((L : ℝ) - 1) / 2 := by
      have : (16 : ℝ) ≤ (L : ℝ) := by exact_mod_cast hL16
      linarith
    have hcap_pow : (1 - (capTau L) ^ 2) ^ (((L : ℝ) - 1) / 2) ≤
        ((1 / 2 : ℝ) ^ (((L : ℝ) - 1) / 2)) *
          Real.exp ((5 / 2 : ℝ) * (L : ℝ) ^ ((3 : ℝ) / 4)) := by
      have h1 : (1 - (capTau L) ^ 2) ^ (((L : ℝ) - 1) / 2) ≤
          ((1 / 2 : ℝ) * Real.exp (5 * (L : ℝ) ^ (-(1 : ℝ) / 4))) ^ (((L : ℝ) - 1) / 2) :=
        Real.rpow_le_rpow h1τ_pos.le htau.2.2 hLm1_nn
      rw [Real.mul_rpow (by norm_num) (Real.exp_pos _).le, ← Real.exp_mul] at h1
      refine le_trans h1 (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_)
        (Real.rpow_nonneg (by norm_num) _))
      have hLle : (L : ℝ) - 1 ≤ (L : ℝ) := by linarith
      have hmul : (L : ℝ) ^ (-(1 : ℝ) / 4) * (L : ℝ) = (L : ℝ) ^ ((3 : ℝ) / 4) := by
        rw [show (L : ℝ) ^ (-(1 : ℝ) / 4) * (L : ℝ) =
          (L : ℝ) ^ (-(1 : ℝ) / 4) * (L : ℝ) ^ (1 : ℝ) by rw [Real.rpow_one],
          ← Real.rpow_add hLpos]
        norm_num
      have hpos_pow : 0 ≤ (L : ℝ) ^ (-(1 : ℝ) / 4) := Real.rpow_nonneg hLpos.le _
      nlinarith
    have hk_le : (k : ℝ) ≤ (L : ℝ) / 2 - (L : ℝ) ^ ((7 : ℝ) / 8) := by
      refine Nat.floor_le ?_
      rw [hL78_eq, hL_eq]
      have ht7_pos : 0 < t ^ 7 := pow_pos ht_pos 7
      have hrewrite : t ^ 8 / 2 - t ^ 7 = t ^ 7 * (t / 2 - 1) := by ring
      rw [hrewrite]
      nlinarith
    have h2pow_eq : ((2 ^ (k + 1) : ℕ) : ℝ) * ((1 / 2 : ℝ) ^ (((L : ℝ) - 1) / 2)) =
        (2 : ℝ) ^ ((k : ℝ) + 1 - ((L : ℝ) - 1) / 2) := by
      have h1 : ((2 ^ (k + 1) : ℕ) : ℝ) = (2 : ℝ) ^ ((k : ℝ) + 1) := by
        rw [Nat.cast_pow, Nat.cast_ofNat, ← Real.rpow_natCast, Nat.cast_add, Nat.cast_one]
      have h2 : (1 / 2 : ℝ) ^ (((L : ℝ) - 1) / 2) = (2 : ℝ) ^ (-(((L : ℝ) - 1) / 2)) := by
        rw [one_div, Real.inv_rpow (by norm_num), ← Real.rpow_neg (by norm_num)]
      rw [h1, h2, ← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
      congr 1
    have h2pow_le : ((2 ^ (k + 1) : ℕ) : ℝ) * ((1 / 2 : ℝ) ^ (((L : ℝ) - 1) / 2)) ≤
        4 * Real.exp (-Real.log 2 * (L : ℝ) ^ ((7 : ℝ) / 8)) := by
      rw [h2pow_eq]
      have hexp_le : (k : ℝ) + 1 - ((L : ℝ) - 1) / 2 ≤ 2 - (L : ℝ) ^ ((7 : ℝ) / 8) := by
        linarith
      calc (2 : ℝ) ^ ((k : ℝ) + 1 - ((L : ℝ) - 1) / 2)
          ≤ (2 : ℝ) ^ (2 - (L : ℝ) ^ ((7 : ℝ) / 8)) :=
            Real.rpow_le_rpow_of_exponent_le (by norm_num) hexp_le
        _ = (2 : ℝ) ^ (2 : ℝ) * (2 : ℝ) ^ (-(L : ℝ) ^ ((7 : ℝ) / 8)) := by
            rw [sub_eq_add_neg, Real.rpow_add (by norm_num)]
        _ = 4 * Real.exp (-Real.log 2 * (L : ℝ) ^ ((7 : ℝ) / 8)) := by
            rw [show (2 : ℝ) ^ (2 : ℝ) = 4 by norm_num,
              Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2)]
            congr 2
            ring
    have hprod_le : ((2 ^ (k + 1) : ℕ) : ℝ) *
        (2 * Real.sqrt (L : ℝ) * (1 - (capTau L) ^ 2) ^ (((L : ℝ) - 1) / 2)) ≤
        8 * t ^ 4 * Real.exp (-Real.log 2 * t ^ 7 + (5 / 2 : ℝ) * t ^ 6) := by
      have hstep1 : ((2 ^ (k + 1) : ℕ) : ℝ) *
          (2 * Real.sqrt (L : ℝ) * (1 - (capTau L) ^ 2) ^ (((L : ℝ) - 1) / 2)) ≤
          ((2 ^ (k + 1) : ℕ) : ℝ) *
            (2 * Real.sqrt (L : ℝ) *
              (((1 / 2 : ℝ) ^ (((L : ℝ) - 1) / 2)) *
                Real.exp ((5 / 2 : ℝ) * (L : ℝ) ^ ((3 : ℝ) / 4)))) :=
        mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left hcap_pow (by positivity)) (by positivity)
      have hrearr : ((2 ^ (k + 1) : ℕ) : ℝ) *
          (2 * Real.sqrt (L : ℝ) *
            (((1 / 2 : ℝ) ^ (((L : ℝ) - 1) / 2)) *
              Real.exp ((5 / 2 : ℝ) * (L : ℝ) ^ ((3 : ℝ) / 4)))) =
          (2 * Real.sqrt (L : ℝ)) *
            (((2 ^ (k + 1) : ℕ) : ℝ) * ((1 / 2 : ℝ) ^ (((L : ℝ) - 1) / 2))) *
            Real.exp ((5 / 2 : ℝ) * (L : ℝ) ^ ((3 : ℝ) / 4)) := by ring
      rw [hrearr] at hstep1
      refine le_trans hstep1 ?_
      have hstep2 := mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left h2pow_le (by positivity : 0 ≤ 2 * Real.sqrt (L : ℝ)))
        (Real.exp_pos ((5 / 2 : ℝ) * (L : ℝ) ^ ((3 : ℝ) / 4))).le
      refine le_trans hstep2 ?_
      rw [hsqrt_eq, hL78_eq, hL34_eq, Real.exp_add]
      ring_nf
      exact le_rfl
    refine le_trans hprod_le ?_
    rw [hsqrt_eq]
    have hlog2 : (0.69 : ℝ) < Real.log 2 := lt_trans (by norm_num) Real.log_two_gt_d9
    have hexp_dom : -Real.log 2 * t ^ 7 + (5 / 2 : ℝ) * t ^ 6 ≤ -t ^ 4 := by
      have ht6_pos : 0 < t ^ 6 := pow_pos ht_pos 6
      have ht4_pos : 0 < t ^ 4 := pow_pos ht_pos 4
      have h1 : (5 / 2 : ℝ) * t ^ 6 + t ^ 4 ≤ (0.69 : ℝ) * t ^ 7 := by
        have ht2 : (1024 : ℝ) ≤ t ^ 2 := by nlinarith
        have hpow6 : t ^ 6 = t ^ 4 * t ^ 2 := by ring
        have hpow7 : t ^ 7 = t ^ 6 * t := by ring
        nlinarith
      have h2 : (0.69 : ℝ) * t ^ 7 ≤ Real.log 2 * t ^ 7 := by
        have ht7_pos : 0 < t ^ 7 := pow_pos ht_pos 7
        nlinarith
      linarith
    have hstep3 : 8 * t ^ 4 * Real.exp (-Real.log 2 * t ^ 7 + (5 / 2 : ℝ) * t ^ 6) ≤
        8 * t ^ 4 * Real.exp (-t ^ 4) :=
      mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hexp_dom) (by positivity)
    refine le_trans hstep3 ?_
    have hdiff : Real.exp (-t ^ 4 / 32) =
        Real.exp (-t ^ 4) * Real.exp ((31 / 32 : ℝ) * t ^ 4) := by
      rw [← Real.exp_add]
      congr 1
      ring
    rw [hdiff]
    have hquad := exp_ge_sq_div_four (x := (31 / 32 : ℝ) * t ^ 4) (by positivity)
    have ht4_ge : (32 : ℝ) ^ 4 ≤ t ^ 4 := pow_le_pow_left₀ (by norm_num) ht_ge 4
    have h48_le : 48 * t ^ 4 ≤ ((31 / 32 : ℝ) * t ^ 4) ^ 2 / 4 := by
      nlinarith only [ht4_ge]
    have h48 : 48 * t ^ 4 ≤ Real.exp ((31 / 32 : ℝ) * t ^ 4) := le_trans h48_le hquad
    have hexp_pos : 0 < Real.exp (-t ^ 4) := Real.exp_pos _
    have hmul := mul_le_mul_of_nonneg_left h48 hexp_pos.le
    have h1 : Real.exp (-t ^ 4) * (48 * t ^ 4) = 48 * (t ^ 4 * Real.exp (-t ^ 4)) := by ring
    have h2 : 8 * t ^ 4 * Real.exp (-t ^ 4) = 8 * (t ^ 4 * Real.exp (-t ^ 4)) := by ring
    linarith only [hmul, h1, h2]
  linarith

/-! ## Compared Theorem 4: Existence of Capacity-Achieving Spherical Codes -/

/-- Existence, for all sufficiently large `L`, of capacity-achieving equal-energy
spherical codes in `ℝ^L` with `2^k` codewords (`k = ⌊L/2 - L^{7/8}⌋`) and maximal
symbol error at most `exp(-√L / 32)` uniformly for all `s ≥ 1`. -/
theorem spherical_capacity_code_exists :
    ∃ L₀ : ℕ, ∀ L : ℕ, L₀ ≤ L →
      let k := Nat.floor ((L : ℝ) / 2 - (L : ℝ) ^ ((7 : ℝ) / 8))
      ∃ C : EqualEnergyCode L (2 ^ k),
        ∀ s : ℝ, 1 ≤ s → ∀ i : Fin (2 ^ k),
          serOf C i s ≤ Real.exp (-Real.sqrt (L : ℝ) / 32) := by
  refine ⟨2 ^ 40, fun L hL => ?_⟩
  intro k
  have hL0 : 0 < L := by
    have : 1 ≤ 2 ^ 40 := by norm_num
    omega
  have hL16 : 16 ≤ L := le_trans (by norm_num) hL
  let M₂ : ℕ := 2 ^ (k + 1)
  have hM₂_pos : 0 < M₂ := pow_pos (by norm_num) (k + 1)
  let eps : ℝ := (1 / 2 : ℝ) * Real.exp (-Real.sqrt (L : ℝ) / 32)
  have heps_pos : 0 < eps := by positivity
  -- Step 1: Bound the expected raw error probability for each message `a : Fin M₂`.
  have hexp_a : ∀ a : Fin M₂,
      ∫⁻ G, rawErrProb (rawCode L M₂ hL0 G) a ∂(codeLaw L M₂) ≤ ENNReal.ofReal eps := by
    intro a
    -- Pointwise upper bound on `rawErrProb (rawCode G) a` by goodNoise failure + competitors.
    have hpt : ∀ G : Fin M₂ → (Fin L → ℝ),
        rawErrProb (rawCode L M₂ hL0 G) a ≤
          (stdGauss L) {z | ¬ goodNoise L (rawCode L M₂ hL0 G a) z} +
            ∑ b ∈ Finset.univ.erase a,
              ∫⁻ z, Set.indicator {z | goodNoise L (rawCode L M₂ hL0 G a) z ∧
                distSq (rawCode L M₂ hL0 G a + z) (rawCode L M₂ hL0 G b) ≤
                  distSq (rawCode L M₂ hL0 G a + z) (rawCode L M₂ hL0 G a)} 1 z ∂(stdGauss L) := by
      intro G
      let X := rawCode L M₂ hL0 G
      have hsub : {z | rawErr X a z} ⊆
          {z | ¬ goodNoise L (X a) z} ∪
            ⋃ b ∈ Finset.univ.erase a,
              {z | goodNoise L (X a) z ∧ distSq (X a + z) (X b) ≤ distSq (X a + z) (X a)} := by
        intro z hz
        by_cases hg : goodNoise L (X a) z
        · right
          obtain ⟨b, hba, hbeat⟩ := hz
          exact Set.mem_biUnion (Finset.mem_erase.mpr ⟨hba, Finset.mem_univ b⟩) ⟨hg, hbeat⟩
        · exact Or.inl hg
      have h1 : rawErrProb X a ≤
          (stdGauss L) {z | ¬ goodNoise L (X a) z} +
            ∑ b ∈ Finset.univ.erase a,
              (stdGauss L) {z | goodNoise L (X a) z ∧
                distSq (X a + z) (X b) ≤ distSq (X a + z) (X a)} :=
        le_trans (measure_mono hsub)
          (le_trans (measure_union_le _ _) (add_le_add le_rfl (measure_biUnion_finset_le _ _)))
      refine le_trans h1 (add_le_add le_rfl (Finset.sum_le_sum fun b _ => ?_))
      have hmeas_b : MeasurableSet {z | goodNoise L (X a) z ∧
          distSq (X a + z) (X b) ≤ distSq (X a + z) (X a)} := by
        have h1m : MeasurableSet {z | goodNoise L (X a) z} :=
          (measurable_const.prodMk measurable_id) (measurableSet_goodNoise_uncurry L)
        have hy : Measurable (fun z : Fin L → ℝ => X a + z) := measurable_const.add measurable_id
        have h2m : MeasurableSet {z | distSq (X a + z) (X b) ≤ distSq (X a + z) (X a)} :=
          measurableSet_le ((measurable_distSq_right (X b)).comp hy)
            ((measurable_distSq_right (X a)).comp hy)
        exact h1m.inter h2m
      rw [lintegral_indicator_one hmeas_b]
    -- Bound the bad-noise term uniformly in `G`.
    let badBound : ℝ :=
      2 * Real.exp (-Real.sqrt (L : ℝ) / 2) + Real.exp (-(3 / 32 : ℝ) * Real.sqrt (L : ℝ))
    let capBound : ℝ :=
      2 * Real.sqrt (L : ℝ) * (1 - (capTau L) ^ 2) ^ (((L : ℝ) - 1) / 2)
    have hpt2 : ∀ G : Fin M₂ → (Fin L → ℝ),
        rawErrProb (rawCode L M₂ hL0 G) a ≤
          ENNReal.ofReal badBound +
            ∑ b ∈ Finset.univ.erase a,
              ∫⁻ z, Set.indicator {z | goodNoise L (rawCode L M₂ hL0 G a) z ∧
                distSq (rawCode L M₂ hL0 G a + z) (rawCode L M₂ hL0 G b) ≤
                  distSq (rawCode L M₂ hL0 G a + z) (rawCode L M₂ hL0 G a)} 1 z ∂(stdGauss L) := by
      intro G
      refine le_trans (hpt G) (add_le_add ?_ le_rfl)
      exact stdGauss_not_goodNoise_le (by omega) (normSq_normToSphere L hL0 (G a))
    have hcomp_meas : ∀ b ∈ Finset.univ.erase a,
        Measurable (fun G : Fin M₂ → (Fin L → ℝ) =>
          ∫⁻ z, Set.indicator {z | goodNoise L (rawCode L M₂ hL0 G a) z ∧
            distSq (rawCode L M₂ hL0 G a + z) (rawCode L M₂ hL0 G b) ≤
              distSq (rawCode L M₂ hL0 G a + z) (rawCode L M₂ hL0 G a)} 1 z ∂(stdGauss L)) := by
      intro b _
      let T : Set ((Fin M₂ → (Fin L → ℝ)) × (Fin L → ℝ)) :=
        {p | goodNoise L (rawCode L M₂ hL0 p.1 a) p.2 ∧
          distSq (rawCode L M₂ hL0 p.1 a + p.2) (rawCode L M₂ hL0 p.1 b) ≤
            distSq (rawCode L M₂ hL0 p.1 a + p.2) (rawCode L M₂ hL0 p.1 a)}
      have hxa : Measurable (fun p : (Fin M₂ → (Fin L → ℝ)) × (Fin L → ℝ) =>
          rawCode L M₂ hL0 p.1 a) :=
        (measurable_normToSphere L hL0).comp ((measurable_pi_apply a).comp measurable_fst)
      have hxb : Measurable (fun p : (Fin M₂ → (Fin L → ℝ)) × (Fin L → ℝ) =>
          rawCode L M₂ hL0 p.1 b) :=
        (measurable_normToSphere L hL0).comp ((measurable_pi_apply b).comp measurable_fst)
      have hy : Measurable (fun p : (Fin M₂ → (Fin L → ℝ)) × (Fin L → ℝ) =>
          rawCode L M₂ hL0 p.1 a + p.2) := hxa.add measurable_snd
      have hdist : ∀ (f₁ f₂ : (Fin M₂ → (Fin L → ℝ)) × (Fin L → ℝ) → Fin L → ℝ),
          Measurable f₁ → Measurable f₂ → Measurable (fun p => distSq (f₁ p) (f₂ p)) :=
        fun f₁ f₂ hf₁ hf₂ => by
          unfold distSq
          refine Finset.measurable_sum Finset.univ fun i _ => ?_
          exact (((measurable_pi_apply i).comp hf₁).sub ((measurable_pi_apply i).comp hf₂)).pow_const 2
      have hT_meas : MeasurableSet T :=
        ((hxa.prodMk measurable_snd) (measurableSet_goodNoise_uncurry L)).inter
          (measurableSet_le (hdist _ _ hy hxb) (hdist _ _ hy hxa))
      have heq : (fun G : Fin M₂ → (Fin L → ℝ) =>
          ∫⁻ z, Set.indicator {z | goodNoise L (rawCode L M₂ hL0 G a) z ∧
            distSq (rawCode L M₂ hL0 G a + z) (rawCode L M₂ hL0 G b) ≤
              distSq (rawCode L M₂ hL0 G a + z) (rawCode L M₂ hL0 G a)} 1 z ∂(stdGauss L)) =
          fun G => ∫⁻ z, T.indicator 1 (G, z) ∂(stdGauss L) := by
        funext G
        refine lintegral_congr fun z => ?_
        by_cases h : (G, z) ∈ T
        · have hz : z ∈ {z | goodNoise L (rawCode L M₂ hL0 G a) z ∧
              distSq (rawCode L M₂ hL0 G a + z) (rawCode L M₂ hL0 G b) ≤
                distSq (rawCode L M₂ hL0 G a + z) (rawCode L M₂ hL0 G a)} := h
          simp only [Set.indicator, hz, h, ↓reduceIte, Pi.one_apply]
        · have hz : z ∉ {z | goodNoise L (rawCode L M₂ hL0 G a) z ∧
              distSq (rawCode L M₂ hL0 G a + z) (rawCode L M₂ hL0 G b) ≤
                distSq (rawCode L M₂ hL0 G a + z) (rawCode L M₂ hL0 G a)} := h
          simp only [Set.indicator, hz, h, ↓reduceIte]
      rw [heq]
      exact (measurable_const.indicator hT_meas).lintegral_prod_right'
    have hlint := lintegral_mono (μ := codeLaw L M₂) hpt2
    rw [lintegral_add_left measurable_const, lintegral_const, measure_univ, mul_one,
      lintegral_finsetSum _ hcomp_meas] at hlint
    have hsum_le : ∑ b ∈ Finset.univ.erase a,
        ∫⁻ G, ∫⁻ z, Set.indicator {z | goodNoise L (rawCode L M₂ hL0 G a) z ∧
          distSq (rawCode L M₂ hL0 G a + z) (rawCode L M₂ hL0 G b) ≤
            distSq (rawCode L M₂ hL0 G a + z) (rawCode L M₂ hL0 G a)} 1 z
          ∂(stdGauss L) ∂(codeLaw L M₂) ≤
        ((M₂ : ℕ) : ℝ≥0∞) * ENNReal.ofReal capBound := by
      have h1 : ∑ b ∈ Finset.univ.erase a,
          ∫⁻ G, ∫⁻ z, Set.indicator {z | goodNoise L (rawCode L M₂ hL0 G a) z ∧
            distSq (rawCode L M₂ hL0 G a + z) (rawCode L M₂ hL0 G b) ≤
              distSq (rawCode L M₂ hL0 G a + z) (rawCode L M₂ hL0 G a)} 1 z
            ∂(stdGauss L) ∂(codeLaw L M₂) ≤
          ∑ _b ∈ Finset.univ.erase a, ENNReal.ofReal capBound :=
        Finset.sum_le_sum fun b hb => lintegral_competitor_le hL16 (Finset.mem_erase.mp hb).1
      refine le_trans h1 ?_
      rw [Finset.sum_const, nsmul_eq_mul, Finset.card_erase_of_mem (Finset.mem_univ a),
        Finset.card_fin]
      exact mul_le_mul_left (Nat.cast_le.mpr (Nat.sub_le M₂ 1)) _
    have hcap_nn : 0 ≤ capBound := by
      have htau := capTau_bounds hL16
      have h1τ : 0 ≤ 1 - (capTau L) ^ 2 := by nlinarith [htau.1, htau.2.1]
      exact mul_nonneg (by positivity) (Real.rpow_nonneg h1τ _)
    have hbad_nn : 0 ≤ badBound := by positivity
    calc ∫⁻ G, rawErrProb (rawCode L M₂ hL0 G) a ∂(codeLaw L M₂)
        ≤ ENNReal.ofReal badBound + ((M₂ : ℕ) : ℝ≥0∞) * ENNReal.ofReal capBound :=
          le_trans hlint (add_le_add le_rfl hsum_le)
      _ = ENNReal.ofReal (badBound + (M₂ : ℝ) * capBound) := by
          rw [← ENNReal.ofReal_natCast M₂, ← ENNReal.ofReal_mul (Nat.cast_nonneg M₂),
            ← ENNReal.ofReal_add hbad_nn (mul_nonneg (Nat.cast_nonneg M₂) hcap_nn)]
      _ ≤ ENNReal.ofReal eps := ENNReal.ofReal_le_ofReal (spherical_error_budget hL)
  -- Step 2: Average over all `a : Fin M₂` and extract a good deterministic realization `G₀`.
  have hrawErrProb_meas : ∀ a : Fin M₂,
      Measurable (fun G : Fin M₂ → (Fin L → ℝ) => rawErrProb (rawCode L M₂ hL0 G) a) := by
    intro a
    let T : Set ((Fin M₂ → (Fin L → ℝ)) × (Fin L → ℝ)) :=
      {p | rawErr (rawCode L M₂ hL0 p.1) a p.2}
    have hxa : ∀ c : Fin M₂, Measurable (fun p : (Fin M₂ → (Fin L → ℝ)) × (Fin L → ℝ) =>
        rawCode L M₂ hL0 p.1 c) := fun c =>
      (measurable_normToSphere L hL0).comp ((measurable_pi_apply c).comp measurable_fst)
    have hy : Measurable (fun p : (Fin M₂ → (Fin L → ℝ)) × (Fin L → ℝ) =>
        rawCode L M₂ hL0 p.1 a + p.2) := (hxa a).add measurable_snd
    have hdist : ∀ (f₁ f₂ : (Fin M₂ → (Fin L → ℝ)) × (Fin L → ℝ) → Fin L → ℝ),
        Measurable f₁ → Measurable f₂ → Measurable (fun p => distSq (f₁ p) (f₂ p)) :=
      fun f₁ f₂ hf₁ hf₂ => by
        unfold distSq
        refine Finset.measurable_sum Finset.univ fun i _ => ?_
        exact (((measurable_pi_apply i).comp hf₁).sub ((measurable_pi_apply i).comp hf₂)).pow_const 2
    have hT_eq : T = ⋃ b ∈ Finset.univ.erase a,
        {p : (Fin M₂ → (Fin L → ℝ)) × (Fin L → ℝ) |
          distSq (rawCode L M₂ hL0 p.1 a + p.2) (rawCode L M₂ hL0 p.1 b) ≤
            distSq (rawCode L M₂ hL0 p.1 a + p.2) (rawCode L M₂ hL0 p.1 a)} := by
      ext p
      simp [T, rawErr, Finset.mem_erase]
    have hT_meas : MeasurableSet T := by
      rw [hT_eq]
      exact Finset.measurableSet_biUnion _ fun b _ =>
        measurableSet_le (hdist _ _ hy (hxa b)) (hdist _ _ hy (hxa a))
    have heq : (fun G : Fin M₂ → (Fin L → ℝ) => rawErrProb (rawCode L M₂ hL0 G) a) =
        fun G => ∫⁻ z, T.indicator 1 (G, z) ∂(stdGauss L) := by
      funext G
      have hslice_meas : MeasurableSet {z | rawErr (rawCode L M₂ hL0 G) a z} :=
        (measurable_const.prodMk measurable_id) hT_meas
      have hind : (fun z => T.indicator (1 : ((Fin M₂ → (Fin L → ℝ)) × (Fin L → ℝ)) → ℝ≥0∞) (G, z)) =
          {z | rawErr (rawCode L M₂ hL0 G) a z}.indicator (1 : (Fin L → ℝ) → ℝ≥0∞) := by
        funext z
        by_cases h : rawErr (rawCode L M₂ hL0 G) a z <;> simp [T, h]
      rw [hind, lintegral_indicator_one hslice_meas]
      rfl
    rw [heq]
    exact (measurable_const.indicator hT_meas).lintegral_prod_right'
  have hsum_int :
      ∫⁻ G, (∑ a : Fin M₂, rawErrProb (rawCode L M₂ hL0 G) a) ∂(codeLaw L M₂) ≤
        (M₂ : ℝ≥0∞) * ENNReal.ofReal eps := by
    rw [lintegral_finsetSum _ (fun a _ => hrawErrProb_meas a)]
    calc ∑ a : Fin M₂, ∫⁻ G, rawErrProb (rawCode L M₂ hL0 G) a ∂(codeLaw L M₂)
        ≤ ∑ _a : Fin M₂, ENNReal.ofReal eps := Finset.sum_le_sum fun a _ => hexp_a a
      _ = (M₂ : ℝ≥0∞) * ENNReal.ofReal eps := by simp
  have hexists_G₀ : ∃ G₀ : Fin M₂ → (Fin L → ℝ),
      ∑ a : Fin M₂, rawErrProb (rawCode L M₂ hL0 G₀) a ≤ (M₂ : ℝ≥0∞) * ENNReal.ofReal eps := by
    by_contra hall
    have hgt : ∀ G : Fin M₂ → (Fin L → ℝ),
        (M₂ : ℝ≥0∞) * ENNReal.ofReal eps < ∑ a : Fin M₂, rawErrProb (rawCode L M₂ hL0 G) a := by
      intro G
      by_contra hle
      exact hall ⟨G, le_of_not_gt hle⟩
    -- Use `codeLaw` is a probability measure: if `f G > c` everywhere and `c < ⊤`,
    -- then `∫⁻ f > c` (since `f - c > 0` everywhere, or directly via countable union of `f ≥ c + 1/(n+1)`).
    have hc_ne_top : (M₂ : ℝ≥0∞) * ENNReal.ofReal eps ≠ ⊤ :=
      ENNReal.mul_ne_top (ENNReal.natCast_ne_top M₂) ENNReal.ofReal_ne_top
    let f : (Fin M₂ → (Fin L → ℝ)) → ℝ≥0∞ :=
      fun G => ∑ a : Fin M₂, rawErrProb (rawCode L M₂ hL0 G) a
    let c : ℝ≥0∞ := (M₂ : ℝ≥0∞) * ENNReal.ofReal eps
    have hpos_meas : ∃ n : ℕ, 0 < (codeLaw L M₂)
        {G | c + ENNReal.ofReal (1 / ((n : ℝ) + 1)) ≤ f G} := by
      by_contra hnone
      have hzero : ∀ n : ℕ, (codeLaw L M₂)
          {G | c + ENNReal.ofReal (1 / ((n : ℝ) + 1)) ≤ f G} = 0 := by
        intro n
        by_contra hne
        exact hnone ⟨n, pos_iff_ne_zero.mpr hne⟩
      have hunion_univ : (⋃ n : ℕ, {G | c + ENNReal.ofReal (1 / ((n : ℝ) + 1)) ≤ f G}) = Set.univ := by
        ext G
        simp only [Set.mem_iUnion, Set.mem_setOf_eq, Set.mem_univ, iff_true]
        have hlt := hgt G
        have hdiff_pos : 0 < (f G - c).toReal ∨ f G = ⊤ := by
          by_cases htop : f G = ⊤
          · exact Or.inr htop
          · left
            have hsub_pos : 0 < f G - c := tsub_pos_of_lt hlt
            exact ENNReal.toReal_pos hsub_pos.ne' (ne_top_of_le_ne_top htop tsub_le_self)
        rcases hdiff_pos with hpos | htop
        · obtain ⟨n, hn⟩ := exists_nat_one_div_lt hpos
          refine ⟨n, ?_⟩
          have h1 : ENNReal.ofReal (1 / ((n : ℝ) + 1)) ≤ f G - c := by
            rw [← ENNReal.ofReal_toReal (ne_top_of_le_ne_top
              (by
                intro hft
                exact absurd hft (by
                  have : f G ≤ M₂ := by
                    calc f G = ∑ a : Fin M₂, rawErrProb (rawCode L M₂ hL0 G) a := rfl
                      _ ≤ ∑ _a : Fin M₂, (1 : ℝ≥0∞) := Finset.sum_le_sum fun _ _ => prob_le_one
                      _ = M₂ := by simp
                  exact ne_top_of_le_ne_top (ENNReal.natCast_ne_top M₂) this)) tsub_le_self)]
            exact ENNReal.ofReal_le_ofReal hn.le
          exact le_trans (add_le_add le_rfl h1) (add_tsub_cancel_of_le hlt.le).le
        · exact ⟨0, by rw [htop]; exact le_top⟩
      have h1 : (codeLaw L M₂) Set.univ = 0 := by
        rw [← hunion_univ]
        exact measure_iUnion_null hzero
      rw [measure_univ] at h1
      exact one_ne_zero h1
    obtain ⟨n, hn_pos⟩ := hpos_meas
    let A := {G | c + ENNReal.ofReal (1 / ((n : ℝ) + 1)) ≤ f G}
    have hf_meas : Measurable f := Finset.measurable_sum Finset.univ fun a _ => hrawErrProb_meas a
    have hA_meas : MeasurableSet A := measurableSet_le measurable_const hf_meas
    have hlow : c + ENNReal.ofReal (1 / ((n : ℝ) + 1)) * (codeLaw L M₂) A ≤
        ∫⁻ G, f G ∂(codeLaw L M₂) := by
      have hsplit : ∫⁻ G, f G ∂(codeLaw L M₂) =
          (∫⁻ G in A, f G ∂(codeLaw L M₂)) + ∫⁻ G in Aᶜ, f G ∂(codeLaw L M₂) :=
        (lintegral_add_compl f hA_meas).symm
      rw [hsplit]
      have h1 : (c + ENNReal.ofReal (1 / ((n : ℝ) + 1))) * (codeLaw L M₂) A ≤
          ∫⁻ G in A, f G ∂(codeLaw L M₂) := by
        calc (c + ENNReal.ofReal (1 / ((n : ℝ) + 1))) * (codeLaw L M₂) A
            = ∫⁻ _ in A, (c + ENNReal.ofReal (1 / ((n : ℝ) + 1))) ∂(codeLaw L M₂) := by
              rw [setLIntegral_const]
          _ ≤ ∫⁻ G in A, f G ∂(codeLaw L M₂) :=
              setLIntegral_mono_ae hf_meas.aemeasurable (ae_of_all _ fun G hG => hG)
      have h2 : c * (codeLaw L M₂) Aᶜ ≤ ∫⁻ G in Aᶜ, f G ∂(codeLaw L M₂) := by
        calc c * (codeLaw L M₂) Aᶜ
            = ∫⁻ _ in Aᶜ, c ∂(codeLaw L M₂) := by rw [setLIntegral_const]
          _ ≤ ∫⁻ G in Aᶜ, f G ∂(codeLaw L M₂) :=
              setLIntegral_mono_ae hf_meas.aemeasurable (ae_of_all _ fun G _ => (hgt G).le)
      have hadd := add_le_add h1 h2
      have hcomb : (c + ENNReal.ofReal (1 / ((n : ℝ) + 1))) * (codeLaw L M₂) A +
          c * (codeLaw L M₂) Aᶜ =
          c + ENNReal.ofReal (1 / ((n : ℝ) + 1)) * (codeLaw L M₂) A := by
        rw [add_mul, add_right_comm, ← mul_add, measure_add_measure_compl hA_meas, measure_univ,
          mul_one]
      rwa [hcomb] at hadd
    have hdelta_pos : 0 < ENNReal.ofReal (1 / ((n : ℝ) + 1)) * (codeLaw L M₂) A :=
      ENNReal.mul_pos (ENNReal.ofReal_pos.mpr (by positivity)).ne' hn_pos.ne'
    have hstrict : c < c + ENNReal.ofReal (1 / ((n : ℝ) + 1)) * (codeLaw L M₂) A :=
      ENNReal.lt_add_right hc_ne_top hdelta_pos.ne'
    exact absurd (le_trans hlow hsum_int) (not_le_of_gt hstrict)
  obtain ⟨G₀, hG₀⟩ := hexists_G₀
  -- Step 3: Retain the first `2^k` indices of `goodSet`, in index order. Each of them has
  -- error at most `2 eps` in `rawCode G₀`.
  let X₀ := rawCode L M₂ hL0 G₀
  let goodSet : Finset (Fin M₂) :=
    Finset.univ.filter (fun a : Fin M₂ => rawErrProb X₀ a ≤ ENNReal.ofReal (2 * eps))
  have hcard_ge : 2 ^ k ≤ goodSet.card := by
    by_contra hlt
    have hcard_lt : goodSet.card < 2 ^ k := lt_of_not_ge hlt
    let badSet : Finset (Fin M₂) := Finset.univ \ goodSet
    have hbad_gt : 2 ^ k < badSet.card := by
      have hsum_card : goodSet.card + badSet.card = M₂ := by
        have h1 := Finset.card_sdiff_add_card_eq_card (Finset.subset_univ goodSet)
        simpa [badSet, add_comm] using h1
      have hM₂_eq : M₂ = 2 ^ k + 2 ^ k := by
        dsimp only [M₂]
        rw [pow_succ]
        ring
      omega
    have hsum_bad : (badSet.card : ℝ≥0∞) * ENNReal.ofReal (2 * eps) <
        ∑ a ∈ badSet, rawErrProb X₀ a := by
      have hbad_ne : badSet.Nonempty := Finset.card_pos.mp (by omega)
      have hlt_each : ∀ a ∈ badSet, ENNReal.ofReal (2 * eps) < rawErrProb X₀ a := by
        intro a ha
        have hnot : a ∉ goodSet := (Finset.mem_sdiff.mp ha).2
        simp only [goodSet, Finset.mem_filter, Finset.mem_univ, true_and] at hnot
        exact lt_of_not_ge hnot
      -- Since `badSet` is nonempty and every term is strictly larger than a finite constant, the sum is strictly larger.
      obtain ⟨a₀, ha₀⟩ := hbad_ne
      rw [← Finset.add_sum_erase _ _ ha₀]
      have hrest : ((badSet.erase a₀).card : ℝ≥0∞) * ENNReal.ofReal (2 * eps) ≤
          ∑ a ∈ badSet.erase a₀, rawErrProb X₀ a := by
        calc ((badSet.erase a₀).card : ℝ≥0∞) * ENNReal.ofReal (2 * eps)
            = ∑ _a ∈ badSet.erase a₀, ENNReal.ofReal (2 * eps) := by simp
          _ ≤ ∑ a ∈ badSet.erase a₀, rawErrProb X₀ a :=
              Finset.sum_le_sum fun a ha => (hlt_each a (Finset.mem_of_mem_erase ha)).le
      have hcard_split : (badSet.card : ℝ≥0∞) * ENNReal.ofReal (2 * eps) =
          ENNReal.ofReal (2 * eps) + ((badSet.erase a₀).card : ℝ≥0∞) * ENNReal.ofReal (2 * eps) := by
        have hc : badSet.card = 1 + (badSet.erase a₀).card := by
          have := Finset.card_erase_add_one ha₀
          omega
        rw [hc, Nat.cast_add, Nat.cast_one, add_mul, one_mul]
      rw [hcard_split]
      exact ENNReal.add_lt_add_of_lt_of_le
        (ENNReal.mul_ne_top (ENNReal.natCast_ne_top _) ENNReal.ofReal_ne_top)
        (hlt_each a₀ ha₀) hrest
    have hbad_le_all : ∑ a ∈ badSet, rawErrProb X₀ a ≤ ∑ a : Fin M₂, rawErrProb X₀ a :=
      Finset.sum_le_univ_sum_of_nonneg fun _ => zero_le
    have hM₂_le_bad : (M₂ : ℝ≥0∞) * ENNReal.ofReal eps ≤
        (badSet.card : ℝ≥0∞) * ENNReal.ofReal (2 * eps) := by
      have h2k_le : (2 ^ k : ℝ≥0∞) ≤ (badSet.card : ℝ≥0∞) := by
        simpa [Nat.cast_pow, Nat.cast_ofNat] using (Nat.cast_le (α := ℝ≥0∞)).mpr (le_of_lt hbad_gt)
      have hM₂_split : (M₂ : ℝ≥0∞) * ENNReal.ofReal eps =
          (2 ^ k : ℝ≥0∞) * ENNReal.ofReal (2 * eps) := by
        have hM₂_cast : (M₂ : ℝ≥0∞) = (2 ^ k : ℝ≥0∞) * 2 := by
          dsimp only [M₂]
          rw [pow_succ, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]
        rw [hM₂_cast, mul_assoc, ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 2), ENNReal.ofReal_ofNat]
      rw [hM₂_split]
      exact mul_le_mul_left h2k_le _
    have hcontra := lt_of_le_of_lt hM₂_le_bad (lt_of_lt_of_le hsum_bad (le_trans hbad_le_all hG₀))
    exact lt_irrefl _ hcontra
  -- Pick `2^k` codewords from `goodSet` via its canonical order embedding.
  let emb : Fin (2 ^ k) → Fin M₂ := fun i =>
    goodSet.orderEmbOfFin rfl (Fin.castLE hcard_ge i)
  have hemb_inj : Function.Injective emb := by
    intro i j hij
    have h2 : Fin.castLE hcard_ge i = Fin.castLE hcard_ge j :=
      (goodSet.orderEmbOfFin rfl).injective hij
    exact Fin.ext (by simpa using congrArg Fin.val h2)
  have hemb_mem : ∀ i : Fin (2 ^ k), emb i ∈ goodSet := fun i =>
    Finset.orderEmbOfFin_mem goodSet rfl (Fin.castLE hcard_ge i)
  let X₁ : Fin (2 ^ k) → (Fin L → ℝ) := fun i => X₀ (emb i)
  have h2eps_eq : 2 * eps = Real.exp (-Real.sqrt (L : ℝ) / 32) := by
    dsimp only [eps]
    ring
  have h2eps_lt1 : 2 * eps < 1 := by
    rw [h2eps_eq]
    exact Real.exp_lt_one_iff.mpr (by
      have : 0 < Real.sqrt (L : ℝ) := Real.sqrt_pos.mpr (Nat.cast_pos.mpr hL0)
      linarith)
  -- Deleting competitors cannot raise error; hence every retained codeword has error ≤ `2 eps < 1`.
  have hX₁_err : ∀ i : Fin (2 ^ k), rawErrProb X₁ i ≤ ENNReal.ofReal (2 * eps) := by
    intro i
    have hsub : {z | rawErr X₁ i z} ⊆ {z | rawErr X₀ (emb i) z} := by
      intro z ⟨j, hji, hbeat⟩
      exact ⟨emb j, fun h => hji (hemb_inj h), hbeat⟩
    have hgood_i : rawErrProb X₀ (emb i) ≤ ENNReal.ofReal (2 * eps) :=
      (Finset.mem_filter.mp (hemb_mem i)).2
    exact le_trans (measure_mono hsub) hgood_i
  -- Injectivity of `X₁` follows automatically from `rawErrProb X₁ i < 1`!
  have hX₁_inj : Function.Injective X₁ := by
    intro i j hij
    by_contra hne
    have hall : {z : Fin L → ℝ | rawErr X₁ i z} = Set.univ := by
      ext z
      simp only [Set.mem_setOf_eq, Set.mem_univ, iff_true]
      exact ⟨j, Ne.symm hne, by rw [hij]⟩
    have h1 : rawErrProb X₁ i = 1 := by
      unfold rawErrProb
      rw [hall, measure_univ]
    have hle := hX₁_err i
    rw [h1] at hle
    have hlt : ENNReal.ofReal (2 * eps) < 1 := by
      rw [← ENNReal.ofReal_one]
      exact ENNReal.ofReal_lt_ofReal_iff zero_lt_one |>.mpr h2eps_lt1
    exact absurd hle (not_le_of_gt hlt)
  let C : EqualEnergyCode L (2 ^ k) :=
    { codeword := X₁
      injective := hX₁_inj
      energy := fun i => normSq_normToSphere L hL0 (G₀ (emb i)) }
  refine ⟨C, fun s hs i => ?_⟩
  have hanti := serOf_antitoneOn_Ioi C i (by norm_num : (1 : ℝ) ∈ Set.Ioi 0)
    (lt_of_lt_of_le zero_lt_one hs) hs
  refine le_trans hanti ?_
  have hser1 : serOf C i 1 = (rawErrProb X₁ i).toReal := by
    unfold serOf rawErrProb
    congr 2
    ext z
    have hscale : scaleAdd (C.codeword i) z 1 = X₁ i + z := by
      funext t
      simp [scaleAdd, C, Real.sqrt_one]
    simp only [Set.mem_ofPred_eq, mlVoronoi, not_forall, rawErr]
    rw [hscale]
    constructor
    · intro ⟨j, hji, hnotlt⟩
      exact ⟨j, hji, le_of_not_gt hnotlt⟩
    · intro ⟨j, hji, hle⟩
      exact ⟨j, hji, not_lt_of_ge hle⟩
  rw [hser1, ← h2eps_eq]
  have hto := ENNReal.toReal_mono ENNReal.ofReal_ne_top (hX₁_err i)
  rwa [ENNReal.toReal_ofReal (by linarith)] at hto

end ErrorProbConvexity
