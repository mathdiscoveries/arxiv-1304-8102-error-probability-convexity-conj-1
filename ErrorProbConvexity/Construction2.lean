/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import ErrorProbConvexity.Construction1

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.SplitIfs

/-!
# Construction 2: Refutation of Decoded-Pair PEP Convexity Under Vanishing Maximal Error

Constructs the `D = m + 2` dimensional equal-energy auxiliary constellation of
`m + 2 = 2^r` points (`m = 2^r - 2`) on axes `e₀, e_*, e₁, …, e_m`:
- `i₀ = -u e₀ + h e_*`, `j₀ = u e₀ + h e_*`,
- `b_l = 2 u e_l + h' e_*` (`1 ≤ l ≤ m`),
with `u = √(2 log m)`, `h = √(D - u²)`, `h' = √(D - 4 u²)`.
Proves uniformly vanishing maximal auxiliary error `≤ 3 m^{-1/4}` on `[1, ∞)`,
exact algebraic characterization of `mlVoronoi` for `j₀` given `i₀`, strict PEP
increase `PEP(1) < PEP(16/9)` for the Cartesian product with the capacity-achieving
spherical code in `L = m³` dimensions, and non-convexity of `PEP` on `[1, ∞)` via
`antitoneOn_of_convexOn_bddAbove` (`refutation_max_error_pep_convexity`).
-/

@[expose] public section

namespace ErrorProbConvexity

open scoped BigOperators ENNReal NNReal
open MeasureTheory ProbabilityTheory Filter Topology

/-! ## Auxiliary Constellation Geometry (`D = m + 2`, `m ≥ 1024`) -/

lemma aux2_energy_ok {m : ℕ} (hm : 1024 ≤ m) :
    4 * (uParam m) ^ 2 ≤ ((m + 2 : ℕ) : ℝ) / 2 := by
  have hm_pos : (0 : ℝ) < (m : ℝ) := by positivity
  have hm1024 : (1024 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
  have hsqrt_ge : (32 : ℝ) ≤ Real.sqrt (m : ℝ) := by
    calc (32 : ℝ) = Real.sqrt (32 ^ 2) := (Real.sqrt_sq (by norm_num)).symm
      _ ≤ Real.sqrt (m : ℝ) := Real.sqrt_le_sqrt (by linarith)
  have hlog_le : Real.log (m : ℝ) ≤ 2 * Real.sqrt (m : ℝ) := by
    have hsq : (m : ℝ) = (Real.sqrt (m : ℝ)) ^ 2 := (Real.sq_sqrt hm_pos.le).symm
    have hlog_sq : Real.log (m : ℝ) = 2 * Real.log (Real.sqrt (m : ℝ)) := by
      conv_lhs => rw [hsq]
      rw [Real.log_pow]
      norm_num
    have h1 := Real.log_le_sub_one_of_pos (Real.sqrt_pos.mpr hm_pos)
    linarith
  rw [uParam_sq (by omega)]
  have hD : ((m + 2 : ℕ) : ℝ) = (m : ℝ) + 2 := by push_cast; rfl
  have hsq_m : (Real.sqrt (m : ℝ)) ^ 2 = (m : ℝ) := Real.sq_sqrt hm_pos.le
  rw [hD]
  nlinarith

/-- Codeword map for Construction 2's `D = m + 2` auxiliary constellation:
index `0` is `i₀ = -u e₀ + h e_*`, index `1` is `j₀ = u e₀ + h e_*`, and index
`2 + l` (`0 ≤ l < m`) is `b_(l+1) = 2 u e_(l+1) + h' e_*` (coordinate `0` is `e₀`,
coordinate `1` is `e_*`, coordinate `2 + l` is `e_(l+1)`). -/
noncomputable def auxWord2 (m : ℕ) (idx : Fin (m + 2)) : Fin (m + 2) → ℝ :=
  let D : ℝ := ((m + 2 : ℕ) : ℝ)
  let u := uParam m
  let h := Real.sqrt (D - u ^ 2)
  let h' := Real.sqrt (D - 4 * u ^ 2)
  fun t =>
    if idx.1 = 0 then
      if t.1 = 0 then -u else if t.1 = 1 then h else 0
    else if idx.1 = 1 then
      if t.1 = 0 then u else if t.1 = 1 then h else 0
    else
      if t.1 = idx.1 then 2 * u else if t.1 = 1 then h' else 0

lemma normSq_auxWord2 {m : ℕ} (hm : 1024 ≤ m) (idx : Fin (m + 2)) :
    normSq (auxWord2 m idx) = ((m + 2 : ℕ) : ℝ) := by
  let D : ℝ := ((m + 2 : ℕ) : ℝ)
  let u := uParam m
  have hok := aux2_energy_ok hm
  have hD_nn : 0 ≤ D := by positivity
  have h4 : 0 ≤ D - 4 * u ^ 2 := by linarith
  have h1 : 0 ≤ D - u ^ 2 := by have : 0 ≤ u ^ 2 := sq_nonneg u; linarith
  let t0 : Fin (m + 2) := ⟨0, by omega⟩
  let t1 : Fin (m + 2) := ⟨1, by omega⟩
  have ht01 : t0 ≠ t1 := by intro h; have : (0 : ℕ) = 1 := congrArg Fin.val h; omega
  by_cases h0 : idx.1 = 0
  · unfold normSq
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ t0),
      ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨ht01.symm, Finset.mem_univ t1⟩)]
    have hrest : ∑ t ∈ (Finset.univ.erase t0).erase t1, (auxWord2 m idx t) ^ 2 = 0 := by
      refine Finset.sum_eq_zero fun t ht => ?_
      have hne1 : t.1 ≠ 1 := fun heq => (Finset.mem_erase.mp ht).1 (Fin.ext heq)
      have hne0 : t.1 ≠ 0 := fun heq => (Finset.mem_erase.mp (Finset.mem_erase.mp ht).2).1 (Fin.ext heq)
      simp [-Fin.val_eq_zero_iff, auxWord2, h0, hne0, hne1]
    rw [hrest, add_zero]
    have hv0 : auxWord2 m idx t0 = -u := by simp [auxWord2, t0, h0, u]
    have hv1 : auxWord2 m idx t1 = Real.sqrt (D - u ^ 2) := by simp [auxWord2, t1, h0, D, u]
    rw [hv0, hv1, neg_sq, Real.sq_sqrt h1]
    ring
  · by_cases h1i : idx.1 = 1
    · unfold normSq
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ t0),
        ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨ht01.symm, Finset.mem_univ t1⟩)]
      have hrest : ∑ t ∈ (Finset.univ.erase t0).erase t1, (auxWord2 m idx t) ^ 2 = 0 := by
        refine Finset.sum_eq_zero fun t ht => ?_
        have hne1 : t.1 ≠ 1 := fun heq => (Finset.mem_erase.mp ht).1 (Fin.ext heq)
        have hne0 : t.1 ≠ 0 := fun heq => (Finset.mem_erase.mp (Finset.mem_erase.mp ht).2).1 (Fin.ext heq)
        simp [-Fin.val_eq_zero_iff, auxWord2, h0, h1i, hne0, hne1]
      rw [hrest, add_zero]
      have hv0 : auxWord2 m idx t0 = u := by simp [auxWord2, t0, h0, h1i, u]
      have hv1 : auxWord2 m idx t1 = Real.sqrt (D - u ^ 2) := by simp [auxWord2, t1, h0, h1i, D, u]
      rw [hv0, hv1, Real.sq_sqrt h1]
      ring
    · have ht_ne1 : idx ≠ t1 := fun h => h1i (congrArg Fin.val h)
      unfold normSq
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ idx),
        ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨ht_ne1.symm, Finset.mem_univ t1⟩)]
      have hrest : ∑ t ∈ (Finset.univ.erase idx).erase t1, (auxWord2 m idx t) ^ 2 = 0 := by
        refine Finset.sum_eq_zero fun t ht => ?_
        have hne1 : t.1 ≠ 1 := fun heq => (Finset.mem_erase.mp ht).1 (Fin.ext heq)
        have hnei : t.1 ≠ idx.1 := fun heq => (Finset.mem_erase.mp (Finset.mem_erase.mp ht).2).1 (Fin.ext heq)
        simp [auxWord2, h0, h1i, hnei, hne1]
      rw [hrest, add_zero]
      have hvi : auxWord2 m idx idx = 2 * u := by simp [auxWord2, h0, h1i, u]
      have hv1 : auxWord2 m idx t1 = Real.sqrt (D - 4 * u ^ 2) := by
        have h1ne : (1 : ℕ) ≠ idx.1 := Ne.symm h1i
        simp [auxWord2, t1, h0, h1i, h1ne, D, u]
      rw [hvi, hv1, mul_pow, Real.sq_sqrt h4]
      ring

lemma auxWord2_injective {m : ℕ} (hm : 1024 ≤ m) : Function.Injective (auxWord2 m) := by
  intro i j hij
  by_contra hne
  have hu_pos : 0 < uParam m := uParam_pos (by omega)
  let t0 : Fin (m + 2) := ⟨0, by omega⟩
  by_cases hi0 : i.1 = 0
  · by_cases hj1 : j.1 = 1
    · have hval := congrFun hij t0
      have hv1 : auxWord2 m i t0 = -uParam m := by simp [auxWord2, t0, hi0]
      have hv2 : auxWord2 m j t0 = uParam m := by simp [auxWord2, t0, hj1]
      linarith
    · have hj0 : j.1 ≠ 0 := fun h => hne (Fin.ext (by omega))
      have hval := congrFun hij j
      have hv1 : auxWord2 m i j = 0 := by simp [-Fin.val_eq_zero_iff, auxWord2, hi0, hj0, hj1]
      have hv2 : auxWord2 m j j = 2 * uParam m := by simp [auxWord2, hj0, hj1]
      linarith
  · by_cases hi1 : i.1 = 1
    · by_cases hj0 : j.1 = 0
      · have hval := congrFun hij t0
        have hv1 : auxWord2 m i t0 = uParam m := by simp [auxWord2, t0, hi0, hi1]
        have hv2 : auxWord2 m j t0 = -uParam m := by simp [auxWord2, t0, hj0]
        linarith
      · have hj1 : j.1 ≠ 1 := fun h => hne (Fin.ext (by omega))
        have hval := congrFun hij j
        have hv1 : auxWord2 m i j = 0 := by simp [-Fin.val_eq_zero_iff, auxWord2, hi0, hi1, hj0, hj1]
        have hv2 : auxWord2 m j j = 2 * uParam m := by simp [auxWord2, hj0, hj1]
        linarith
    · have hval := congrFun hij i
      have hv1 : auxWord2 m i i = 2 * uParam m := by simp [auxWord2, hi0, hi1]
      have hij_ne : i.1 ≠ j.1 := fun h => hne (Fin.ext h)
      have hv2 : auxWord2 m j i = 0 := by
        by_cases hj0 : j.1 = 0
        · simp [-Fin.val_eq_zero_iff, auxWord2, hj0, hi0, hi1]
        · by_cases hj1 : j.1 = 1
          · simp [-Fin.val_eq_zero_iff, auxWord2, hj0, hj1, hi0, hi1]
          · simp [-Fin.val_eq_zero_iff, auxWord2, hj0, hj1, hij_ne, hi1]
      linarith

/-- Construction 2's `D = m + 2` auxiliary equal-energy code (`m ≥ 1024`). -/
noncomputable def auxCode2 (m : ℕ) (hm : 1024 ≤ m) : EqualEnergyCode (m + 2) (m + 2) where
  codeword := auxWord2 m
  injective := auxWord2_injective hm
  energy := normSq_auxWord2 hm

lemma distSq_auxWord2_01 (m : ℕ) :
    distSq (auxWord2 m ⟨0, by omega⟩) (auxWord2 m ⟨1, by omega⟩) = 4 * (uParam m) ^ 2 := by
  let t0 : Fin (m + 2) := ⟨0, by omega⟩
  unfold distSq
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ t0)]
  have hrest : ∑ t ∈ Finset.univ.erase t0,
      (auxWord2 m ⟨0, by omega⟩ t - auxWord2 m ⟨1, by omega⟩ t) ^ 2 = 0 := by
    refine Finset.sum_eq_zero fun t ht => ?_
    have ht0 : t.1 ≠ 0 := fun h => (Finset.mem_erase.mp ht).1 (Fin.ext h)
    by_cases ht1 : t.1 = 1
    · simp [-Fin.val_eq_zero_iff, auxWord2, ht0, ht1]
    · simp [-Fin.val_eq_zero_iff, auxWord2, ht0, ht1]
  rw [hrest, add_zero]
  have hv : auxWord2 m ⟨0, by omega⟩ t0 - auxWord2 m ⟨1, by omega⟩ t0 = -2 * uParam m := by
    simp [auxWord2, t0]
    ring
  rw [hv]
  ring

lemma distSq_auxWord2_pole_b {m : ℕ} {p k : Fin (m + 2)}
    (hp : p.1 = 0 ∨ p.1 = 1) (hk : 2 ≤ k.1) :
    5 * (uParam m) ^ 2 ≤ distSq (auxWord2 m p) (auxWord2 m k) := by
  let t0 : Fin (m + 2) := ⟨0, by omega⟩
  have ht0k : t0 ≠ k := fun h => by have := congrArg Fin.val h; dsimp [t0] at this; omega
  have hk0 : k.1 ≠ 0 := by omega
  have hk1 : k.1 ≠ 1 := by omega
  have hsub : (auxWord2 m p t0 - auxWord2 m k t0) ^ 2 +
      (auxWord2 m p k - auxWord2 m k k) ^ 2 ≤ distSq (auxWord2 m p) (auxWord2 m k) := by
    unfold distSq
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ t0),
      ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨ht0k.symm, Finset.mem_univ k⟩)]
    have hnn : 0 ≤ ∑ t ∈ (Finset.univ.erase t0).erase k, (auxWord2 m p t - auxWord2 m k t) ^ 2 :=
      Finset.sum_nonneg fun _ _ => sq_nonneg _
    linarith
  have hv0 : (auxWord2 m p t0 - auxWord2 m k t0) ^ 2 = (uParam m) ^ 2 := by
    rcases hp with hp0 | hp1
    · simp [-Fin.val_eq_zero_iff, auxWord2, t0, hp0, hk0, hk0.symm, hk1]
    · simp [-Fin.val_eq_zero_iff, auxWord2, t0, hp1, hk0, hk0.symm, hk1]
  have hvk : (auxWord2 m p k - auxWord2 m k k) ^ 2 = 4 * (uParam m) ^ 2 := by
    rcases hp with hp0 | hp1
    · have h : auxWord2 m p k - auxWord2 m k k = -(2 * uParam m) := by
        simp [-Fin.val_eq_zero_iff, auxWord2, hp0, hk0, hk1]
      rw [h]; ring
    · have h : auxWord2 m p k - auxWord2 m k k = -(2 * uParam m) := by
        simp [-Fin.val_eq_zero_iff, auxWord2, hp1, hk0, hk1]
      rw [h]; ring
  linarith

lemma distSq_auxWord2_bb {m : ℕ} {k₁ k₂ : Fin (m + 2)}
    (hk₁ : 2 ≤ k₁.1) (hk₂ : 2 ≤ k₂.1) (hne : k₁ ≠ k₂) :
    distSq (auxWord2 m k₁) (auxWord2 m k₂) = 8 * (uParam m) ^ 2 := by
  have h10 : k₁.1 ≠ 0 := by omega
  have h11 : k₁.1 ≠ 1 := by omega
  have h20 : k₂.1 ≠ 0 := by omega
  have h21 : k₂.1 ≠ 1 := by omega
  have h12 : k₁.1 ≠ k₂.1 := fun h => hne (Fin.ext h)
  unfold distSq
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ k₁),
    ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨hne.symm, Finset.mem_univ k₂⟩)]
  have hrest : ∑ t ∈ (Finset.univ.erase k₁).erase k₂, (auxWord2 m k₁ t - auxWord2 m k₂ t) ^ 2 = 0 := by
    refine Finset.sum_eq_zero fun t ht => ?_
    have ht2 : t.1 ≠ k₂.1 := fun h => (Finset.mem_erase.mp ht).1 (Fin.ext h)
    have ht1 : t.1 ≠ k₁.1 := fun h => (Finset.mem_erase.mp (Finset.mem_erase.mp ht).2).1 (Fin.ext h)
    by_cases h1 : t.1 = 1
    · simp [-Fin.val_eq_zero_iff, auxWord2, h10, h11, h11.symm, h20, h21, h21.symm, ht1, ht2, h1]
    · simp [-Fin.val_eq_zero_iff, auxWord2, h10, h11, h20, h21, ht1, ht2, h1]
  rw [hrest, add_zero]
  have hv1 : auxWord2 m k₁ k₁ - auxWord2 m k₂ k₁ = 2 * uParam m := by
    simp [auxWord2, h10, h11, h20, h21, h12]
  have hv2 : auxWord2 m k₁ k₂ - auxWord2 m k₂ k₂ = -(2 * uParam m) := by
    simp [auxWord2, h10, h11, h20, h21, h12.symm]
  rw [hv1, hv2]
  ring

/-- Uniform maximal auxiliary error bound on `[1, ∞)` for Construction 2:
`serOf (auxCode2 m hm) i s ≤ 3 m^{-1/4}` for every codeword `i` and every `s ≥ 1`. -/
lemma serOf_auxCode2_le {m : ℕ} (hm : 1024 ≤ m) (i : Fin (m + 2)) {s : ℝ} (hs : 1 ≤ s) :
    serOf (auxCode2 m hm) i s ≤ 3 * (m : ℝ) ^ (-(1 : ℝ) / 4) := by
  have hm1 : 1 ≤ m := by omega
  have hm_pos : (0 : ℝ) < (m : ℝ) := by positivity
  have hm_ge1 : (1 : ℝ) ≤ (m : ℝ) := Nat.one_le_cast.mpr hm1
  have hs0 : 0 < s := by linarith
  have h1 : 1 ≤ Real.sqrt s := by rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt hs
  have hu_nn : 0 ≤ uParam m := Real.sqrt_nonneg _
  have hsum := serOf_le_sum_gaussTail (auxCode2 m hm) i hs0
  refine le_trans hsum ?_
  have hsplit : ∑ k ∈ Finset.univ.erase i,
      gaussTail (Real.sqrt s * Real.sqrt (distSq (auxWord2 m i) (auxWord2 m k)) / 2) =
      (∑ k ∈ (Finset.univ.erase i).filter (fun k => k.1 < 2),
        gaussTail (Real.sqrt s * Real.sqrt (distSq (auxWord2 m i) (auxWord2 m k)) / 2)) +
      (∑ k ∈ (Finset.univ.erase i).filter (fun k => ¬ k.1 < 2),
        gaussTail (Real.sqrt s * Real.sqrt (distSq (auxWord2 m i) (auxWord2 m k)) / 2)) :=
    (Finset.sum_filter_add_sum_filter_not _ _ _).symm
  change ∑ k ∈ Finset.univ.erase i,
      gaussTail (Real.sqrt s * Real.sqrt (distSq (auxWord2 m i) (auxWord2 m k)) / 2) ≤ _
  rw [hsplit]
  have htail_pole_b : ∀ p k : Fin (m + 2), (p.1 = 0 ∨ p.1 = 1) → 2 ≤ k.1 →
      gaussTail (Real.sqrt s * Real.sqrt (distSq (auxWord2 m p) (auxWord2 m k)) / 2) ≤
        (m : ℝ) ^ (-(5 : ℝ) / 4) := by
    intro p k hp hk
    have hd := distSq_auxWord2_pole_b hp hk
    have harg : (Real.sqrt 5 / 2) * uParam m ≤
        Real.sqrt s * Real.sqrt (distSq (auxWord2 m p) (auxWord2 m k)) / 2 := by
      have hsq : Real.sqrt 5 * uParam m ≤ Real.sqrt (distSq (auxWord2 m p) (auxWord2 m k)) := by
        have h5 : (Real.sqrt 5 * uParam m) ^ 2 = 5 * (uParam m) ^ 2 := by
          rw [mul_pow, Real.sq_sqrt (by norm_num)]
        calc Real.sqrt 5 * uParam m = Real.sqrt ((Real.sqrt 5 * uParam m) ^ 2) :=
              (Real.sqrt_sq (by positivity)).symm
          _ ≤ Real.sqrt (distSq (auxWord2 m p) (auxWord2 m k)) :=
              Real.sqrt_le_sqrt (by linarith)
      have hmul := mul_le_mul h1 hsq (mul_nonneg (Real.sqrt_nonneg 5) hu_nn) (by positivity)
      linarith
    calc gaussTail (Real.sqrt s * Real.sqrt (distSq (auxWord2 m p) (auxWord2 m k)) / 2)
        ≤ gaussTail ((Real.sqrt 5 / 2) * uParam m) := gaussTail_antitone harg
      _ ≤ (m : ℝ) ^ (-((Real.sqrt 5 / 2) ^ 2)) := gaussTail_mul_uParam_le hm1 (by positivity)
      _ = (m : ℝ) ^ (-(5 : ℝ) / 4) := by
          congr 1
          rw [div_pow, Real.sq_sqrt (by norm_num)]
          norm_num
  have hpow_le : (m : ℝ) ^ (-1 : ℝ) ≤ (m : ℝ) ^ (-(1 : ℝ) / 4) :=
    Real.rpow_le_rpow_of_exponent_le hm_ge1 (by norm_num)
  have hpow54_le : (m : ℝ) ^ (-(5 : ℝ) / 4) ≤ (m : ℝ) ^ (-(1 : ℝ) / 4) :=
    Real.rpow_le_rpow_of_exponent_le hm_ge1 (by norm_num)
  have hm_mul54 : (m : ℝ) * (m : ℝ) ^ (-(5 : ℝ) / 4) = (m : ℝ) ^ (-(1 : ℝ) / 4) := by
    rw [show (m : ℝ) * (m : ℝ) ^ (-(5 : ℝ) / 4) =
      (m : ℝ) ^ (1 : ℝ) * (m : ℝ) ^ (-(5 : ℝ) / 4) by rw [Real.rpow_one],
      ← Real.rpow_add hm_pos]
    norm_num
  have hm_mul2 : (m : ℝ) * (m : ℝ) ^ (-2 : ℝ) = (m : ℝ) ^ (-1 : ℝ) := by
    rw [show (m : ℝ) * (m : ℝ) ^ (-2 : ℝ) =
      (m : ℝ) ^ (1 : ℝ) * (m : ℝ) ^ (-2 : ℝ) by rw [Real.rpow_one],
      ← Real.rpow_add hm_pos]
    norm_num
  have hcard_lt2 : ((Finset.univ.erase i).filter (fun k : Fin (m + 2) => k.1 < 2)).card ≤ 2 := by
    have hsub : (Finset.univ.erase i).filter (fun k : Fin (m + 2) => k.1 < 2) ⊆
        ({⟨0, by omega⟩, ⟨1, by omega⟩} : Finset (Fin (m + 2))) := by
      intro k hk
      have hk2 : k.1 < 2 := (Finset.mem_filter.mp hk).2
      simp only [Finset.mem_insert, Finset.mem_singleton]
      have : k.1 = 0 ∨ k.1 = 1 := by omega
      rcases this with h | h
      · exact Or.inl (Fin.ext h)
      · exact Or.inr (Fin.ext h)
    calc ((Finset.univ.erase i).filter (fun k : Fin (m + 2) => k.1 < 2)).card
        ≤ ({⟨0, by omega⟩, ⟨1, by omega⟩} : Finset (Fin (m + 2))).card := Finset.card_le_card hsub
      _ ≤ 2 := Finset.card_le_two
  have hcard_ge2 : ((Finset.univ.erase i).filter (fun k : Fin (m + 2) => ¬ k.1 < 2)).card ≤ m := by
    have hsub : (Finset.univ.erase i).filter (fun k : Fin (m + 2) => ¬ k.1 < 2) ⊆
        Finset.univ.image (fun l : Fin m => (⟨l.1 + 2, by omega⟩ : Fin (m + 2))) := by
      intro k hk
      have hk2 : 2 ≤ k.1 := not_lt.mp (Finset.mem_filter.mp hk).2
      refine Finset.mem_image.mpr ⟨⟨k.1 - 2, by omega⟩, Finset.mem_univ _, ?_⟩
      ext; dsimp; omega
    calc ((Finset.univ.erase i).filter (fun k : Fin (m + 2) => ¬ k.1 < 2)).card
        ≤ (Finset.univ.image (fun l : Fin m => (⟨l.1 + 2, by omega⟩ : Fin (m + 2)))).card :=
          Finset.card_le_card hsub
      _ ≤ (Finset.univ : Finset (Fin m)).card := Finset.card_image_le
      _ = m := Finset.card_fin m
  by_cases hi2 : i.1 < 2
  · have hip : i.1 = 0 ∨ i.1 = 1 := by omega
    have hpart1 : ∑ k ∈ (Finset.univ.erase i).filter (fun k => k.1 < 2),
        gaussTail (Real.sqrt s * Real.sqrt (distSq (auxWord2 m i) (auxWord2 m k)) / 2) ≤
        2 * (m : ℝ) ^ (-1 : ℝ) := by
      have heach : ∀ k ∈ (Finset.univ.erase i).filter (fun k => k.1 < 2),
          gaussTail (Real.sqrt s * Real.sqrt (distSq (auxWord2 m i) (auxWord2 m k)) / 2) ≤
            (m : ℝ) ^ (-1 : ℝ) := by
        intro k hk
        have hki : k ≠ i := (Finset.mem_erase.mp (Finset.mem_filter.mp hk).1).1
        have hk2 : k.1 < 2 := (Finset.mem_filter.mp hk).2
        have hdist : distSq (auxWord2 m i) (auxWord2 m k) = 4 * (uParam m) ^ 2 := by
          rcases hip with hi0 | hi1
          · have hk1 : k.1 = 1 := by
              have : k.1 ≠ i.1 := fun h => hki (Fin.ext h)
              omega
            have hi_eq : i = ⟨0, by omega⟩ := Fin.ext hi0
            have hk_eq : k = ⟨1, by omega⟩ := Fin.ext hk1
            rw [hi_eq, hk_eq, distSq_auxWord2_01]
          · have hk0 : k.1 = 0 := by
              have : k.1 ≠ i.1 := fun h => hki (Fin.ext h)
              omega
            have hi_eq : i = ⟨1, by omega⟩ := Fin.ext hi1
            have hk_eq : k = ⟨0, by omega⟩ := Fin.ext hk0
            rw [hi_eq, hk_eq, distSq_symm, distSq_auxWord2_01]
        rw [hdist]
        have hsq : Real.sqrt (4 * (uParam m) ^ 2) = 2 * uParam m := by
          have : 4 * (uParam m) ^ 2 = (2 * uParam m) ^ 2 := by ring
          rw [this, Real.sqrt_sq (by positivity)]
        rw [hsq]
        have harg : 1 * uParam m ≤ Real.sqrt s * (2 * uParam m) / 2 := by nlinarith
        calc gaussTail (Real.sqrt s * (2 * uParam m) / 2)
            ≤ gaussTail (1 * uParam m) := gaussTail_antitone harg
          _ ≤ (m : ℝ) ^ (-(1 : ℝ) ^ 2) := gaussTail_mul_uParam_le hm1 (by norm_num)
          _ = (m : ℝ) ^ (-1 : ℝ) := by norm_num
      calc _ ≤ ∑ _k ∈ (Finset.univ.erase i).filter (fun k => k.1 < 2), (m : ℝ) ^ (-1 : ℝ) :=
            Finset.sum_le_sum heach
        _ = (((Finset.univ.erase i).filter (fun k => k.1 < 2)).card : ℝ) * (m : ℝ) ^ (-1 : ℝ) := by simp
        _ ≤ 2 * (m : ℝ) ^ (-1 : ℝ) :=
            mul_le_mul_of_nonneg_right (by exact_mod_cast hcard_lt2) (by positivity)
    have hpart2 : ∑ k ∈ (Finset.univ.erase i).filter (fun k => ¬ k.1 < 2),
        gaussTail (Real.sqrt s * Real.sqrt (distSq (auxWord2 m i) (auxWord2 m k)) / 2) ≤
        (m : ℝ) ^ (-(1 : ℝ) / 4) := by
      calc _ ≤ ∑ _k ∈ (Finset.univ.erase i).filter (fun k => ¬ k.1 < 2), (m : ℝ) ^ (-(5 : ℝ) / 4) :=
            Finset.sum_le_sum fun k hk => htail_pole_b i k hip (not_lt.mp (Finset.mem_filter.mp hk).2)
        _ = (((Finset.univ.erase i).filter (fun k => ¬ k.1 < 2)).card : ℝ) * (m : ℝ) ^ (-(5 : ℝ) / 4) := by simp
        _ ≤ (m : ℝ) * (m : ℝ) ^ (-(5 : ℝ) / 4) :=
            mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hcard_ge2) (by positivity)
        _ = (m : ℝ) ^ (-(1 : ℝ) / 4) := hm_mul54
    linarith
  · have hi_ge2 : 2 ≤ i.1 := not_lt.mp hi2
    have hpart1 : ∑ k ∈ (Finset.univ.erase i).filter (fun k => k.1 < 2),
        gaussTail (Real.sqrt s * Real.sqrt (distSq (auxWord2 m i) (auxWord2 m k)) / 2) ≤
        2 * (m : ℝ) ^ (-(5 : ℝ) / 4) := by
      have heach : ∀ k ∈ (Finset.univ.erase i).filter (fun k => k.1 < 2),
          gaussTail (Real.sqrt s * Real.sqrt (distSq (auxWord2 m i) (auxWord2 m k)) / 2) ≤
            (m : ℝ) ^ (-(5 : ℝ) / 4) := by
        intro k hk
        have hk2 : k.1 < 2 := (Finset.mem_filter.mp hk).2
        rw [distSq_symm]
        exact htail_pole_b k i (by omega) hi_ge2
      calc _ ≤ ∑ _k ∈ (Finset.univ.erase i).filter (fun k => k.1 < 2), (m : ℝ) ^ (-(5 : ℝ) / 4) :=
            Finset.sum_le_sum heach
        _ = (((Finset.univ.erase i).filter (fun k => k.1 < 2)).card : ℝ) * (m : ℝ) ^ (-(5 : ℝ) / 4) := by simp
        _ ≤ 2 * (m : ℝ) ^ (-(5 : ℝ) / 4) :=
            mul_le_mul_of_nonneg_right (by exact_mod_cast hcard_lt2) (by positivity)
    have hpart2 : ∑ k ∈ (Finset.univ.erase i).filter (fun k => ¬ k.1 < 2),
        gaussTail (Real.sqrt s * Real.sqrt (distSq (auxWord2 m i) (auxWord2 m k)) / 2) ≤
        (m : ℝ) ^ (-1 : ℝ) := by
      have heach : ∀ k ∈ (Finset.univ.erase i).filter (fun k => ¬ k.1 < 2),
          gaussTail (Real.sqrt s * Real.sqrt (distSq (auxWord2 m i) (auxWord2 m k)) / 2) ≤
            (m : ℝ) ^ (-2 : ℝ) := by
        intro k hk
        have hki : k ≠ i := (Finset.mem_erase.mp (Finset.mem_filter.mp hk).1).1
        have hk_ge2 : 2 ≤ k.1 := not_lt.mp (Finset.mem_filter.mp hk).2
        rw [distSq_auxWord2_bb hi_ge2 hk_ge2 hki.symm]
        have hsq : Real.sqrt (8 * (uParam m) ^ 2) = 2 * Real.sqrt 2 * uParam m := by
          have : 8 * (uParam m) ^ 2 = (2 * Real.sqrt 2 * uParam m) ^ 2 := by
            rw [mul_pow, mul_pow, Real.sq_sqrt (by norm_num)]; ring
          rw [this, Real.sqrt_sq (by positivity)]
        rw [hsq]
        have harg : Real.sqrt 2 * uParam m ≤ Real.sqrt s * (2 * Real.sqrt 2 * uParam m) / 2 := by
          have hmul := mul_le_mul_of_nonneg_right h1 (mul_nonneg (Real.sqrt_nonneg 2) hu_nn)
          linarith
        calc gaussTail (Real.sqrt s * (2 * Real.sqrt 2 * uParam m) / 2)
            ≤ gaussTail (Real.sqrt 2 * uParam m) := gaussTail_antitone harg
          _ ≤ (m : ℝ) ^ (-(Real.sqrt 2) ^ 2) := gaussTail_mul_uParam_le hm1 (by positivity)
          _ = (m : ℝ) ^ (-2 : ℝ) := by rw [Real.sq_sqrt (by norm_num)]
      calc _ ≤ ∑ _k ∈ (Finset.univ.erase i).filter (fun k => ¬ k.1 < 2), (m : ℝ) ^ (-2 : ℝ) :=
            Finset.sum_le_sum heach
        _ = (((Finset.univ.erase i).filter (fun k => ¬ k.1 < 2)).card : ℝ) * (m : ℝ) ^ (-2 : ℝ) := by simp
        _ ≤ (m : ℝ) * (m : ℝ) ^ (-2 : ℝ) :=
            mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hcard_ge2) (by positivity)
        _ = (m : ℝ) ^ (-1 : ℝ) := hm_mul2
    linarith

/-! ## Exact Algebraic Characterization of Decoding `j₀ = 1` Given `i₀ = 0` -/

/-- For `m ≥ 1024`, exact conditions for index `1` (`j₀`) to beat index `0` (`i₀`) and every
competitor at index `2 ≤ k < m + 2`, which is the word `b_(k-1)`, when `i₀` is transmitted at
SNR `s > 0`. -/
lemma auxCode2_voronoi_1_iff {m : ℕ} (hm : 1024 ≤ m) (z : Fin (m + 2) → ℝ) {s : ℝ} (hs : 0 < s) :
    let D : ℝ := ((m + 2 : ℕ) : ℝ)
    let u := uParam m
    let delta : ℝ := Real.sqrt (D - 4 * u ^ 2) - Real.sqrt (D - u ^ 2)
    scaleAdd (auxWord2 m ⟨0, by omega⟩) z s ∈ mlVoronoi (auxCode2 m hm) ⟨1, by omega⟩ ↔
      Real.sqrt s * u < z ⟨0, by omega⟩ ∧
      ∀ k : Fin (m + 2), 2 ≤ k.1 →
        2 * z k - (Real.sqrt s / 2) * u - (Real.sqrt s * delta ^ 2) / (2 * u) +
          (delta / u) * z ⟨1, by omega⟩ < z ⟨0, by omega⟩ := by
  intro D u delta
  have hu_pos : 0 < u := uParam_pos (by omega)
  have hsqrt_pos : 0 < Real.sqrt s := Real.sqrt_pos.mpr hs
  let i0 : Fin (m + 2) := ⟨0, by omega⟩
  let j0 : Fin (m + 2) := ⟨1, by omega⟩
  have hpair_0 :
      distSq (scaleAdd (auxWord2 m i0) z s) (auxWord2 m j0) <
        distSq (scaleAdd (auxWord2 m i0) z s) (auxWord2 m i0) ↔
        Real.sqrt s * u < z i0 := by
    have hdiff := distSq_scaleAdd_sub_self (auxWord2 m i0) (auxWord2 m j0) z hs
    have hd01 : distSq (auxWord2 m i0) (auxWord2 m j0) = 4 * u ^ 2 := distSq_auxWord2_01 m
    have hdot : dot (auxWord2 m j0 - auxWord2 m i0) z = 2 * u * z i0 := by
      unfold dot
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i0)]
      have hrest : ∑ t ∈ Finset.univ.erase i0, (auxWord2 m j0 - auxWord2 m i0) t * z t = 0 := by
        refine Finset.sum_eq_zero fun t ht => ?_
        have ht0 : t.1 ≠ 0 := fun h => (Finset.mem_erase.mp ht).1 (Fin.ext h)
        by_cases ht1 : t.1 = 1
        · simp [-Fin.val_eq_zero_iff, auxWord2, i0, j0, ht0, ht1]
        · simp [-Fin.val_eq_zero_iff, auxWord2, i0, j0, ht0, ht1]
      rw [hrest, add_zero]
      have hv : (auxWord2 m j0 - auxWord2 m i0) i0 = 2 * u := by
        simp [auxWord2, i0, j0, u]; ring
      rw [hv]
    rw [hd01, hdot] at hdiff
    have hmul_pos : 0 < 4 * u / Real.sqrt s := by positivity
    have hrew : 4 * u ^ 2 - 2 * (2 * u * z i0) / Real.sqrt s =
        -(4 * u / Real.sqrt s) * (z i0 - Real.sqrt s * u) := by
      field_simp [hsqrt_pos.ne'] <;> ring
    rw [hrew] at hdiff
    constructor
    · intro h
      have hpos : 0 < (4 * u / Real.sqrt s) * (z i0 - Real.sqrt s * u) := by linarith
      have := pos_of_mul_pos_right hpos hmul_pos.le
      linarith
    · intro h
      have hpos : 0 < (4 * u / Real.sqrt s) * (z i0 - Real.sqrt s * u) :=
        mul_pos hmul_pos (by linarith)
      linarith
  have hpair_k : ∀ k : Fin (m + 2), 2 ≤ k.1 →
      (distSq (scaleAdd (auxWord2 m i0) z s) (auxWord2 m j0) <
        distSq (scaleAdd (auxWord2 m i0) z s) (auxWord2 m k) ↔
        2 * z k - (Real.sqrt s / 2) * u - (Real.sqrt s * delta ^ 2) / (2 * u) +
          (delta / u) * z j0 < z i0) := by
    intro k hk
    have hk0 : k.1 ≠ 0 := by omega
    have hk1 : k.1 ≠ 1 := by omega
    have hi0j0 : i0 ≠ j0 := by intro h; have : (0 : ℕ) = 1 := congrArg Fin.val h; omega
    have hk_ne_i0 : k ≠ i0 := fun h => hk0 (congrArg Fin.val h)
    have hk_ne_j0 : k ≠ j0 := fun h => hk1 (congrArg Fin.val h)
    have hdiff := distSq_scaleAdd_pair_diff (auxWord2 m i0) (auxWord2 m j0) (auxWord2 m k) z hs
    have hd01 : distSq (auxWord2 m i0) (auxWord2 m j0) = 4 * u ^ 2 := distSq_auxWord2_01 m
    have hd0k : distSq (auxWord2 m i0) (auxWord2 m k) = 5 * u ^ 2 + delta ^ 2 := by
      unfold distSq
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i0),
        ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨hi0j0.symm, Finset.mem_univ j0⟩),
        ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr
          ⟨hk_ne_j0, Finset.mem_erase.mpr ⟨hk_ne_i0, Finset.mem_univ k⟩⟩)]
      have hrest : ∑ t ∈ ((Finset.univ.erase i0).erase j0).erase k,
          (auxWord2 m i0 t - auxWord2 m k t) ^ 2 = 0 := by
        refine Finset.sum_eq_zero fun t ht => ?_
        have htk : t.1 ≠ k.1 := fun h => (Finset.mem_erase.mp ht).1 (Fin.ext h)
        have htj : t.1 ≠ 1 := fun h => (Finset.mem_erase.mp (Finset.mem_erase.mp ht).2).1 (Fin.ext h)
        have hti : t.1 ≠ 0 := fun h =>
          (Finset.mem_erase.mp (Finset.mem_erase.mp (Finset.mem_erase.mp ht).2).2).1 (Fin.ext h)
        simp [-Fin.val_eq_zero_iff, auxWord2, i0, hk0, hk1, hti, htj, htk]
      rw [hrest, add_zero]
      have hv0 : auxWord2 m i0 i0 - auxWord2 m k i0 = -u := by
        simp [-Fin.val_eq_zero_iff, auxWord2, i0, hk0, hk0.symm, hk1, u]
      have hv1 : auxWord2 m i0 j0 - auxWord2 m k j0 = -delta := by
        simp [-Fin.val_eq_zero_iff, auxWord2, i0, j0, hk0, hk1, hk1.symm, delta, D, u]
      have hvk : auxWord2 m i0 k - auxWord2 m k k = -(2 * u) := by
        simp [-Fin.val_eq_zero_iff, auxWord2, i0, hk0, hk1, u]
      rw [hv0, hv1, hvk]
      ring
    have hdot : dot (auxWord2 m k - auxWord2 m j0) z =
        -u * z i0 + delta * z j0 + 2 * u * z k := by
      unfold dot
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i0),
        ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨hi0j0.symm, Finset.mem_univ j0⟩),
        ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr
          ⟨hk_ne_j0, Finset.mem_erase.mpr ⟨hk_ne_i0, Finset.mem_univ k⟩⟩)]
      have hrest : ∑ t ∈ ((Finset.univ.erase i0).erase j0).erase k,
          (auxWord2 m k - auxWord2 m j0) t * z t = 0 := by
        refine Finset.sum_eq_zero fun t ht => ?_
        have htk : t.1 ≠ k.1 := fun h => (Finset.mem_erase.mp ht).1 (Fin.ext h)
        have htj : t.1 ≠ 1 := fun h => (Finset.mem_erase.mp (Finset.mem_erase.mp ht).2).1 (Fin.ext h)
        have hti : t.1 ≠ 0 := fun h =>
          (Finset.mem_erase.mp (Finset.mem_erase.mp (Finset.mem_erase.mp ht).2).2).1 (Fin.ext h)
        simp [-Fin.val_eq_zero_iff, auxWord2, j0, hk0, hk1, hti, htj, htk]
      rw [hrest, add_zero]
      have hv0 : (auxWord2 m k - auxWord2 m j0) i0 = -u := by
        simp [-Fin.val_eq_zero_iff, auxWord2, i0, j0, hk0, hk0.symm, hk1, u]
      have hv1 : (auxWord2 m k - auxWord2 m j0) j0 = delta := by
        simp [-Fin.val_eq_zero_iff, auxWord2, j0, hk0, hk1, hk1.symm, delta, D, u]
      have hvk : (auxWord2 m k - auxWord2 m j0) k = 2 * u := by
        simp [-Fin.val_eq_zero_iff, auxWord2, j0, hk0, hk1, u]
      rw [hv0, hv1, hvk]
      ring
    rw [hd0k, hd01, hdot] at hdiff
    have hmul_pos : 0 < 2 * u / Real.sqrt s := by positivity
    have hrew : 5 * u ^ 2 + delta ^ 2 - 4 * u ^ 2 -
        2 * (-u * z i0 + delta * z j0 + 2 * u * z k) / Real.sqrt s =
        (2 * u / Real.sqrt s) *
          (z i0 - (2 * z k - (Real.sqrt s / 2) * u - (Real.sqrt s * delta ^ 2) / (2 * u) +
            (delta / u) * z j0)) := by
      field_simp [hu_pos.ne', hsqrt_pos.ne'] <;> ring
    rw [hrew] at hdiff
    constructor
    · intro h
      have hpos : 0 < (2 * u / Real.sqrt s) *
          (z i0 - (2 * z k - (Real.sqrt s / 2) * u - (Real.sqrt s * delta ^ 2) / (2 * u) +
            (delta / u) * z j0)) := by linarith
      have := pos_of_mul_pos_right hpos hmul_pos.le
      linarith
    · intro h
      have hpos : 0 < (2 * u / Real.sqrt s) *
          (z i0 - (2 * z k - (Real.sqrt s / 2) * u - (Real.sqrt s * delta ^ 2) / (2 * u) +
            (delta / u) * z j0)) := mul_pos hmul_pos (by linarith)
      linarith
  constructor
  · intro h
    refine ⟨hpair_0.mp (h i0 (by intro heq; have hval : (0 : ℕ) = 1 := congrArg Fin.val heq; omega)),
      fun k hk => (hpair_k k hk).mp (h k (fun heq => by have hval : k.1 = 1 := congrArg Fin.val heq; omega))⟩
  · rintro ⟨h0, hk⟩ k hkj
    by_cases hk0 : k.1 = 0
    · have hk_eq : k = i0 := Fin.ext hk0
      rw [hk_eq]
      exact hpair_0.mpr h0
    · have hk1 : k.1 ≠ 1 := fun h => hkj (Fin.ext h)
      exact (hpair_k k (by omega)).mpr (hk k (by omega))

/-- Bound `|h' - h| ≤ 3 u² / √m` for `m ≥ 1024`. -/
lemma abs_delta_auxCode2_le {m : ℕ} (hm : 1024 ≤ m) :
    |Real.sqrt (((m + 2 : ℕ) : ℝ) - 4 * (uParam m) ^ 2) -
      Real.sqrt (((m + 2 : ℕ) : ℝ) - (uParam m) ^ 2)| ≤
      3 * (uParam m) ^ 2 / Real.sqrt (m : ℝ) := by
  let D : ℝ := ((m + 2 : ℕ) : ℝ)
  let u := uParam m
  have hok := aux2_energy_ok hm
  have hD_nn : 0 ≤ D := by positivity
  have h4_ge : D / 2 ≤ D - 4 * u ^ 2 := by linarith
  have h1_ge : D / 2 ≤ D - u ^ 2 := by have : 0 ≤ u ^ 2 := sq_nonneg u; linarith
  have h_le : Real.sqrt (D - 4 * u ^ 2) ≤ Real.sqrt (D - u ^ 2) :=
    Real.sqrt_le_sqrt (by nlinarith)
  rw [abs_of_nonpos (sub_nonpos.mpr h_le), neg_sub]
  have hsum_ge : Real.sqrt (m : ℝ) ≤ Real.sqrt (D - u ^ 2) + Real.sqrt (D - 4 * u ^ 2) := by
    have h1 : Real.sqrt (D / 2) ≤ Real.sqrt (D - u ^ 2) := Real.sqrt_le_sqrt h1_ge
    have h2 : Real.sqrt (D / 2) ≤ Real.sqrt (D - 4 * u ^ 2) := Real.sqrt_le_sqrt h4_ge
    have h3 : Real.sqrt (m : ℝ) ≤ 2 * Real.sqrt (D / 2) := by
      have hsq : (m : ℝ) ≤ (2 * Real.sqrt (D / 2)) ^ 2 := by
        rw [mul_pow, Real.sq_sqrt (by positivity)]
        dsimp only [D]; push_cast; linarith
      calc Real.sqrt (m : ℝ) ≤ Real.sqrt ((2 * Real.sqrt (D / 2)) ^ 2) := Real.sqrt_le_sqrt hsq
        _ = 2 * Real.sqrt (D / 2) := Real.sqrt_sq (by positivity)
    linarith
  have hm_pos : (0 : ℝ) < (m : ℝ) := by positivity
  have hsqrt_m_pos : 0 < Real.sqrt (m : ℝ) := Real.sqrt_pos.mpr hm_pos
  have hsum_pos : 0 < Real.sqrt (D - u ^ 2) + Real.sqrt (D - 4 * u ^ 2) :=
    lt_of_lt_of_le hsqrt_m_pos hsum_ge
  have hdiff_mul : (Real.sqrt (D - u ^ 2) - Real.sqrt (D - 4 * u ^ 2)) *
      (Real.sqrt (D - u ^ 2) + Real.sqrt (D - 4 * u ^ 2)) = 3 * u ^ 2 := by
    have hsq1 : Real.sqrt (D - u ^ 2) ^ 2 = D - u ^ 2 := Real.sq_sqrt (by linarith)
    have hsq2 : Real.sqrt (D - 4 * u ^ 2) ^ 2 = D - 4 * u ^ 2 := Real.sq_sqrt (by linarith)
    nlinarith
  have hdiff_eq : Real.sqrt (D - u ^ 2) - Real.sqrt (D - 4 * u ^ 2) =
      3 * u ^ 2 / (Real.sqrt (D - u ^ 2) + Real.sqrt (D - 4 * u ^ 2)) :=
    (eq_div_iff hsum_pos.ne').mpr hdiff_mul
  rw [hdiff_eq]
  exact div_le_div_of_nonneg_left (by positivity) hsqrt_m_pos hsum_ge

/-- Elementary Bernoulli inequality `1 - n * x ≤ (1 - x) ^ n` for `0 ≤ x ≤ 1`. -/
lemma one_sub_mul_le_pow {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    ∀ n : ℕ, 1 - (n : ℝ) * x ≤ (1 - x) ^ n
  | 0 => by norm_num
  | n + 1 => by
      have ih := one_sub_mul_le_pow hx0 hx1 n
      rw [pow_succ, Nat.cast_add, Nat.cast_one]
      have h1 : (1 - (n : ℝ) * x) * (1 - x) ≤ (1 - x) ^ n * (1 - x) :=
        mul_le_mul_of_nonneg_right ih (by linarith)
      have h2 : 1 - ((n : ℝ) + 1) * x ≤ (1 - (n : ℝ) * x) * (1 - x) := by
        have : (n : ℝ) * x ^ 2 ≥ 0 := by positivity
        nlinarith
      linarith

/-! ## Compared Theorem 6: Refutation of Decoded-Pair PEP Convexity Under Vanishing Maximal Error -/

set_option maxHeartbeats 800000 in
/-- Construction 2 (Refutation of decoded-pair PEP convexity even under vanishing maximal
error): there exists a sequence of equal-energy codes of binary cardinality `2^(B n)`
with blocklength `N n → ∞`, rates approaching `awgnCapacity 1 = 1/2` bits per use, and
maximal symbol error vanishing uniformly for all `s ≥ 1`, together with distinct
codeword pairs `i₀ n ≠ j₀ n` whose decoded-pair PEP strictly increases from `s = 1`
to `s = 16/9` and therefore fails convexity on `[1, ∞)`. -/
theorem refutation_max_error_pep_convexity :
    ∃ (N B : ℕ → ℕ)
      (C : (n : ℕ) → EqualEnergyCode (N n) (2 ^ (B n)))
      (i₀ j₀ : (n : ℕ) → Fin (2 ^ (B n))),
      (∀ n, 0 < N n) ∧
      (∀ n, i₀ n ≠ j₀ n) ∧
      Filter.Tendsto (fun n => (N n : ℝ)) Filter.atTop Filter.atTop ∧
      Filter.Tendsto (fun n => codeRate (N n) (2 ^ (B n))) Filter.atTop (nhds (awgnCapacity 1)) ∧
      (∀ ε : ℝ, 0 < ε → ∃ n₀ : ℕ, ∀ n ≥ n₀, ∀ s : ℝ, 1 ≤ s →
        ∀ i : Fin (2 ^ (B n)), serOf (C n) i s < ε) ∧
      (∀ n, pep (C n) (i₀ n) (j₀ n) 1 < pep (C n) (i₀ n) (j₀ n) (16 / 9 : ℝ)) ∧
      (∀ n, ¬ ConvexOn ℝ (Set.Ici (1 : ℝ)) (pep (C n) (i₀ n) (j₀ n))) := by
  obtain ⟨L₀, hSph⟩ := spherical_capacity_code_exists
  -- Use `m r = 2^r - 2` (so `m r + 2 = 2^r` for `r ≥ 2`), `L r = (m r)^3`, `D r = m r + 2 = 2^r`.
  let m : ℕ → ℕ := fun r => 2 ^ r - 2
  let L : ℕ → ℕ := fun r => (m r) ^ 3
  let k : ℕ → ℕ := fun r => Nat.floor ((L r : ℝ) / 2 - (L r : ℝ) ^ ((7 : ℝ) / 8))
  have hm_top : Tendsto (fun r : ℕ => (m r : ℝ)) atTop atTop := by
    have h2r : Tendsto (fun r : ℕ => (2 : ℝ) ^ r) atTop atTop :=
      tendsto_pow_atTop_atTop_of_one_lt (by norm_num)
    rw [Filter.tendsto_atTop_atTop] at h2r ⊢
    intro b
    obtain ⟨N, hN⟩ := h2r (b + 2)
    refine ⟨max N 2, fun r hr => ?_⟩
    have hge2 : 2 ≤ 2 ^ r := le_trans (by norm_num)
      (Nat.pow_le_pow_right (by norm_num) (le_trans (le_max_right _ _) hr))
    have hb := hN r (le_trans (le_max_left _ _) hr)
    dsimp only [m]
    rw [Nat.cast_sub hge2, Nat.cast_pow, Nat.cast_ofNat]
    linarith
  have hL_top : Tendsto (fun r : ℕ => (L r : ℝ)) atTop atTop := by
    have h3 := (tendsto_pow_atTop (by norm_num : 3 ≠ 0)).comp hm_top
    simpa [Function.comp_def, L, Nat.cast_pow] using h3
  have hev_m1024 : ∀ᶠ r in atTop, 1024 ≤ m r := by
    filter_upwards [Filter.eventually_ge_atTop 11] with r hr
    have h2 : 2048 ≤ 2 ^ r := le_trans (by norm_num) (Nat.pow_le_pow_right (by norm_num) hr)
    dsimp only [m]; omega
  have hev_L₀ : ∀ᶠ r in atTop, L₀ ≤ L r := by
    filter_upwards [hL_top.eventually (Filter.eventually_ge_atTop (L₀ : ℝ))] with r hr
    exact_mod_cast hr
  have hev_k1 : ∀ᶠ r in atTop, 1 ≤ k r := by
    filter_upwards [hL_top.eventually (Filter.eventually_ge_atTop ((2 : ℝ) ^ (42 : ℝ)))] with r hr
    have hLpos : (0 : ℝ) < (L r : ℝ) := lt_of_lt_of_le (by positivity) hr
    have hL18 : (4 : ℝ) ≤ (L r : ℝ) ^ ((1 : ℝ) / 8) := by
      have h1 : ((2 : ℝ) ^ (42 : ℝ)) ^ ((1 : ℝ) / 8) = (2 : ℝ) ^ (42 / 8 : ℝ) := by
        rw [← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]; norm_num
      have h2 : (4 : ℝ) ≤ (2 : ℝ) ^ (42 / 8 : ℝ) := by
        rw [show (4 : ℝ) = (2 : ℝ) ^ (2 : ℝ) by norm_num]
        exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
      have h3 := Real.rpow_le_rpow (by positivity) hr (by norm_num : (0 : ℝ) ≤ 1 / 8)
      linarith
    have hL78 : (1 : ℝ) ≤ (L r : ℝ) ^ ((7 : ℝ) / 8) :=
      Real.one_le_rpow (by
        have : (1 : ℝ) ≤ (2 : ℝ) ^ (42 : ℝ) := by norm_num
        linarith) (by norm_num)
    have hprod : (L r : ℝ) = (L r : ℝ) ^ ((7 : ℝ) / 8) * (L r : ℝ) ^ ((1 : ℝ) / 8) := by
      rw [← Real.rpow_add hLpos]; norm_num
    have hge1 : (1 : ℝ) ≤ (L r : ℝ) / 2 - (L r : ℝ) ^ ((7 : ℝ) / 8) := by nlinarith
    exact Nat.le_floor (by simpa using hge1)
  -- Perturbation bound `12 * u^2 / √m ≤ 1/100` eventually.
  have hev_pert : ∀ᶠ r in atTop, 12 * (uParam (m r)) ^ 2 / Real.sqrt (m r : ℝ) ≤ 1 / 100 := by
    have hlog_littleO := isLittleO_log_rpow_atTop (r := (1 : ℝ) / 2) (by norm_num)
    have ht : Tendsto (fun r : ℕ => 24 * (Real.log (m r : ℝ) / (m r : ℝ) ^ ((1 : ℝ) / 2)))
        atTop (𝓝 0) := by
      have h1 := (hlog_littleO.tendsto_div_nhds_zero.comp hm_top).const_mul 24
      simpa [Function.comp_def] using h1
    filter_upwards [ht.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 100)), hev_m1024] with r hr hm
    rw [uParam_sq (by omega), Real.sqrt_eq_rpow]
    have hrew : 12 * (2 * Real.log (m r : ℝ)) / (m r : ℝ) ^ ((1 : ℝ) / 2) =
        24 * (Real.log (m r : ℝ) / (m r : ℝ) ^ ((1 : ℝ) / 2)) := by ring
    linarith
  -- Superpolynomial tail bounds at `s = 1`: `exp(-m * Q(0.99 u)) ≤ m^{-3}` and `2 * exp(-u^4 / 2) ≤ m^{-3}`.
  have hev_max99 : ∀ᶠ r in atTop,
      Real.exp (-(m r : ℝ) * gaussTail ((99 / 100 : ℝ) * uParam (m r))) ≤ (m r : ℝ) ^ (-3 : ℝ) := by
    have hdiv := tendsto_sub_one_mul_gaussTail_uParam (c := 99 / 100) (by norm_num) (by norm_num) hm_top
    filter_upwards [hdiv.eventually (Filter.eventually_ge_atTop (3 : ℝ)), hev_m1024] with r hr hm
    have hm_pos : (0 : ℝ) < (m r : ℝ) := by positivity
    have hlog_pos : 0 < Real.log (m r : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < m r))
    have hmul : 3 * Real.log (m r : ℝ) ≤ ((m r : ℝ) - 1) * gaussTail ((99 / 100 : ℝ) * uParam (m r)) :=
      (le_div_iff₀ hlog_pos).mp hr
    have hge : 3 * Real.log (m r : ℝ) ≤ (m r : ℝ) * gaussTail ((99 / 100 : ℝ) * uParam (m r)) := by
      have : 0 ≤ gaussTail ((99 / 100 : ℝ) * uParam (m r)) := gaussTail_nonneg _
      nlinarith
    rw [Real.rpow_def_of_pos hm_pos]
    exact Real.exp_le_exp.mpr (by linarith)
  have hev_zstar : ∀ᶠ r in atTop,
      2 * Real.exp (-((uParam (m r)) ^ 2) ^ 2 / 2) ≤ (m r : ℝ) ^ (-3 : ℝ) ∧
        2 * Real.exp (-((uParam (m r)) ^ 2) ^ 2 / 2) ≤ 1 / 2 := by
    have hlog_top : Tendsto (fun r : ℕ => Real.log (m r : ℝ)) atTop atTop :=
      Real.tendsto_log_atTop.comp hm_top
    filter_upwards [hlog_top.eventually (Filter.eventually_ge_atTop (4 : ℝ)), hev_m1024] with r hlog hm
    have hm_pos : (0 : ℝ) < (m r : ℝ) := by positivity
    rw [uParam_sq (by omega), show -((2 * Real.log (m r : ℝ)) ^ 2) / 2 = -(2 * (Real.log (m r : ℝ)) ^ 2) by ring]
    have hlog2_le : Real.log 2 ≤ 1 := by
      have h1 := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)
      linarith
    have h1 : 2 * Real.exp (-(2 * (Real.log (m r : ℝ)) ^ 2)) ≤ (m r : ℝ) ^ (-3 : ℝ) := by
      calc 2 * Real.exp (-(2 * (Real.log (m r : ℝ)) ^ 2))
          = Real.exp (Real.log 2) * Real.exp (-(2 * (Real.log (m r : ℝ)) ^ 2)) := by
              rw [Real.exp_log (by norm_num)]
        _ = Real.exp (Real.log 2 + -(2 * (Real.log (m r : ℝ)) ^ 2)) := (Real.exp_add _ _).symm
        _ ≤ Real.exp (Real.log (m r : ℝ) * (-3 : ℝ)) := Real.exp_le_exp.mpr (by nlinarith)
        _ = (m r : ℝ) ^ (-3 : ℝ) := (Real.rpow_def_of_pos hm_pos (-3)).symm
    have h2 : (m r : ℝ) ^ (-3 : ℝ) ≤ 1 / 2 := by
      have hm2 : (2 : ℝ) ≤ (m r : ℝ) := by exact_mod_cast (by omega : 2 ≤ m r)
      calc (m r : ℝ) ^ (-3 : ℝ) ≤ (2 : ℝ) ^ (-3 : ℝ) :=
            Real.rpow_le_rpow_of_nonpos (by norm_num) hm2 (by norm_num)
        _ = ((2 : ℝ) ^ (3 : ℕ))⁻¹ := by
            rw [show (-3 : ℝ) = -((3 : ℕ) : ℝ) by norm_num, Real.rpow_neg (by norm_num),
              Real.rpow_natCast]
        _ ≤ 1 / 2 := by norm_num
    exact ⟨h1, le_trans h1 h2⟩
  -- Key crossover: `3 m^{-2.1609} < (c₀ / (8 u)) m^{-1.8496}` and `1 / (u √(2π)) ≤ 1/2` and `exp(-√L / 32) ≤ 1/2`.
  let c0 : ℝ := Real.exp (-(136 / 100 : ℝ) - 1 / 2) / Real.sqrt (2 * Real.pi)
  have hc0_pos : 0 < c0 := by positivity
  have hev_cross : ∀ᶠ r in atTop,
      3 * (m r : ℝ) ^ (-2.1609 : ℝ) < (c0 / (8 * uParam (m r))) * (m r : ℝ) ^ (-1.8496 : ℝ) := by
    have hlog_littleO := isLittleO_log_rpow_atTop (r := (3 : ℝ) / 10) (by norm_num)
    have hlog_ev : ∀ᶠ r in atTop, Real.log (m r : ℝ) ≤ (m r : ℝ) ^ ((3 : ℝ) / 10) := by
      have h1 := (hlog_littleO.tendsto_div_nhds_zero.comp hm_top).eventually
        (gt_mem_nhds (by norm_num : (0 : ℝ) < 1))
      filter_upwards [h1, hev_m1024] with r hr hm
      dsimp only [Function.comp_apply] at hr
      have hpos : 0 < (m r : ℝ) ^ ((3 : ℝ) / 10) := Real.rpow_pos_of_pos (by positivity) _
      exact le_of_lt ((div_lt_one hpos).mp hr)
    have hneg_zero : Tendsto (fun r : ℕ => (m r : ℝ) ^ (-0.0113 : ℝ)) atTop (𝓝 0) :=
      (tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 0.0113)).comp hm_top
    filter_upwards [hlog_ev, hneg_zero.eventually (gt_mem_nhds (by positivity : 0 < c0 / 48)),
      hev_m1024] with r hlog hsmall hm
    have hm_pos : (0 : ℝ) < (m r : ℝ) := by positivity
    have hu_pos : 0 < uParam (m r) := uParam_pos (by omega)
    have hu_le : uParam (m r) ≤ 2 * (m r : ℝ) ^ ((3 : ℝ) / 10) := by
      have hlog_ge1 : (1 : ℝ) ≤ Real.log (m r : ℝ) := by
        have h4 : (4 : ℝ) ≤ (m r : ℝ) := by exact_mod_cast (by omega : 4 ≤ m r)
        have he : Real.exp 1 ≤ (m r : ℝ) := le_trans (le_trans Real.exp_one_lt_d9.le (by norm_num)) h4
        rw [← Real.log_exp 1]
        exact Real.log_le_log (Real.exp_pos 1) he
      have hu_le_log : uParam (m r) ≤ 2 * Real.log (m r : ℝ) := by
        unfold uParam
        exact (Real.sqrt_le_left (by linarith)).mpr (by nlinarith)
      linarith
    have hmul_pow : (m r : ℝ) ^ ((3 : ℝ) / 10) * (m r : ℝ) ^ (-2.1609 : ℝ) =
        (m r : ℝ) ^ (-0.0113 : ℝ) * (m r : ℝ) ^ (-1.8496 : ℝ) := by
      rw [← Real.rpow_add hm_pos, ← Real.rpow_add hm_pos]
      congr 1; norm_num
    have hprod_lt : 24 * uParam (m r) * (m r : ℝ) ^ (-2.1609 : ℝ) <
        c0 * (m r : ℝ) ^ (-1.8496 : ℝ) := by
      have h1 : 24 * uParam (m r) * (m r : ℝ) ^ (-2.1609 : ℝ) ≤
          48 * ((m r : ℝ) ^ ((3 : ℝ) / 10) * (m r : ℝ) ^ (-2.1609 : ℝ)) := by
        have : 0 ≤ (m r : ℝ) ^ (-2.1609 : ℝ) := by positivity
        nlinarith
      rw [hmul_pow] at h1
      have h2 : 48 * ((m r : ℝ) ^ (-0.0113 : ℝ) * (m r : ℝ) ^ (-1.8496 : ℝ)) <
          c0 * (m r : ℝ) ^ (-1.8496 : ℝ) := by
        have hpos_m : 0 < (m r : ℝ) ^ (-1.8496 : ℝ) := Real.rpow_pos_of_pos hm_pos _
        have h48 : 48 * (m r : ℝ) ^ (-0.0113 : ℝ) < c0 := by linarith
        nlinarith
      linarith
    have hdiv_pos : 0 < 8 * uParam (m r) := by positivity
    rw [div_mul_eq_mul_div, lt_div_iff₀ hdiv_pos]
    linarith
  have hev_aux_half : ∀ᶠ r in atTop,
      1 / (uParam (m r) * Real.sqrt (2 * Real.pi)) ≤ 1 / 2 ∧
      Real.exp (-Real.sqrt (L r : ℝ) / 32) ≤ 1 / 2 ∧
      1 ≤ uParam (m r) := by
    filter_upwards [hev_m1024] with r hm
    have hlog_ge1 : (1 : ℝ) ≤ Real.log (m r : ℝ) := by
      have h4 : (4 : ℝ) ≤ (m r : ℝ) := by exact_mod_cast (by omega : 4 ≤ m r)
      have he : Real.exp 1 ≤ (m r : ℝ) := le_trans (le_trans Real.exp_one_lt_d9.le (by norm_num)) h4
      rw [← Real.log_exp 1]
      exact Real.log_le_log (Real.exp_pos 1) he
    have hu1 : 1 ≤ uParam (m r) := by
      unfold uParam
      calc (1 : ℝ) = Real.sqrt 1 := Real.sqrt_one.symm
        _ ≤ Real.sqrt (2 * Real.log (m r : ℝ)) := Real.sqrt_le_sqrt (by linarith)
    have h2pi_ge : (2 : ℝ) ≤ Real.sqrt (2 * Real.pi) := by
      have hpi : (3 : ℝ) < Real.pi := Real.pi_gt_three
      calc (2 : ℝ) = Real.sqrt (2 ^ 2) := (Real.sqrt_sq (by norm_num)).symm
        _ ≤ Real.sqrt (2 * Real.pi) := Real.sqrt_le_sqrt (by linarith)
    have h1 : 1 / (uParam (m r) * Real.sqrt (2 * Real.pi)) ≤ 1 / 2 :=
      div_le_div_of_nonneg_left (by norm_num) (by norm_num) (by nlinarith)
    have hL_ge : (1024 : ℝ) ^ 3 ≤ (L r : ℝ) := by
      dsimp only [L]; push_cast
      exact pow_le_pow_left₀ (by norm_num) (by exact_mod_cast hm) 3
    have hsqrtL : (1024 : ℝ) ≤ Real.sqrt (L r : ℝ) := by
      calc (1024 : ℝ) = Real.sqrt (1024 ^ 2) := (Real.sqrt_sq (by norm_num)).symm
        _ ≤ Real.sqrt (L r : ℝ) := Real.sqrt_le_sqrt (by linarith)
    have h2 : Real.exp (-Real.sqrt (L r : ℝ) / 32) ≤ 1 / 2 := by
      have hle : Real.exp (-Real.sqrt (L r : ℝ) / 32) ≤ Real.exp (-1) :=
        Real.exp_le_exp.mpr (by linarith)
      have he2 : (2 : ℝ) ≤ Real.exp 1 := by
        have := Real.add_one_le_exp (1 : ℝ); linarith
      have hinv : Real.exp (-1) ≤ 1 / 2 := by
        rw [Real.exp_neg, inv_eq_one_div]
        exact div_le_div_of_nonneg_left (by norm_num) (by norm_num) he2
      linarith
    exact ⟨h1, h2, hu1⟩
  have hev_all : ∀ᶠ r in atTop,
      11 ≤ r ∧ 1024 ≤ m r ∧ L₀ ≤ L r ∧ 1 ≤ k r ∧
      12 * (uParam (m r)) ^ 2 / Real.sqrt (m r : ℝ) ≤ 1 / 100 ∧
      Real.exp (-(m r : ℝ) * gaussTail ((99 / 100 : ℝ) * uParam (m r))) ≤ (m r : ℝ) ^ (-3 : ℝ) ∧
      (2 * Real.exp (-((uParam (m r)) ^ 2) ^ 2 / 2) ≤ (m r : ℝ) ^ (-3 : ℝ) ∧
        2 * Real.exp (-((uParam (m r)) ^ 2) ^ 2 / 2) ≤ 1 / 2) ∧
      3 * (m r : ℝ) ^ (-2.1609 : ℝ) < (c0 / (8 * uParam (m r))) * (m r : ℝ) ^ (-1.8496 : ℝ) ∧
      (1 / (uParam (m r) * Real.sqrt (2 * Real.pi)) ≤ 1 / 2 ∧
        Real.exp (-Real.sqrt (L r : ℝ) / 32) ≤ 1 / 2 ∧ 1 ≤ uParam (m r)) :=
    (Filter.eventually_ge_atTop 11).and (hev_m1024.and (hev_L₀.and (hev_k1.and
      (hev_pert.and (hev_max99.and (hev_zstar.and (hev_cross.and hev_aux_half)))))))
  obtain ⟨r₀, hr₀⟩ := Filter.eventually_atTop.mp hev_all
  -- Define the sequence indexed by `n : ℕ` with `r = r₀ + n`, `D = m + 2 = 2^r`, `B = k + r`.
  let seqR : ℕ → ℕ := fun n => r₀ + n
  have hseqR_top : Tendsto seqR atTop atTop :=
    Filter.tendsto_atTop_atTop.mpr fun b => ⟨b, fun n hn => by dsimp only [seqR]; omega⟩
  have hmr_add2 : ∀ n : ℕ, m (seqR n) + 2 = 2 ^ (seqR n) := by
    intro n
    have hr11 := (hr₀ (seqR n) (Nat.le_add_right r₀ n)).1
    have h2 : 2 ≤ 2 ^ (seqR n) := le_trans (by norm_num) (Nat.pow_le_pow_right (by norm_num) hr11)
    dsimp only [m]; omega
  let Nseq : ℕ → ℕ := fun n => L (seqR n) + (m (seqR n) + 2)
  let Bseq : ℕ → ℕ := fun n => k (seqR n) + seqR n
  have hC1_ex : ∀ n : ℕ, ∃ C₁ : EqualEnergyCode (L (seqR n)) (2 ^ (k (seqR n))),
      ∀ s : ℝ, 1 ≤ s → ∀ i : Fin (2 ^ (k (seqR n))),
        serOf C₁ i s ≤ Real.exp (-Real.sqrt (L (seqR n) : ℝ) / 32) :=
    fun n => hSph (L (seqR n)) (hr₀ (seqR n) (Nat.le_add_right r₀ n)).2.2.1
  let C1 : (n : ℕ) → EqualEnergyCode (L (seqR n)) (2 ^ (k (seqR n))) :=
    fun n => Classical.choose (hC1_ex n)
  have hC1 : ∀ n : ℕ, ∀ s : ℝ, 1 ≤ s → ∀ i : Fin (2 ^ (k (seqR n))),
      serOf (C1 n) i s ≤ Real.exp (-Real.sqrt (L (seqR n) : ℝ) / 32) :=
    fun n => Classical.choose_spec (hC1_ex n)
  let C2 : (n : ℕ) → EqualEnergyCode (m (seqR n) + 2) (2 ^ (seqR n)) :=
    fun n => reindexCode (hmr_add2 n) (auxCode2 (m (seqR n))
      (hr₀ (seqR n) (Nat.le_add_right r₀ n)).2.1)
  let Cseq : (n : ℕ) → EqualEnergyCode (Nseq n) (2 ^ (Bseq n)) :=
    fun n => prodCodePow (C1 n) (C2 n)
  let i0seq : (n : ℕ) → Fin (2 ^ (Bseq n)) := fun n =>
    Fin.cast (pow_add 2 (k (seqR n)) (seqR n)).symm
      (finProdFinEquiv (⟨0, pow_pos (by norm_num) _⟩,
        Fin.cast (hmr_add2 n) ⟨0, by omega⟩))
  let j0seq : (n : ℕ) → Fin (2 ^ (Bseq n)) := fun n =>
    Fin.cast (pow_add 2 (k (seqR n)) (seqR n)).symm
      (finProdFinEquiv (⟨0, pow_pos (by norm_num) _⟩,
        Fin.cast (hmr_add2 n) ⟨1, by omega⟩))
  -- Prove strict PEP increase `pep (Cseq n) (i0seq n) (j0seq n) 1 < pep (Cseq n) (i0seq n) (j0seq n) (16/9)`.
  have hpep_inc : ∀ n : ℕ,
      pep (Cseq n) (i0seq n) (j0seq n) 1 < pep (Cseq n) (i0seq n) (j0seq n) (16 / 9 : ℝ) := by
    intro n
    let r := seqR n
    obtain ⟨hr11, hm1024, _, _, hpert, hmax99, ⟨hzstar3, hzstar_half⟩, hcross,
      ⟨hmills_half, hexp_half, hu1⟩⟩ := hr₀ r (Nat.le_add_right r₀ n)
    have hpep_eq : ∀ s : ℝ,
        pep (Cseq n) (i0seq n) (j0seq n) s =
          pep (C1 n) ⟨0, pow_pos (by norm_num) _⟩ ⟨0, pow_pos (by norm_num) _⟩ s *
          pep (auxCode2 (m r) hm1024) ⟨0, by omega⟩ ⟨1, by omega⟩ s := by
      intro s
      unfold Cseq prodCodePow i0seq j0seq
      rw [pep_reindexCode]
      have hc1 : Fin.cast (pow_add 2 (k r) r) (Fin.cast (pow_add 2 (k r) r).symm
          (finProdFinEquiv (⟨0, pow_pos (by norm_num) _⟩, Fin.cast (hmr_add2 n) ⟨0, by omega⟩))) =
          finProdFinEquiv (⟨0, pow_pos (by norm_num) _⟩, Fin.cast (hmr_add2 n) ⟨0, by omega⟩) := by
        ext; rfl
      have hc2 : Fin.cast (pow_add 2 (k r) r) (Fin.cast (pow_add 2 (k r) r).symm
          (finProdFinEquiv (⟨0, pow_pos (by norm_num) _⟩, Fin.cast (hmr_add2 n) ⟨1, by omega⟩))) =
          finProdFinEquiv (⟨0, pow_pos (by norm_num) _⟩, Fin.cast (hmr_add2 n) ⟨1, by omega⟩) := by
        ext; rfl
      rw [hc1, hc2, pep_prodCode]
      congr 1
      unfold C2
      rw [pep_reindexCode]
      congr 1 <;> (ext; rfl)
    let D : ℝ := ((m r + 2 : ℕ) : ℝ)
    let u : ℝ := uParam (m r)
    let delta : ℝ := Real.sqrt (D - 4 * u ^ 2) - Real.sqrt (D - u ^ 2)
    have hu_pos : 0 < u := by linarith
    have hm_pos : (0 : ℝ) < (m r : ℝ) := by positivity
    have hdelta_abs : |delta| ≤ 3 * u ^ 2 / Real.sqrt (m r : ℝ) := abs_delta_auxCode2_le hm1024
    -- Perturbation bound on `|z 1| ≤ u^2` for any `s` with `0 < √s ≤ 2`.
    have hpert_eval : ∀ (s : ℝ) (z1 : ℝ), 0 < s → Real.sqrt s ≤ 2 → |z1| ≤ u ^ 2 →
        |-(Real.sqrt s * delta ^ 2) / (2 * u) + (delta / u) * z1| ≤ (1 / 100 : ℝ) * u := by
      intro s z1 hs hsq2 hz1
      have hterm1 : |-(Real.sqrt s * delta ^ 2) / (2 * u)| ≤ 9 * u ^ 3 / (m r : ℝ) := by
        rw [abs_div, abs_neg, abs_mul, abs_of_nonneg (Real.sqrt_nonneg s), abs_pow,
          abs_of_pos (by positivity : (0 : ℝ) < 2 * u)]
        have hdsq : |delta| ^ 2 ≤ (3 * u ^ 2 / Real.sqrt (m r : ℝ)) ^ 2 :=
          pow_le_pow_left₀ (abs_nonneg _) hdelta_abs 2
        rw [div_pow, Real.sq_sqrt hm_pos.le] at hdsq
        have hnum : Real.sqrt s * |delta| ^ 2 ≤ 2 * ((3 * u ^ 2) ^ 2 / (m r : ℝ)) :=
          mul_le_mul hsq2 hdsq (sq_nonneg _) (by norm_num)
        calc Real.sqrt s * |delta| ^ 2 / (2 * u)
            ≤ 2 * ((3 * u ^ 2) ^ 2 / (m r : ℝ)) / (2 * u) :=
              div_le_div_of_nonneg_right hnum (by positivity)
          _ = 9 * u ^ 3 / (m r : ℝ) := by
              field_simp [hu_pos.ne', hm_pos.ne'] <;> ring
      have hterm2 : |(delta / u) * z1| ≤ 3 * u ^ 3 / Real.sqrt (m r : ℝ) := by
        rw [abs_mul, abs_div, abs_of_pos hu_pos]
        have h1 : |delta| / u * |z1| ≤ (3 * u ^ 2 / Real.sqrt (m r : ℝ)) / u * u ^ 2 := by
          refine mul_le_mul (div_le_div_of_nonneg_right hdelta_abs hu_pos.le) hz1 (abs_nonneg _) (by positivity)
        have h2 : (3 * u ^ 2 / Real.sqrt (m r : ℝ)) / u * u ^ 2 = 3 * u ^ 3 / Real.sqrt (m r : ℝ) := by
          field_simp [hu_pos.ne', (Real.sqrt_pos.mpr hm_pos).ne'] <;> ring
        linarith
      have hsqrt_le_m : Real.sqrt (m r : ℝ) ≤ (m r : ℝ) := by
        have hm1 : (1 : ℝ) ≤ (m r : ℝ) := by exact_mod_cast (by omega : 1 ≤ m r)
        have hsq : (m r : ℝ) ≤ (m r : ℝ) ^ 2 := by nlinarith
        calc Real.sqrt (m r : ℝ) ≤ Real.sqrt ((m r : ℝ) ^ 2) := Real.sqrt_le_sqrt hsq
          _ = (m r : ℝ) := Real.sqrt_sq hm_pos.le
      have hterm1' : 9 * u ^ 3 / (m r : ℝ) ≤ 9 * u ^ 3 / Real.sqrt (m r : ℝ) :=
        div_le_div_of_nonneg_left (by positivity) (Real.sqrt_pos.mpr hm_pos) hsqrt_le_m
      have htri : |-(Real.sqrt s * delta ^ 2) / (2 * u) + (delta / u) * z1| ≤
          12 * u ^ 3 / Real.sqrt (m r : ℝ) := by
        have h1 := abs_add_le (-(Real.sqrt s * delta ^ 2) / (2 * u)) ((delta / u) * z1)
        have hadd : 9 * u ^ 3 / Real.sqrt (m r : ℝ) + 3 * u ^ 3 / Real.sqrt (m r : ℝ) =
            12 * u ^ 3 / Real.sqrt (m r : ℝ) := by ring
        linarith only [h1, hterm1, hterm1', hterm2, hadd]
      have hfinal : 12 * u ^ 3 / Real.sqrt (m r : ℝ) ≤ (1 / 100 : ℝ) * u := by
        have hrew : 12 * u ^ 3 / Real.sqrt (m r : ℝ) = (12 * u ^ 2 / Real.sqrt (m r : ℝ)) * u := by ring
        rw [hrew]
        exact mul_le_mul_of_nonneg_right hpert hu_pos.le
      linarith
    -- Upper bound at `s = 1`: `pep (Cseq n) (i0seq n) (j0seq n) 1 ≤ 3 * m^{-2.1609}`.
    have hupper1 : pep (Cseq n) (i0seq n) (j0seq n) 1 ≤ 3 * (m r : ℝ) ^ (-2.1609 : ℝ) := by
      rw [hpep_eq 1]
      have haux1 : pep (auxCode2 (m r) hm1024) ⟨0, by omega⟩ ⟨1, by omega⟩ 1 ≤
          3 * (m r : ℝ) ^ (-2.1609 : ℝ) := by
        change ((stdGauss (m r + 2)) {z : Fin (m r + 2) → ℝ |
            scaleAdd (auxWord2 (m r) ⟨0, by omega⟩) z 1 ∈
              mlVoronoi (auxCode2 (m r) hm1024) ⟨1, by omega⟩}).toReal ≤
          3 * (m r : ℝ) ^ (-2.1609 : ℝ)
        have hsub : {z : Fin (m r + 2) → ℝ |
            scaleAdd (auxWord2 (m r) ⟨0, by omega⟩) z 1 ∈
              mlVoronoi (auxCode2 (m r) hm1024) ⟨1, by omega⟩} ⊆
            {z | ∀ k : Fin (m r + 2), 2 ≤ k.1 → z k < (99 / 100 : ℝ) * u} ∪
            ({z | u ^ 2 < |z ⟨1, by omega⟩|} ∪
             {z | (147 / 100 : ℝ) * u < z ⟨0, by omega⟩}) := by
          intro z hz
          have hiff := (auxCode2_voronoi_1_iff hm1024 z (by norm_num : (0 : ℝ) < 1)).mp hz
          by_cases hM : ∀ k : Fin (m r + 2), 2 ≤ k.1 → z k < (99 / 100 : ℝ) * u
          · exact Or.inl hM
          · right
            by_cases hZ1 : u ^ 2 < |z ⟨1, by omega⟩|
            · exact Or.inl hZ1
            · right
              have hz1_le : |z ⟨1, by omega⟩| ≤ u ^ 2 := le_of_not_gt hZ1
              have hex : ∃ k : Fin (m r + 2), 2 ≤ k.1 ∧ (99 / 100 : ℝ) * u ≤ z k := by
                by_contra hnone
                apply hM
                intro k hk
                by_contra hge
                exact hnone ⟨k, hk, le_of_not_gt hge⟩
              obtain ⟨k, hk, hzk⟩ := hex
              have hk_ineq := hiff.2 k hk
              rw [Real.sqrt_one] at hk_ineq
              change 2 * z k - 1 / 2 * u - 1 * delta ^ 2 / (2 * u) + delta / u * z ⟨1, by omega⟩ <
                z ⟨0, by omega⟩ at hk_ineq
              have hp := hpert_eval 1 (z ⟨1, by omega⟩) (by norm_num) (by rw [Real.sqrt_one]; norm_num) hz1_le
              rw [Real.sqrt_one] at hp
              have hp_lo := (abs_le.mp hp).1
              have hrew : 2 * z k - 1 / 2 * u - 1 * delta ^ 2 / (2 * u) + delta / u * z ⟨1, by omega⟩ =
                  2 * z k - 1 / 2 * u + (-(1 * delta ^ 2) / (2 * u) + delta / u * z ⟨1, by omega⟩) := by ring
              change (147 / 100 : ℝ) * u < z ⟨0, by omega⟩
              linarith only [hk_ineq, hzk, hp_lo, hrew]
        have hmu := le_trans (measure_mono (μ := stdGauss (m r + 2)) hsub)
          (le_trans (measure_union_le (μ := stdGauss (m r + 2)) _ _)
            (add_le_add le_rfl (measure_union_le (μ := stdGauss (m r + 2)) _ _)))
        have hto := ENNReal.toReal_mono
          (ENNReal.add_ne_top.mpr ⟨measure_ne_top (stdGauss (m r + 2)) _,
            ENNReal.add_ne_top.mpr ⟨measure_ne_top (stdGauss (m r + 2)) _,
              measure_ne_top (stdGauss (m r + 2)) _⟩⟩) hmu
        rw [ENNReal.toReal_add (measure_ne_top (stdGauss (m r + 2)) _)
            (ENNReal.add_ne_top.mpr ⟨measure_ne_top (stdGauss (m r + 2)) _,
              measure_ne_top (stdGauss (m r + 2)) _⟩),
          ENNReal.toReal_add (measure_ne_top (stdGauss (m r + 2)) _)
            (measure_ne_top (stdGauss (m r + 2)) _)] at hto
        -- Term 1: `P(∀ k ≥ 2, z k < 0.99 u) ≤ exp(-m Q(0.99 u)) ≤ m^{-3} ≤ m^{-2.1609}`.
        have hT1 : ((stdGauss (m r + 2))
            {z | ∀ k : Fin (m r + 2), 2 ≤ k.1 → z k < (99 / 100 : ℝ) * u}).toReal ≤
            (m r : ℝ) ^ (-2.1609 : ℝ) := by
          let box : Fin (m r + 2) → Set ℝ := fun k =>
            if 2 ≤ k.1 then Set.Iio ((99 / 100 : ℝ) * u) else Set.univ
          have hbox : {z : Fin (m r + 2) → ℝ | ∀ k : Fin (m r + 2), 2 ≤ k.1 → z k < (99 / 100 : ℝ) * u} =
              Set.univ.pi box := by
            ext z
            simp only [Set.mem_ofPred_eq, Set.mem_pi, Set.mem_univ, forall_true_left, box]
            constructor
            · intro h k
              split_ifs with hk
              · exact h k hk
              · exact Set.mem_univ _
            · intro h k hk; have := h k; simpa [hk] using this
          rw [hbox, stdGauss, Measure.pi_pi]
          have hcard2 : (Finset.univ.filter (fun k : Fin (m r + 2) => 2 ≤ k.1)).card = m r := by
            have heq : Finset.univ.filter (fun k : Fin (m r + 2) => 2 ≤ k.1) =
                Finset.univ.image (fun l : Fin (m r) => (⟨l.1 + 2, by omega⟩ : Fin (m r + 2))) := by
              ext k
              simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
              constructor
              · intro hk; refine ⟨⟨k.1 - 2, by omega⟩, ?_⟩; ext; dsimp; omega
              · rintro ⟨l, rfl⟩; dsimp; omega
            rw [heq, Finset.card_image_of_injective _ (fun a b h => Fin.ext (by
              have := congrArg Fin.val h; dsimp at this; omega)), Finset.card_fin]
          have hprod : ∏ k : Fin (m r + 2), (gaussianReal 0 1) (box k) =
              ((gaussianReal 0 1) (Set.Iio ((99 / 100 : ℝ) * u))) ^ (m r) := by
            rw [← Finset.prod_filter_mul_prod_filter_not Finset.univ (fun k => 2 ≤ k.1)]
            have h1 : ∏ k ∈ Finset.univ.filter (fun k : Fin (m r + 2) => 2 ≤ k.1),
                (gaussianReal 0 1) (box k) =
                ((gaussianReal 0 1) (Set.Iio ((99 / 100 : ℝ) * u))) ^ (m r) := by
              rw [Finset.prod_congr rfl (g := fun _ => (gaussianReal 0 1) (Set.Iio ((99 / 100 : ℝ) * u)))
                  (fun k hk => by simp [box, (Finset.mem_filter.mp hk).2]),
                Finset.prod_const, hcard2]
            have h2 : ∏ k ∈ Finset.univ.filter (fun k : Fin (m r + 2) => ¬ 2 ≤ k.1),
                (gaussianReal 0 1) (box k) = 1 :=
              Finset.prod_eq_one fun k hk => by simp [box, (Finset.mem_filter.mp hk).2]
            rw [h1, h2, mul_one]
          rw [hprod, gaussianReal_Iio_eq_Iic, ENNReal.toReal_pow, gaussianReal_Iic_eq_one_sub_Ici]
          have hnn : 0 ≤ 1 - gaussTail ((99 / 100 : ℝ) * u) := sub_nonneg.mpr (gaussTail_le_one _)
          have hle1 : 1 - gaussTail ((99 / 100 : ℝ) * u) ≤ Real.exp (-gaussTail ((99 / 100 : ℝ) * u)) := by
            simpa [sub_eq_add_neg, add_comm] using Real.add_one_le_exp (-gaussTail ((99 / 100 : ℝ) * u))
          have hexp_le : (1 - gaussTail ((99 / 100 : ℝ) * u)) ^ (m r) ≤
              Real.exp (-(m r : ℝ) * gaussTail ((99 / 100 : ℝ) * u)) := by
            calc (1 - gaussTail ((99 / 100 : ℝ) * u)) ^ (m r)
                ≤ (Real.exp (-gaussTail ((99 / 100 : ℝ) * u))) ^ (m r) :=
                  pow_le_pow_left₀ hnn hle1 (m r)
              _ = Real.exp ((m r : ℝ) * (-gaussTail ((99 / 100 : ℝ) * u))) :=
                  (Real.exp_nat_mul _ (m r)).symm
              _ = Real.exp (-(m r : ℝ) * gaussTail ((99 / 100 : ℝ) * u)) := by ring_nf
          have hm1 : (1 : ℝ) ≤ (m r : ℝ) := by exact_mod_cast (by omega : 1 ≤ m r)
          have h3_le : (m r : ℝ) ^ (-3 : ℝ) ≤ (m r : ℝ) ^ (-2.1609 : ℝ) :=
            Real.rpow_le_rpow_of_exponent_le hm1 (by norm_num)
          exact le_trans hexp_le (le_trans hmax99 h3_le)
        -- Term 2: `P(|z 1| > u^2) ≤ 2 exp(-u^4 / 2) ≤ m^{-3} ≤ m^{-2.1609}`.
        have hT2 : ((stdGauss (m r + 2)) {z | u ^ 2 < |z ⟨1, by omega⟩|}).toReal ≤
            (m r : ℝ) ^ (-2.1609 : ℝ) := by
          have hsub2 : {z : Fin (m r + 2) → ℝ | u ^ 2 < |z ⟨1, by omega⟩|} ⊆
              {z | u ^ 2 < z ⟨1, by omega⟩} ∪ {z | z ⟨1, by omega⟩ < -(u ^ 2)} := by
            intro z hz
            change u ^ 2 < |z ⟨1, by omega⟩| at hz
            rcases lt_or_ge (z ⟨1, by omega⟩) 0 with hneg | hpos
            · right; change z ⟨1, by omega⟩ < -(u ^ 2); rw [abs_of_neg hneg] at hz; linarith
            · left; change u ^ 2 < z ⟨1, by omega⟩; rw [abs_of_nonneg hpos] at hz; exact hz
          have hmu2 := le_trans (measure_mono (μ := stdGauss (m r + 2)) hsub2)
            (measure_union_le (μ := stdGauss (m r + 2)) _ _)
          have hto2 := ENNReal.toReal_mono
            (ENNReal.add_ne_top.mpr ⟨measure_ne_top (stdGauss (m r + 2)) _,
              measure_ne_top (stdGauss (m r + 2)) _⟩) hmu2
          rw [ENNReal.toReal_add (measure_ne_top (stdGauss (m r + 2)) _)
            (measure_ne_top (stdGauss (m r + 2)) _)] at hto2
          have hpos_p : ((stdGauss (m r + 2)) {z | u ^ 2 < z ⟨1, by omega⟩}).toReal = gaussTail (u ^ 2) := by
            have hpre : {z : Fin (m r + 2) → ℝ | u ^ 2 < z ⟨1, by omega⟩} =
                Function.eval ⟨1, by omega⟩ ⁻¹' Set.Ioi (u ^ 2) := rfl
            have hmp := measurePreserving_eval (fun _ : Fin (m r + 2) => gaussianReal 0 1) ⟨1, by omega⟩
            rw [hpre, stdGauss, ← Measure.map_apply hmp.measurable measurableSet_Ioi, hmp.map_eq,
              ← gaussTail_eq_Ioi]
          have hneg_p : ((stdGauss (m r + 2)) {z | z ⟨1, by omega⟩ < -(u ^ 2)}).toReal = gaussTail (u ^ 2) := by
            have hpre : {z : Fin (m r + 2) → ℝ | z ⟨1, by omega⟩ < -(u ^ 2)} =
                Function.eval ⟨1, by omega⟩ ⁻¹' Set.Iio (-(u ^ 2)) := rfl
            have hmp := measurePreserving_eval (fun _ : Fin (m r + 2) => gaussianReal 0 1) ⟨1, by omega⟩
            rw [hpre, stdGauss, ← Measure.map_apply hmp.measurable measurableSet_Iio, hmp.map_eq,
              gaussianReal_Iio_eq_Iic, gaussianReal_Iic_neg_eq_Ici]
            rfl
          rw [hpos_p, hneg_p] at hto2
          have htail := gaussTail_le_exp (sq_nonneg u)
          have hm1 : (1 : ℝ) ≤ (m r : ℝ) := by exact_mod_cast (by omega : 1 ≤ m r)
          have h3_le : (m r : ℝ) ^ (-3 : ℝ) ≤ (m r : ℝ) ^ (-2.1609 : ℝ) :=
            Real.rpow_le_rpow_of_exponent_le hm1 (by norm_num)
          linarith
        -- Term 3: `P(z 0 > 1.47 u) = Q(1.47 u) ≤ m^{-2.1609}`.
        have hT3 : ((stdGauss (m r + 2)) {z | (147 / 100 : ℝ) * u < z ⟨0, by omega⟩}).toReal ≤
            (m r : ℝ) ^ (-2.1609 : ℝ) := by
          have hpre : {z : Fin (m r + 2) → ℝ | (147 / 100 : ℝ) * u < z ⟨0, by omega⟩} =
              Function.eval ⟨0, by omega⟩ ⁻¹' Set.Ioi ((147 / 100 : ℝ) * u) := rfl
          have hmp := measurePreserving_eval (fun _ : Fin (m r + 2) => gaussianReal 0 1) ⟨0, by omega⟩
          rw [hpre, stdGauss, ← Measure.map_apply hmp.measurable measurableSet_Ioi, hmp.map_eq,
            ← gaussTail_eq_Ioi]
          have h := gaussTail_mul_uParam_le (by omega : 1 ≤ m r) (by norm_num : (0 : ℝ) ≤ 147 / 100)
          convert h using 2
          norm_num
        linarith
      calc pep (C1 n) ⟨0, pow_pos (by norm_num) _⟩ ⟨0, pow_pos (by norm_num) _⟩ 1 *
            pep (auxCode2 (m r) hm1024) ⟨0, by omega⟩ ⟨1, by omega⟩ 1
          ≤ 1 * pep (auxCode2 (m r) hm1024) ⟨0, by omega⟩ ⟨1, by omega⟩ 1 :=
            mul_le_mul_of_nonneg_right (pep_le_one _ _ _ 1) (pep_nonneg _ _ _ 1)
        _ = pep (auxCode2 (m r) hm1024) ⟨0, by omega⟩ ⟨1, by omega⟩ 1 := one_mul _
        _ ≤ 3 * (m r : ℝ) ^ (-2.1609 : ℝ) := haux1
    -- Lower bound at `s = 16 / 9`: `pep (Cseq n) (i0seq n) (j0seq n) (16/9) ≥ (c0 / (8 u)) m^{-1.8496}`.
    have hlower169 : (c0 / (8 * u)) * (m r : ℝ) ^ (-1.8496 : ℝ) ≤
        pep (Cseq n) (i0seq n) (j0seq n) (16 / 9 : ℝ) := by
      rw [hpep_eq (16 / 9 : ℝ)]
      have hC1_good : (1 / 2 : ℝ) ≤
          pep (C1 n) ⟨0, pow_pos (by norm_num) _⟩ ⟨0, pow_pos (by norm_num) _⟩ (16 / 9 : ℝ) := by
        have hser := hC1 n (16 / 9 : ℝ) (by norm_num) ⟨0, pow_pos (by norm_num) _⟩
        have h1 := serOf_eq_one_sub_pep_self (C1 n) ⟨0, pow_pos (by norm_num) _⟩ (16 / 9 : ℝ)
        linarith
      have haux_low : (c0 / (4 * u)) * (m r : ℝ) ^ (-1.8496 : ℝ) ≤
          pep (auxCode2 (m r) hm1024) ⟨0, by omega⟩ ⟨1, by omega⟩ (16 / 9 : ℝ) := by
        let box : Fin (m r + 2) → Set ℝ := fun k =>
          if k.1 = 0 then Set.Ioi ((136 / 100 : ℝ) * u)
          else if k.1 = 1 then Set.Icc (-(u ^ 2)) (u ^ 2)
          else Set.Iic u
        have hsqrt169 : Real.sqrt (16 / 9 : ℝ) = 4 / 3 := by
          have : (16 / 9 : ℝ) = (4 / 3 : ℝ) ^ 2 := by norm_num
          rw [this, Real.sqrt_sq (by norm_num)]
        have hsub : Set.univ.pi box ⊆ {z : Fin (m r + 2) → ℝ |
            scaleAdd (auxWord2 (m r) ⟨0, by omega⟩) z (16 / 9 : ℝ) ∈
              mlVoronoi (auxCode2 (m r) hm1024) ⟨1, by omega⟩} := by
          intro z hz
          refine (auxCode2_voronoi_1_iff hm1024 z (by norm_num : (0 : ℝ) < 16 / 9)).mpr ?_
          rw [hsqrt169]
          have hz0 : (136 / 100 : ℝ) * u < z ⟨0, by omega⟩ := by
            have := hz ⟨0, by omega⟩ (Set.mem_univ _)
            simpa [box] using this
          have hz1_mem : z ⟨1, by omega⟩ ∈ Set.Icc (-(u ^ 2)) (u ^ 2) := by
            have := hz ⟨1, by omega⟩ (Set.mem_univ _)
            simpa [box] using this
          have hz1_abs : |z ⟨1, by omega⟩| ≤ u ^ 2 := abs_le.mpr hz1_mem
          have hp := hpert_eval (16 / 9 : ℝ) (z ⟨1, by omega⟩) (by norm_num)
            (by rw [hsqrt169]; norm_num) hz1_abs
          rw [hsqrt169] at hp
          have hp_hi := (abs_le.mp hp).2
          refine ⟨by change (4 / 3 : ℝ) * u < z ⟨0, by omega⟩; linarith only [hz0, hu_pos], fun k hk => ?_⟩
          have hzk : z k ≤ u := by
            have := hz k (Set.mem_univ _)
            have hk0 : k.1 ≠ 0 := by omega
            have hk1 : k.1 ≠ 1 := by omega
            simpa [-Fin.val_eq_zero_iff, box, hk0, hk1] using this
          change 2 * z k - (4 / 3 : ℝ) / 2 * u - (4 / 3 : ℝ) * delta ^ 2 / (2 * u) +
            delta / u * z ⟨1, by omega⟩ < z ⟨0, by omega⟩
          have hrew : 2 * z k - (4 / 3 : ℝ) / 2 * u - (4 / 3 : ℝ) * delta ^ 2 / (2 * u) +
              delta / u * z ⟨1, by omega⟩ =
              2 * z k - (4 / 3 : ℝ) / 2 * u +
                (-(4 / 3 * delta ^ 2) / (2 * u) + delta / u * z ⟨1, by omega⟩) := by ring
          linarith only [hz0, hzk, hp_hi, hrew, hu_pos]
        have hmu := ENNReal.toReal_mono (measure_ne_top (stdGauss (m r + 2)) _)
          (measure_mono (μ := stdGauss (m r + 2)) hsub)
        rw [stdGauss, Measure.pi_pi] at hmu
        let t0 : Fin (m r + 2) := ⟨0, by omega⟩
        let t1 : Fin (m r + 2) := ⟨1, by omega⟩
        have ht01 : t0 ≠ t1 := by intro h; have : (0 : ℕ) = 1 := congrArg Fin.val h; omega
        have hprod : ∏ k : Fin (m r + 2), (gaussianReal 0 1) (box k) =
            (gaussianReal 0 1) (Set.Ioi ((136 / 100 : ℝ) * u)) *
            (gaussianReal 0 1) (Set.Icc (-(u ^ 2)) (u ^ 2)) *
            ((gaussianReal 0 1) (Set.Iic u)) ^ (m r) := by
          rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ t0),
            ← Finset.mul_prod_erase _ _ (Finset.mem_erase.mpr ⟨ht01.symm, Finset.mem_univ t1⟩),
            ← mul_assoc]
          have h0 : box t0 = Set.Ioi ((136 / 100 : ℝ) * u) := by simp [box, t0]
          have h1 : box t1 = Set.Icc (-(u ^ 2)) (u ^ 2) := by simp [box, t1]
          have hrest : ∏ k ∈ (Finset.univ.erase t0).erase t1, (gaussianReal 0 1) (box k) =
              ((gaussianReal 0 1) (Set.Iic u)) ^ (m r) := by
            have hcongr : ∀ k ∈ (Finset.univ.erase t0).erase t1,
                (gaussianReal 0 1) (box k) = (gaussianReal 0 1) (Set.Iic u) := by
              intro k hk
              have hk1 : k.1 ≠ 1 := fun h => (Finset.mem_erase.mp hk).1 (Fin.ext h)
              have hk0 : k.1 ≠ 0 := fun h =>
                (Finset.mem_erase.mp (Finset.mem_erase.mp hk).2).1 (Fin.ext h)
              simp [-Fin.val_eq_zero_iff, box, hk0, hk1]
            rw [Finset.prod_congr rfl hcongr, Finset.prod_const,
              Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨ht01.symm, Finset.mem_univ t1⟩),
              Finset.card_erase_of_mem (Finset.mem_univ t0), Finset.card_fin]
            congr 1
          rw [h0, h1, hrest]
        rw [hprod, ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_pow,
          ← gaussTail_eq_Ioi, gaussianReal_Iic_eq_one_sub_Ici] at hmu
        -- Factor 1 lower bound: `gaussTail (1.36 u) ≥ (c0 / u) m^{-1.8496}`.
        have hF1 : (c0 / u) * (m r : ℝ) ^ (-1.8496 : ℝ) ≤ gaussTail ((136 / 100 : ℝ) * u) := by
          have htail := gaussTail_ge_interval (t := (136 / 100 : ℝ) * u) (h := 1 / u)
            (by positivity) (one_div_pos.mpr hu_pos)
          have hsq : -((136 / 100 : ℝ) * u + 1 / u) ^ 2 / 2 =
              -((136 / 100 : ℝ) * u) ^ 2 / 2 + (-(136 / 100 : ℝ) - 1 / (2 * u ^ 2)) := by
            field_simp [hu_pos.ne'] <;> ring
          rw [hsq, Real.exp_add, exp_neg_sq_uParam_div_two (by omega) (136 / 100)] at htail
          have hpow136 : -((136 / 100 : ℝ) ^ 2) = -1.8496 := by norm_num
          rw [hpow136] at htail
          have hexp_ge : Real.exp (-(136 / 100 : ℝ) - 1 / 2) ≤
              Real.exp (-(136 / 100 : ℝ) - 1 / (2 * u ^ 2)) := by
            refine Real.exp_le_exp.mpr ?_
            have hu2 : (1 : ℝ) ≤ u ^ 2 := by nlinarith
            have hdiv : 1 / (2 * u ^ 2) ≤ 1 / 2 :=
              div_le_div_of_nonneg_left (by norm_num) (by norm_num) (by linarith)
            linarith
          have hsqrt_ne : Real.sqrt (2 * Real.pi) ≠ 0 := (Real.sqrt_pos.mpr (by positivity)).ne'
          calc (c0 / u) * (m r : ℝ) ^ (-1.8496 : ℝ)
              = ((1 / u) / Real.sqrt (2 * Real.pi)) *
                  ((m r : ℝ) ^ (-1.8496 : ℝ) * Real.exp (-(136 / 100 : ℝ) - 1 / 2)) := by
                dsimp only [c0]
                field_simp [hu_pos.ne', hsqrt_ne]
            _ ≤ ((1 / u) / Real.sqrt (2 * Real.pi)) *
                  ((m r : ℝ) ^ (-1.8496 : ℝ) * Real.exp (-(136 / 100 : ℝ) - 1 / (2 * u ^ 2))) :=
                mul_le_mul_of_nonneg_left
                  (mul_le_mul_of_nonneg_left hexp_ge (by positivity)) (by positivity)
            _ ≤ gaussTail ((136 / 100 : ℝ) * u) := htail
        -- Factor 2 lower bound: `(gaussianReal 0 1) (Icc (-u^2) (u^2)) ≥ 1/2`.
        have hF2 : (1 / 2 : ℝ) ≤ ((gaussianReal 0 1) (Set.Icc (-(u ^ 2)) (u ^ 2))).toReal := by
          have hcompl : (Set.Icc (-(u ^ 2)) (u ^ 2))ᶜ = Set.Iio (-(u ^ 2)) ∪ Set.Ioi (u ^ 2) := by
            ext x
            simp only [Set.mem_compl_iff, Set.mem_Icc, Set.mem_union, Set.mem_Iio, Set.mem_Ioi]
            constructor
            · intro h; by_cases h1 : x < -(u ^ 2); · exact Or.inl h1
              · exact Or.inr (lt_of_not_ge fun h2 => h ⟨le_of_not_gt h1, h2⟩)
            · rintro (h | h) ⟨h1, h2⟩ <;> linarith
          have hc_le : ((gaussianReal 0 1) (Set.Icc (-(u ^ 2)) (u ^ 2))ᶜ).toReal ≤ 2 * gaussTail (u ^ 2) := by
            rw [hcompl]
            have h1 := measure_union_le (μ := gaussianReal 0 1) (Set.Iio (-(u ^ 2))) (Set.Ioi (u ^ 2))
            have h2 := ENNReal.toReal_mono
              (ENNReal.add_ne_top.mpr ⟨measure_ne_top (gaussianReal 0 1) _,
                measure_ne_top (gaussianReal 0 1) _⟩) h1
            rw [ENNReal.toReal_add (measure_ne_top (gaussianReal 0 1) _)
                (measure_ne_top (gaussianReal 0 1) _),
              gaussianReal_Iio_eq_Iic, gaussianReal_Iic_neg_eq_Ici, ← gaussTail_eq_Ioi] at h2
            change _ ≤ _ at h2
            unfold gaussTail at *
            linarith
          have hprob_eq : ((gaussianReal 0 1) (Set.Icc (-(u ^ 2)) (u ^ 2))).toReal =
              1 - ((gaussianReal 0 1) (Set.Icc (-(u ^ 2)) (u ^ 2))ᶜ).toReal := by
            have hc := prob_compl_eq_one_sub (μ := gaussianReal 0 1) (measurableSet_Icc (a := -(u ^ 2)) (b := u ^ 2))
            have hto := congrArg ENNReal.toReal hc
            rw [ENNReal.toReal_sub_of_le prob_le_one ENNReal.one_ne_top, ENNReal.toReal_one] at hto
            linarith
          have htail := gaussTail_le_exp (sq_nonneg u)
          linarith
        -- Factor 3 lower bound: `(1 - Q(u)) ^ m ≥ 1 - m Q(u) ≥ 1 - 1 / (u √(2π)) ≥ 1/2`.
        have hF3 : (1 / 2 : ℝ) ≤ (1 - gaussTail u) ^ (m r) := by
          have hbern := one_sub_mul_le_pow (gaussTail_nonneg u) (gaussTail_le_one u) (m r)
          have hmills := gaussTail_le_mills hu_pos
          have hexp_u : Real.exp (-u ^ 2 / 2) = (m r : ℝ)⁻¹ := by
            have h1 := exp_neg_sq_uParam_div_two (by omega : 1 ≤ m r) 1
            simpa [u, one_mul, one_pow, Real.rpow_neg_one] using h1
          rw [hexp_u] at hmills
          have hmQ : (m r : ℝ) * gaussTail u ≤ 1 / (u * Real.sqrt (2 * Real.pi)) := by
            have hmul := mul_le_mul_of_nonneg_left hmills hm_pos.le
            have hcancel : (m r : ℝ) * ((m r : ℝ)⁻¹ / (u * Real.sqrt (2 * Real.pi))) =
                1 / (u * Real.sqrt (2 * Real.pi)) := by
              field_simp [hm_pos.ne', hu_pos.ne', (Real.sqrt_pos.mpr (by positivity)).ne']
            linarith
          linarith
        have hprod_ge : (c0 / (4 * u)) * (m r : ℝ) ^ (-1.8496 : ℝ) ≤
            gaussTail ((136 / 100 : ℝ) * u) *
              ((gaussianReal 0 1) (Set.Icc (-(u ^ 2)) (u ^ 2))).toReal *
              (1 - gaussTail u) ^ (m r) := by
          have h12 : (c0 / u) * (m r : ℝ) ^ (-1.8496 : ℝ) * (1 / 2) ≤
              gaussTail ((136 / 100 : ℝ) * u) *
                ((gaussianReal 0 1) (Set.Icc (-(u ^ 2)) (u ^ 2))).toReal :=
            mul_le_mul hF1 hF2 (by norm_num) (gaussTail_nonneg _)
          have h123 := mul_le_mul h12 hF3 (by norm_num) (mul_nonneg (gaussTail_nonneg _) ENNReal.toReal_nonneg)
          have hlhs : (c0 / u) * (m r : ℝ) ^ (-1.8496 : ℝ) * (1 / 2) * (1 / 2) =
              (c0 / (4 * u)) * (m r : ℝ) ^ (-1.8496 : ℝ) := by ring
          linarith
        exact le_trans hprod_ge hmu
      have h123 := mul_le_mul hC1_good haux_low (by positivity) (pep_nonneg _ _ _ _)
      have hlhs : (1 / 2 : ℝ) * ((c0 / (4 * u)) * (m r : ℝ) ^ (-1.8496 : ℝ)) =
          (c0 / (8 * u)) * (m r : ℝ) ^ (-1.8496 : ℝ) := by ring
      linarith
    exact lt_of_le_of_lt hupper1 (lt_of_lt_of_le hcross hlower169)
  refine ⟨Nseq, Bseq, Cseq, i0seq, j0seq, ?_, ?_, ?_, ?_, ?_, hpep_inc, ?_⟩
  · intro n; dsimp only [Nseq]; omega
  · intro n heq
    have h1 := congrArg (Fin.cast (pow_add 2 (k (seqR n)) (seqR n))) heq
    have h2 : finProdFinEquiv (⟨0, pow_pos (by norm_num : 0 < 2) (k (seqR n))⟩, Fin.cast (hmr_add2 n) ⟨0, by omega⟩) =
        finProdFinEquiv (⟨0, pow_pos (by norm_num : 0 < 2) (k (seqR n))⟩, Fin.cast (hmr_add2 n) ⟨1, by omega⟩) := by
      simpa [i0seq, j0seq] using h1
    have h3 := congrArg Prod.snd (finProdFinEquiv.injective h2)
    have h4 : (0 : ℕ) = 1 := congrArg Fin.val h3
    omega
  · -- `Nseq n → ∞`.
    refine Filter.tendsto_atTop_mono (fun n => ?_) (hL_top.comp hseqR_top)
    dsimp only [Nseq, Function.comp_apply]; push_cast
    linarith [Nat.cast_nonneg (α := ℝ) (m (seqR n))]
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
    have hdom_zero : Tendsto (fun n : ℕ => |(Bseq n : ℝ) / (Nseq n : ℝ) - 1 / 2|) atTop (𝓝 0) := by
      have hbound : ∀ n : ℕ,
          |(Bseq n : ℝ) / (Nseq n : ℝ) - 1 / 2| ≤
            (L (seqR n) : ℝ) ^ (-(1 : ℝ) / 8) + 2 / (m (seqR n) : ℝ) := by
        intro n
        let r := seqR n
        have hm1024 := (hr₀ r (Nat.le_add_right r₀ n)).2.1
        have hk1 := (hr₀ r (Nat.le_add_right r₀ n)).2.2.2.1
        have hLpos : (0 : ℝ) < (L r : ℝ) := by positivity
        have hNpos : (0 : ℝ) < (Nseq n : ℝ) := by dsimp only [Nseq]; positivity
        have hL_le_N : (L r : ℝ) ≤ (Nseq n : ℝ) := by
          dsimp only [Nseq]; push_cast; linarith [Nat.cast_nonneg (α := ℝ) (m r)]
        have hN_eq : (Nseq n : ℝ) = (L r : ℝ) + ((m r : ℝ) + 2) := by dsimp only [Nseq]; push_cast; ring
        have hk_hi : (k r : ℝ) ≤ (L r : ℝ) / 2 - (L r : ℝ) ^ ((7 : ℝ) / 8) := by
          refine Nat.floor_le ?_
          by_contra hneg
          have h0 : k r = 0 := Nat.floor_eq_zero.mpr (by linarith)
          omega
        have hk_lo : (L r : ℝ) / 2 - (L r : ℝ) ^ ((7 : ℝ) / 8) - 1 ≤ (k r : ℝ) := by
          have := Nat.lt_floor_add_one ((L r : ℝ) / 2 - (L r : ℝ) ^ ((7 : ℝ) / 8))
          linarith
        have hr_le : (r : ℝ) ≤ (m r : ℝ) := by
          have hlin : ∀ d : ℕ, d + 5 ≤ 2 ^ (d + 3) := by
            intro d
            induction d with
            | zero => norm_num
            | succ d ih => rw [show d + 1 + 3 = (d + 3) + 1 by omega, pow_succ]; omega
          have hr11 := (hr₀ r (Nat.le_add_right r₀ n)).1
          have h1 : (r - 3) + 5 ≤ 2 ^ ((r - 3) + 3) := hlin (r - 3)
          have hr_eq : (r - 3) + 3 = r := by omega
          rw [hr_eq] at h1
          have hrm : r ≤ m r := by dsimp only [m]; omega
          exact_mod_cast hrm
        have hB_eq : (Bseq n : ℝ) = (k r : ℝ) + (r : ℝ) := by dsimp only [Bseq]; push_cast; rfl
        have hdiff_eq : (Bseq n : ℝ) / (Nseq n : ℝ) - 1 / 2 =
            (2 * (k r : ℝ) + 2 * (r : ℝ) - (L r : ℝ) - ((m r : ℝ) + 2)) / (2 * (Nseq n : ℝ)) := by
          rw [hB_eq, hN_eq]
          field_simp [hNpos.ne'] <;> ring
        rw [hdiff_eq, abs_div, abs_of_pos (by positivity : (0 : ℝ) < 2 * (Nseq n : ℝ))]
        have hm10 : (10 : ℝ) ≤ (m r : ℝ) := by exact_mod_cast (by omega : 10 ≤ m r)
        have hL78_nn : 0 ≤ (L r : ℝ) ^ ((7 : ℝ) / 8) := by positivity
        have hr_nn : 0 ≤ (r : ℝ) := Nat.cast_nonneg (α := ℝ) r
        have hnum_abs : |2 * (k r : ℝ) + 2 * (r : ℝ) - (L r : ℝ) - ((m r : ℝ) + 2)| ≤
            2 * (L r : ℝ) ^ ((7 : ℝ) / 8) + 4 * (m r : ℝ) ^ 2 := by
          rw [abs_le]
          constructor <;> nlinarith
        have hstep1 : |2 * (k r : ℝ) + 2 * (r : ℝ) - (L r : ℝ) - ((m r : ℝ) + 2)| / (2 * (Nseq n : ℝ)) ≤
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
      have ht1 : Tendsto (fun n : ℕ => (L (seqR n) : ℝ) ^ (-(1 : ℝ) / 8)) atTop (𝓝 0) := by
        have ht := (tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1 / 8)).comp (hL_top.comp hseqR_top)
        exact ht.congr fun n => by simp only [Function.comp_apply, neg_div]
      have ht2 : Tendsto (fun n : ℕ => 2 / (m (seqR n) : ℝ)) atTop (𝓝 0) :=
        tendsto_const_nhds.div_atTop (hm_top.comp hseqR_top)
      have hsum := ht1.add ht2
      rw [add_zero] at hsum
      exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hsum
        (Filter.Eventually.of_forall fun _ => abs_nonneg _)
        (Filter.Eventually.of_forall hbound)
    rw [tendsto_iff_norm_sub_tendsto_zero]
    simpa [Real.norm_eq_abs] using hdom_zero
  · -- Uniformly vanishing MAXIMAL error for all `s ≥ 1` and all codewords `i`.
    intro ε hε
    have herr_tend : Tendsto (fun n : ℕ =>
        Real.exp (-Real.sqrt (L (seqR n) : ℝ) / 32) +
          3 * (m (seqR n) : ℝ) ^ (-(1 : ℝ) / 4)) atTop (𝓝 0) := by
      have h1 : Tendsto (fun n : ℕ => Real.exp (-Real.sqrt (L (seqR n) : ℝ) / 32)) atTop (𝓝 0) := by
        have hsqrt := Real.tendsto_sqrt_atTop.comp (hL_top.comp hseqR_top)
        have hneg := (Filter.tendsto_neg_atTop_atBot.comp hsqrt).atBot_div_const (by norm_num : (0 : ℝ) < 32)
        simpa [Function.comp_def] using Real.tendsto_exp_atBot.comp hneg
      have h2 : Tendsto (fun n : ℕ => 3 * (m (seqR n) : ℝ) ^ (-(1 : ℝ) / 4)) atTop (𝓝 0) := by
        have ht := ((tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1 / 4)).comp
          (hm_top.comp hseqR_top)).const_mul 3
        simpa [Function.comp_def, neg_div] using ht
      simpa using h1.add h2
    obtain ⟨n₀, hn₀⟩ := Filter.eventually_atTop.mp (herr_tend.eventually (gt_mem_nhds hε))
    refine ⟨n₀, fun n hn s hs i => ?_⟩
    let r := seqR n
    have hm1024 := (hr₀ r (Nat.le_add_right r₀ n)).2.1
    let p := finProdFinEquiv.symm (Fin.cast (pow_add 2 (k r) r) i)
    have hi_eq : i = Fin.cast (pow_add 2 (k r) r).symm (finProdFinEquiv p) := by
      ext
      have h := finProdFinEquiv.apply_symm_apply (Fin.cast (pow_add 2 (k r) r) i)
      exact (congrArg Fin.val h).symm
    have hser_prod : serOf (Cseq n) i s =
        serOf (C1 n) p.1 s + serOf (C2 n) p.2 s - serOf (C1 n) p.1 s * serOf (C2 n) p.2 s := by
      rw [hi_eq]
      unfold Cseq prodCodePow
      rw [serOf_reindexCode]
      have hc : Fin.cast (pow_add 2 (k r) r) (Fin.cast (pow_add 2 (k r) r).symm (finProdFinEquiv p)) =
          finProdFinEquiv p := by ext; rfl
      rw [hc, serOf_prodCode]
    have h1 := hC1 n s hs p.1
    have h2 : serOf (C2 n) p.2 s ≤ 3 * (m r : ℝ) ^ (-(1 : ℝ) / 4) := by
      unfold C2
      rw [serOf_reindexCode]
      exact serOf_auxCode2_le hm1024 _ hs
    have hnn : 0 ≤ serOf (C1 n) p.1 s * serOf (C2 n) p.2 s :=
      mul_nonneg (serOf_nonneg _ _ _) (serOf_nonneg _ _ _)
    have hlt := hn₀ n hn
    linarith
  · -- Non-convexity of `pep (Cseq n) (i0seq n) (j0seq n)` on `[1, ∞)` via `antitoneOn_of_convexOn_bddAbove`.
    intro n hconv
    have hanti := antitoneOn_of_convexOn_bddAbove hconv (fun x _ => pep_le_one _ _ _ x)
    have hge := hanti (by norm_num : (1 : ℝ) ∈ Set.Ici (1 : ℝ))
      (by norm_num : (16 / 9 : ℝ) ∈ Set.Ici (1 : ℝ)) (by norm_num)
    exact absurd (hpep_inc n) (not_lt_of_ge hge)

end ErrorProbConvexity
