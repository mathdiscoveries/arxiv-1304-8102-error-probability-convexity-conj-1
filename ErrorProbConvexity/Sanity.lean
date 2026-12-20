/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import ErrorProbConvexity

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-!
# Sanity Checks, Hypothesis-Satisfiability Witnesses, and Negative Tests

Provides 2 hypothesis-satisfiability witnesses and 1 binder-inhabitation witness
for the 3 parametrized lemmas, 3 existential conclusion-instantiation checks for
the 3 closed existential theorems, affirmative evaluations of the concrete
equal-energy codes and definitions (`EqualEnergyCode`, `mlVoronoi`,
`awgnCapacity`, `codeRate`, `hammingDist`, `energyOneError`, `auxCode1`, `auxCode2`),
and negative counterexamples showing why key hypotheses (`0 < N`, `hbdd`, convexity,
strict Voronoi ties, equal energy) are genuinely load-bearing.
-/

@[expose] public section

namespace ErrorProbConvexity.Sanity

open ErrorProbConvexity

/-- Concrete antipodal equal-energy code `{+1, -1}` in dimension `N = 1` (`M = 2`). -/
def antipodalCode : EqualEnergyCode 1 2 where
  codeword i _ := if i.1 = 0 then 1 else -1
  injective i j h := by
    have h0 := congrFun h 0
    fin_cases i <;> fin_cases j <;> simp at h0 ⊢ <;> norm_num at h0
  energy i := by
    fin_cases i <;> simp [normSq]

/-! ### Hypothesis-Satisfiability, Binder-Inhabitation, and Existential Instantiation Checks -/

/-- Hypothesis-satisfiability witness for `convexOn_snr_rescaling_iff` (`0 < N`). -/
theorem convexOn_snr_rescaling_iff_nonvacuous :
    ∃ (N : ℕ) (_ : 0 < N) (f : ℝ → ℝ), True :=
  ⟨2, by norm_num, fun _ => 0, trivial⟩

/-- Binder-inhabitation witness for `serOf_antitoneOn_Ioi` (no separate propositional hypotheses beyond an `EqualEnergyCode` instance). -/
theorem serOf_antitoneOn_Ioi_nonvacuous :
    ∃ (N : ℕ) (M : ℕ) (C : EqualEnergyCode N M) (i : Fin M), True :=
  ⟨1, 2, antipodalCode, 0, trivial⟩

/-- Hypothesis-satisfiability witness for `antitoneOn_of_convexOn_bddAbove`. -/
theorem antitoneOn_of_convexOn_bddAbove_nonvacuous :
    ∃ (f : ℝ → ℝ) (a : ℝ) (B : ℝ)
      (_ : ConvexOn ℝ (Set.Ici a) f)
      (_ : ∀ x ∈ Set.Ici a, f x ≤ B), True :=
  ⟨fun _ => 0, 1, 1, convexOn_const 0 (convex_Ici 1), fun _ _ => zero_le_one, trivial⟩

/-- Existential conclusion-instantiation check for the closed theorem `spherical_capacity_code_exists`. -/
theorem spherical_capacity_code_exists_nonvacuous :
    ∃ (L : ℕ) (_ : 0 < L)
      (C : EqualEnergyCode L (2 ^ Nat.floor ((L : ℝ) / 2 - (L : ℝ) ^ ((7 : ℝ) / 8)))),
      (∀ i, serOf C i 1 ≤ Real.exp (-Real.sqrt (L : ℝ) / 32)) ∧ True := by
  obtain ⟨L₀, hSph⟩ := spherical_capacity_code_exists
  let L := max L₀ 1
  obtain ⟨C, hC⟩ := hSph L (le_max_left L₀ 1)
  exact ⟨L, lt_of_lt_of_le Nat.zero_lt_one (le_max_right L₀ 1), C, fun i => hC 1 le_rfl i, trivial⟩

/-- Existential conclusion-instantiation check for the closed theorem `refutation_avg_ser_and_ber_convexity`. -/
theorem refutation_avg_ser_and_ber_convexity_nonvacuous :
    ∃ (N B : ℕ) (C : EqualEnergyCode N (2 ^ B)) (label : Fin (2 ^ B) ≃ (Fin B → Bool)),
      0 < N ∧ 0 < B ∧
      ¬ ConvexOn ℝ (Set.Ici (1 : ℝ)) (avgSER C) ∧
      ¬ ConvexOn ℝ (Set.Ici (1 : ℝ)) (avgBER C label) ∧ True := by
  obtain ⟨N, B, C, label, hN, hB, _, _, _, _, hSER, hBER⟩ := refutation_avg_ser_and_ber_convexity
  exact ⟨N 0, B 0, C 0, label 0, hN 0, hB 0, hSER 0, hBER 0, trivial⟩

/-- Existential conclusion-instantiation check for the closed theorem `refutation_max_error_pep_convexity`. -/
theorem refutation_max_error_pep_convexity_nonvacuous :
    ∃ (N B : ℕ) (C : EqualEnergyCode N (2 ^ B)) (i₀ j₀ : Fin (2 ^ B)),
      0 < N ∧ i₀ ≠ j₀ ∧
      pep C i₀ j₀ 1 < pep C i₀ j₀ (16 / 9 : ℝ) ∧
      ¬ ConvexOn ℝ (Set.Ici (1 : ℝ)) (pep C i₀ j₀) ∧ True := by
  obtain ⟨N, B, C, i₀, j₀, hN, hne, _, _, _, hinc, hnc⟩ := refutation_max_error_pep_convexity
  exact ⟨N 0, B 0, C 0, i₀ 0, j₀ 0, hN 0, hne 0, hinc 0, hnc 0, trivial⟩

/-! ### Affirmative Sanity Checks -/

theorem sanity_awgnCapacity_one : awgnCapacity 1 = 1 / 2 := by
  unfold awgnCapacity
  norm_num

theorem sanity_codeRate_pow2 (N k : ℕ) : codeRate N (2 ^ k) = (k : ℝ) / (N : ℝ) := by
  unfold codeRate
  rw [Nat.cast_pow, Nat.cast_ofNat, Real.log_pow]
  have hlog2 : Real.log 2 ≠ 0 := (Real.log_pos (by norm_num)).ne'
  field_simp [hlog2]

theorem sanity_antipodal_voronoi_pos :
    (fun _ : Fin 1 => (1 : ℝ)) ∈ mlVoronoi antipodalCode 0 := by
  intro k hk
  fin_cases k
  · exact absurd rfl hk
  · simp [antipodalCode, distSq]

theorem sanity_antipodal_voronoi_neg :
    (fun _ : Fin 1 => (-1 : ℝ)) ∈ mlVoronoi antipodalCode 1 := by
  intro k hk
  fin_cases k
  · simp [antipodalCode, distSq]
    norm_num
  · exact absurd rfl hk

theorem sanity_auxCode1_exists :
    ∃ C : EqualEnergyCode (2 ^ 6 * 2 ^ 6 + 1) (2 ^ 6 * 2 ^ 6),
      ∀ i, normSq (C.codeword i) = ((2 ^ 6 * 2 ^ 6 + 1 : ℕ) : ℝ) :=
  ⟨auxCode1 6 le_rfl, (auxCode1 6 le_rfl).energy⟩

theorem sanity_auxCode2_exists :
    ∃ C : EqualEnergyCode (1024 + 2) (1024 + 2),
      ∀ i, normSq (C.codeword i) = ((1024 + 2 : ℕ) : ℝ) :=
  ⟨auxCode2 1024 le_rfl, (auxCode2 1024 le_rfl).energy⟩

/-! ### Negative Counterexamples (Hypotheses Are Load-Bearing) -/

/-- Negative test 1: Dropping the upper-bound hypothesis `hbdd` breaks
`antitoneOn_of_convexOn_bddAbove`: `energyOneError 1 id` is convex on `[1, ∞)` yet strictly increasing. -/
theorem neg_convex_unbounded_not_antitone :
    ConvexOn ℝ (Set.Ici (1 : ℝ)) (energyOneError 1 (fun x : ℝ => x)) ∧
      ¬ AntitoneOn (energyOneError 1 (fun x : ℝ => x)) (Set.Ici (1 : ℝ)) := by
  have hid : energyOneError 1 (fun x : ℝ => x) = fun x => x := by
    funext x; simp [energyOneError]
  rw [hid]
  refine ⟨convexOn_id (convex_Ici 1), fun hanti => ?_⟩
  have h := hanti (by norm_num : (1 : ℝ) ∈ Set.Ici (1 : ℝ))
    (by norm_num : (2 : ℝ) ∈ Set.Ici (1 : ℝ)) (by norm_num)
  linarith

/-- Negative test 2: Dropping convexity breaks `antitoneOn_of_convexOn_bddAbove`:
`energyOneError 1 (fun x => -1 / x)` is bounded above by `0` on `[1, ∞)` yet strictly increasing. -/
theorem neg_bounded_nonconvex_not_antitone :
    (∀ x ∈ Set.Ici (1 : ℝ), energyOneError 1 (fun t : ℝ => (-1 / t : ℝ)) x ≤ 0) ∧
      ¬ AntitoneOn (energyOneError 1 (fun t : ℝ => (-1 / t : ℝ))) (Set.Ici (1 : ℝ)) := by
  have hfn : energyOneError 1 (fun t : ℝ => (-1 / t : ℝ)) = fun x => -1 / x := by
    funext x; simp [energyOneError]
  rw [hfn]
  refine ⟨fun x hx => ?_, fun hanti => ?_⟩
  · have hx1 : (1 : ℝ) ≤ x := Set.mem_Ici.mp hx
    have hpos : (0 : ℝ) < x := by linarith
    exact div_nonpos_of_nonpos_of_nonneg (by norm_num) hpos.le
  · have h := hanti (by norm_num : (1 : ℝ) ∈ Set.Ici (1 : ℝ))
      (by norm_num : (2 : ℝ) ∈ Set.Ici (1 : ℝ)) (by norm_num)
    norm_num at h

/-- Negative test 3: Dropping `0 < N` breaks `convexOn_snr_rescaling_iff`: at `N = 0`,
`energyOneError 0 f γ = f 0` is constant and always convex even when `f` is non-convex. -/
theorem neg_rescaling_fails_at_zero :
    ∃ f : ℝ → ℝ,
      ConvexOn ℝ (Set.Ici ((0 : ℕ) : ℝ)) (energyOneError 0 f) ∧
        ¬ ConvexOn ℝ (Set.Ici (1 : ℝ)) f := by
  refine ⟨fun x => -x ^ 2, ?_, ?_⟩
  · have hconst : energyOneError 0 (fun x : ℝ => -x ^ 2) = fun _ => 0 := by
      funext γ
      simp [energyOneError]
    rw [hconst]
    exact convexOn_const 0 (convex_Ici _)
  · intro hconv
    have hmid := hconv.2 (by norm_num : (1 : ℝ) ∈ Set.Ici (1 : ℝ))
      (by norm_num : (3 : ℝ) ∈ Set.Ici (1 : ℝ)) (by norm_num : (0 : ℝ) ≤ 1 / 2)
      (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
    simp only [smul_eq_mul] at hmid
    norm_num at hmid

/-- Negative test 4: Points on a tie hyperplane belong to neither strict ML Voronoi cell. -/
theorem neg_origin_not_in_antipodal_voronoi :
    (fun _ : Fin 1 => (0 : ℝ)) ∉ mlVoronoi antipodalCode 0 ∧
      (fun _ : Fin 1 => (0 : ℝ)) ∉ mlVoronoi antipodalCode 1 := by
  constructor
  · intro h
    have hlt := h 1 (by decide)
    simp [antipodalCode, distSq] at hlt
  · intro h
    have hlt := h 0 (by decide)
    simp [antipodalCode, distSq] at hlt

/-- Negative test 5: `codeRate` at `M = 1` is `0`, strictly below `awgnCapacity 1 = 1/2`. -/
theorem neg_trivial_code_below_capacity (N : ℕ) :
    codeRate N 1 < awgnCapacity 1 := by
  rw [sanity_awgnCapacity_one]
  unfold codeRate
  simp

/-- Negative test 6: Zero vector fails equal-energy normalization in dimension `N = 1`. -/
theorem neg_zero_not_equal_energy_dim1 :
    normSq (fun _ : Fin 1 => (0 : ℝ)) ≠ ((1 : ℕ) : ℝ) := by
  simp [normSq]

/-! ### Complete Affirmative and Negative Coverage for All Challenge Definitions -/

/-- Explicit 1-bit binary labeling for `antipodalCode`. -/
def antipodalLabel : Fin 2 ≃ (Fin 1 → Bool) where
  toFun i _ := decide (i.1 = 1)
  invFun f := if f 0 then 1 else 0
  left_inv i := by fin_cases i <;> decide
  right_inv f := by
    funext t
    fin_cases t
    cases hf : f 0 <;> simp [hf]

theorem sanity_pos_stdGauss_univ : stdGauss 1 Set.univ = 1 :=
  MeasureTheory.measure_univ

theorem sanity_neg_stdGauss_empty : stdGauss 1 ∅ ≠ 1 := by
  simp

theorem sanity_pos_dot_ones :
    dot (fun _ : Fin 1 => (1 : ℝ)) (fun _ : Fin 1 => (1 : ℝ)) = 1 := by
  simp [dot]

theorem sanity_neg_dot_zero :
    dot (fun _ : Fin 1 => (1 : ℝ)) (fun _ : Fin 1 => (0 : ℝ)) ≠ 1 := by
  simp [dot]

theorem sanity_pos_distSq_antipodal :
    distSq (fun _ : Fin 1 => (1 : ℝ)) (fun _ : Fin 1 => (-1 : ℝ)) = 4 := by
  simp [distSq]
  norm_num

theorem sanity_neg_distSq_antipodal :
    distSq (fun _ : Fin 1 => (1 : ℝ)) (fun _ : Fin 1 => (-1 : ℝ)) ≠ 0 := by
  rw [sanity_pos_distSq_antipodal]
  norm_num

theorem sanity_pos_scaleAdd_one :
    scaleAdd (fun _ : Fin 1 => (1 : ℝ)) (fun _ : Fin 1 => (2 : ℝ)) 1 = fun _ => 3 := by
  funext i
  simp [scaleAdd]
  norm_num

theorem sanity_neg_scaleAdd_one :
    scaleAdd (fun _ : Fin 1 => (1 : ℝ)) (fun _ : Fin 1 => (2 : ℝ)) 1 ≠ fun _ => 1 := by
  rw [sanity_pos_scaleAdd_one]
  intro h
  have h0 := congrFun h 0
  norm_num at h0

theorem sanity_neg_equalEnergyCode_distinct :
    ¬ ∃ C : EqualEnergyCode 1 2, C.codeword 0 = C.codeword 1 := by
  rintro ⟨C, h⟩
  exact absurd (C.injective h) (by decide)

theorem sanity_neg_mlVoronoi_origin :
    (fun _ : Fin 1 => (0 : ℝ)) ∉ mlVoronoi antipodalCode 0 :=
  neg_origin_not_in_antipodal_voronoi.1

private lemma antipodal_scaleAdd_zero (i : Fin 2) (z : Fin 1 → ℝ) :
    scaleAdd (antipodalCode.codeword i) z 0 = antipodalCode.codeword i := by
  funext t
  simp [scaleAdd]

private lemma antipodal_codeword_mem_voronoi (i : Fin 2) :
    antipodalCode.codeword i ∈ mlVoronoi antipodalCode i := by
  fin_cases i
  · simpa [antipodalCode] using sanity_antipodal_voronoi_pos
  · simpa [antipodalCode] using sanity_antipodal_voronoi_neg

private lemma antipodal_pep_zero_eq (i j : Fin 2) :
    pep antipodalCode i j 0 = if i = j then 1 else 0 := by
  unfold pep
  by_cases hij : i = j
  · subst hij
    have huniv : {z : Fin 1 → ℝ | scaleAdd (antipodalCode.codeword i) z 0 ∈ mlVoronoi antipodalCode i} =
        Set.univ := by
      ext z
      simp [antipodal_scaleAdd_zero, antipodal_codeword_mem_voronoi i]
    rw [huniv, MeasureTheory.measure_univ]
    simp
  · have hemp : {z : Fin 1 → ℝ | scaleAdd (antipodalCode.codeword i) z 0 ∈ mlVoronoi antipodalCode j} =
        ∅ := by
      ext z
      simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, antipodal_scaleAdd_zero]
      intro hmem
      have hlt := hmem i hij
      have h0 : distSq (antipodalCode.codeword i) (antipodalCode.codeword i) = 0 := by
        simp [distSq]
      have hnn : 0 ≤ distSq (antipodalCode.codeword i) (antipodalCode.codeword j) := by
        unfold distSq
        exact Finset.sum_nonneg fun _ _ => sq_nonneg _
      linarith
    rw [hemp]
    simp [hij]

theorem sanity_pos_pep_self_zero : pep antipodalCode 0 0 0 = 1 := by
  rw [antipodal_pep_zero_eq]
  simp

theorem sanity_neg_pep_cross_zero : pep antipodalCode 0 1 0 ≠ 1 := by
  rw [antipodal_pep_zero_eq]
  simp

private lemma antipodal_serOf_zero (i : Fin 2) : serOf antipodalCode i 0 = 0 := by
  unfold serOf
  have hemp : {z : Fin 1 → ℝ | scaleAdd (antipodalCode.codeword i) z 0 ∉ mlVoronoi antipodalCode i} =
      ∅ := by
    ext z
    simp [antipodal_scaleAdd_zero, antipodal_codeword_mem_voronoi i]
  rw [hemp]
  simp

theorem sanity_pos_serOf_zero : serOf antipodalCode 0 0 = 0 :=
  antipodal_serOf_zero 0

theorem sanity_neg_serOf_zero : serOf antipodalCode 0 0 ≠ 1 := by
  rw [antipodal_serOf_zero]
  norm_num

theorem sanity_pos_avgSER_zero : avgSER antipodalCode 0 = 0 := by
  unfold avgSER
  simp [antipodal_serOf_zero]

theorem sanity_neg_avgSER_zero : avgSER antipodalCode 0 ≠ 1 := by
  rw [sanity_pos_avgSER_zero]
  norm_num

theorem sanity_pos_hammingDist_diff :
    hammingDist (fun _ : Fin 1 => false) (fun _ : Fin 1 => true) = 1 := by
  decide

theorem sanity_neg_hammingDist_same :
    hammingDist (fun _ : Fin 1 => false) (fun _ : Fin 1 => false) ≠ 1 := by
  decide

theorem sanity_pos_avgBER_zero : avgBER antipodalCode antipodalLabel 0 = 0 := by
  unfold avgBER
  have hzero : ∀ i j : Fin 2,
      (hammingDist (antipodalLabel i) (antipodalLabel j) : ℝ) * pep antipodalCode i j 0 = 0 := by
    intro i j
    rw [antipodal_pep_zero_eq]
    by_cases hij : i = j
    · subst hij
      have hd : hammingDist (antipodalLabel i) (antipodalLabel i) = 0 := by
        simp [hammingDist]
      simp [hd]
    · simp [hij]
  simp [hzero]

theorem sanity_neg_avgBER_zero : avgBER antipodalCode antipodalLabel 0 ≠ 1 := by
  rw [sanity_pos_avgBER_zero]
  norm_num

theorem sanity_pos_energyOneError_linear :
    energyOneError 2 (fun x : ℝ => x) 4 = 2 := by
  simp [energyOneError]
  norm_num

theorem sanity_neg_energyOneError_linear :
    energyOneError 2 (fun x : ℝ => x) 4 ≠ 4 := by
  rw [sanity_pos_energyOneError_linear]
  norm_num

theorem sanity_neg_awgnCapacity_one : awgnCapacity 1 ≠ 0 := by
  rw [sanity_awgnCapacity_one]
  norm_num

theorem sanity_neg_codeRate_pow2 : codeRate 1 (2 ^ 1) ≠ 0 := by
  rw [sanity_codeRate_pow2]
  norm_num

end ErrorProbConvexity.Sanity
