/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import ErrorProbConvexity.GaussianTools

import Mathlib.Data.Fintype.Card
import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Cartesian Product Codes, Separable ML Decoding, and Binary Labelings

Exact factorization of ML Voronoi cells, decoded-pair PEP, conditional SER,
average SER bounds, and the exact weighted-average product BER identity for the
Cartesian product of two equal-energy codes `C₁` in `ℝ^L` and `C₂` in `ℝ^D`.
Also provides explicit computable binary labelings `bitEquiv` and `prodLabel`,
and the exact Hamming-weight sum identity `2 * ∑ b, hammingDist a b = B * 2^B`.
-/

@[expose] public section

namespace ErrorProbConvexity

open scoped BigOperators ENNReal NNReal
open MeasureTheory ProbabilityTheory

/-! ## Vector Concatenation and Product Equal-Energy Codes -/

/-- Index cast equivalence `Fin a ≃ Fin b` from an equality `a = b`. -/
def finCastEquiv {a b : ℕ} (h : a = b) : Fin a ≃ Fin b where
  toFun := Fin.cast h
  invFun := Fin.cast h.symm
  left_inv i := by ext; rfl
  right_inv i := by ext; rfl

/-- Concatenate `x : Fin L → ℝ` and `y : Fin D → ℝ` into `Fin (L + D) → ℝ`. -/
def concatVec {L D : ℕ} (x : Fin L → ℝ) (y : Fin D → ℝ) : Fin (L + D) → ℝ :=
  fun idx => Sum.elim x y (finSumFinEquiv.symm idx)

lemma concatVec_left {L D : ℕ} (x : Fin L → ℝ) (y : Fin D → ℝ) (i : Fin L) :
    concatVec x y (finSumFinEquiv (Sum.inl i)) = x i := by
  simp [concatVec]

lemma concatVec_right {L D : ℕ} (x : Fin L → ℝ) (y : Fin D → ℝ) (j : Fin D) :
    concatVec x y (finSumFinEquiv (Sum.inr j)) = y j := by
  simp [concatVec]

lemma concatVec_injective {L D : ℕ} {x₁ x₂ : Fin L → ℝ} {y₁ y₂ : Fin D → ℝ}
    (h : concatVec x₁ y₁ = concatVec x₂ y₂) : x₁ = x₂ ∧ y₁ = y₂ := by
  constructor
  · funext i
    have hi := congrFun h (finSumFinEquiv (Sum.inl i))
    simpa [concatVec] using hi
  · funext j
    have hj := congrFun h (finSumFinEquiv (Sum.inr j))
    simpa [concatVec] using hj

lemma normSq_concatVec {L D : ℕ} (x : Fin L → ℝ) (y : Fin D → ℝ) :
    normSq (concatVec x y) = normSq x + normSq y := by
  unfold normSq concatVec
  rw [← finSumFinEquiv.sum_comp, Fintype.sum_sum_type]
  simp

lemma distSq_concatVec {L D : ℕ} (x₁ x₂ : Fin L → ℝ) (y₁ y₂ : Fin D → ℝ) :
    distSq (concatVec x₁ y₁) (concatVec x₂ y₂) = distSq x₁ x₂ + distSq y₁ y₂ := by
  unfold distSq concatVec
  rw [← finSumFinEquiv.sum_comp, Fintype.sum_sum_type]
  simp

lemma scaleAdd_concatVec {L D : ℕ} (x z₁ : Fin L → ℝ) (y z₂ : Fin D → ℝ) (s : ℝ) :
    scaleAdd (concatVec x y) (concatVec z₁ z₂) s =
      concatVec (scaleAdd x z₁ s) (scaleAdd y z₂ s) := by
  funext idx
  unfold scaleAdd concatVec
  cases h : finSumFinEquiv.symm idx <;> simp

/-- Cartesian product of two equal-energy codes `C₁` in `ℝ^L` and `C₂` in `ℝ^D`. -/
def prodCode {L D M₁ M₂ : ℕ} (C₁ : EqualEnergyCode L M₁) (C₂ : EqualEnergyCode D M₂) :
    EqualEnergyCode (L + D) (M₁ * M₂) where
  codeword m := concatVec (C₁.codeword (finProdFinEquiv.symm m).1)
    (C₂.codeword (finProdFinEquiv.symm m).2)
  injective m₁ m₂ hm := by
    obtain ⟨h1, h2⟩ := concatVec_injective hm
    have hp : finProdFinEquiv.symm m₁ = finProdFinEquiv.symm m₂ :=
      Prod.ext (C₁.injective h1) (C₂.injective h2)
    exact finProdFinEquiv.symm.injective hp
  energy m := by
    rw [normSq_concatVec, C₁.energy, C₂.energy, Nat.cast_add]

lemma prodCode_codeword_pair {L D M₁ M₂ : ℕ} (C₁ : EqualEnergyCode L M₁)
    (C₂ : EqualEnergyCode D M₂) (i₁ : Fin M₁) (i₂ : Fin M₂) :
    (prodCode C₁ C₂).codeword (finProdFinEquiv (i₁, i₂)) =
      concatVec (C₁.codeword i₁) (C₂.codeword i₂) := by
  change concatVec (C₁.codeword (finProdFinEquiv.symm (finProdFinEquiv (i₁, i₂))).1)
    (C₂.codeword (finProdFinEquiv.symm (finProdFinEquiv (i₁, i₂))).2) = _
  rw [finProdFinEquiv.symm_apply_apply]

/-- Nearest-neighbor ML Voronoi decoding separates cleanly across the two product factors. -/
lemma mlVoronoi_prodCode_iff {L D M₁ M₂ : ℕ} (C₁ : EqualEnergyCode L M₁)
    (C₂ : EqualEnergyCode D M₂) (y₁ : Fin L → ℝ) (y₂ : Fin D → ℝ)
    (j₁ : Fin M₁) (j₂ : Fin M₂) :
    concatVec y₁ y₂ ∈ mlVoronoi (prodCode C₁ C₂) (finProdFinEquiv (j₁, j₂)) ↔
      y₁ ∈ mlVoronoi C₁ j₁ ∧ y₂ ∈ mlVoronoi C₂ j₂ := by
  constructor
  · intro h
    constructor
    · intro k₁ hk₁
      have hne : finProdFinEquiv (k₁, j₂) ≠ finProdFinEquiv (j₁, j₂) := by
        intro heq
        have hp := finProdFinEquiv.injective heq
        exact hk₁ (congrArg Prod.fst hp)
      have hlt := h (finProdFinEquiv (k₁, j₂)) hne
      rw [prodCode_codeword_pair, prodCode_codeword_pair,
        distSq_concatVec, distSq_concatVec] at hlt
      linarith
    · intro k₂ hk₂
      have hne : finProdFinEquiv (j₁, k₂) ≠ finProdFinEquiv (j₁, j₂) := by
        intro heq
        have hp := finProdFinEquiv.injective heq
        exact hk₂ (congrArg Prod.snd hp)
      have hlt := h (finProdFinEquiv (j₁, k₂)) hne
      rw [prodCode_codeword_pair, prodCode_codeword_pair,
        distSq_concatVec, distSq_concatVec] at hlt
      linarith
  · rintro ⟨h₁, h₂⟩ k hk
    let p := finProdFinEquiv.symm k
    have hk_eq : k = finProdFinEquiv p := (finProdFinEquiv.apply_symm_apply k).symm
    rw [hk_eq, prodCode_codeword_pair, prodCode_codeword_pair,
      distSq_concatVec, distSq_concatVec]
    have hp_ne : p ≠ (j₁, j₂) := by
      intro heq
      apply hk
      rw [hk_eq, heq]
    by_cases h1eq : p.1 = j₁
    · have h2ne : p.2 ≠ j₂ := by
        intro h2eq
        exact hp_ne (Prod.ext h1eq h2eq)
      rw [h1eq]
      linarith [h₂ p.2 h2ne]
    · by_cases h2eq : p.2 = j₂
      · rw [h2eq]
        linarith [h₁ p.1 h1eq]
      · linarith [h₁ p.1 h1eq, h₂ p.2 h2eq]

/-- `concatVec` pushes `(stdGauss L).prod (stdGauss D)` to `stdGauss (L + D)`. -/
lemma measurePreserving_concatVec (L D : ℕ) :
    MeasurePreserving (fun p : (Fin L → ℝ) × (Fin D → ℝ) => concatVec p.1 p.2)
      ((stdGauss L).prod (stdGauss D)) (stdGauss (L + D)) := by
  have h1 := measurePreserving_sumPiEquivProdPi_symm
    (fun _ : Fin L ⊕ Fin D => gaussianReal 0 1)
  have h2 := measurePreserving_piCongrLeft
    (fun _ : Fin (L + D) => gaussianReal 0 1) finSumFinEquiv
  have hcomp := h2.comp h1
  have hfn : ((MeasurableEquiv.piCongrLeft (fun _ : Fin (L + D) => ℝ) finSumFinEquiv) ∘
      (MeasurableEquiv.sumPiEquivProdPi (fun _ : Fin L ⊕ Fin D => ℝ)).symm) =
      fun p : (Fin L → ℝ) × (Fin D → ℝ) => concatVec p.1 p.2 := by
    funext ⟨x, y⟩ idx
    obtain ⟨s, rfl⟩ := finSumFinEquiv.surjective idx
    simp only [Function.comp_apply, MeasurableEquiv.coe_piCongrLeft,
      Equiv.piCongrLeft_apply_apply, MeasurableEquiv.coe_sumPiEquivProdPi_symm,
      concatVec, Equiv.symm_apply_apply]
    cases s <;> rfl
  simpa only [hfn, stdGauss] using hcomp

/-- Exact PEP factorization for Cartesian product codes:
`PEP((i₁, i₂) → (j₁, j₂); s) = PEP(i₁ → j₁; s) * PEP(i₂ → j₂; s)`. -/
lemma pep_prodCode {L D M₁ M₂ : ℕ} (C₁ : EqualEnergyCode L M₁) (C₂ : EqualEnergyCode D M₂)
    (i₁ j₁ : Fin M₁) (i₂ j₂ : Fin M₂) (s : ℝ) :
    pep (prodCode C₁ C₂) (finProdFinEquiv (i₁, i₂)) (finProdFinEquiv (j₁, j₂)) s =
      pep C₁ i₁ j₁ s * pep C₂ i₂ j₂ s := by
  unfold pep
  let S : Set (Fin (L + D) → ℝ) :=
    {z | scaleAdd ((prodCode C₁ C₂).codeword (finProdFinEquiv (i₁, i₂))) z s ∈
      mlVoronoi (prodCode C₁ C₂) (finProdFinEquiv (j₁, j₂))}
  have hS_meas : MeasurableSet S :=
    (measurable_scaleAdd _ s) (mlVoronoi_measurableSet _ _)
  have hmp := measurePreserving_concatVec L D
  have hpre : (fun p : (Fin L → ℝ) × (Fin D → ℝ) => concatVec p.1 p.2) ⁻¹' S =
      {z₁ | scaleAdd (C₁.codeword i₁) z₁ s ∈ mlVoronoi C₁ j₁} ×ˢ
      {z₂ | scaleAdd (C₂.codeword i₂) z₂ s ∈ mlVoronoi C₂ j₂} := by
    ext ⟨z₁, z₂⟩
    simp only [Set.mem_preimage, Set.mem_ofPred_eq, Set.mem_prod, S, prodCode_codeword_pair,
      scaleAdd_concatVec, mlVoronoi_prodCode_iff]
  change ((stdGauss (L + D)) S).toReal = _
  rw [← hmp.map_eq, Measure.map_apply hmp.measurable hS_meas, hpre, Measure.prod_prod,
    ENNReal.toReal_mul]

/-- Exact individual SER formula for a Cartesian product code. -/
lemma serOf_prodCode {L D M₁ M₂ : ℕ} (C₁ : EqualEnergyCode L M₁) (C₂ : EqualEnergyCode D M₂)
    (i₁ : Fin M₁) (i₂ : Fin M₂) (s : ℝ) :
    serOf (prodCode C₁ C₂) (finProdFinEquiv (i₁, i₂)) s =
      serOf C₁ i₁ s + serOf C₂ i₂ s - serOf C₁ i₁ s * serOf C₂ i₂ s := by
  rw [serOf_eq_one_sub_pep_self, pep_prodCode]
  have h1 : pep C₁ i₁ i₁ s = 1 - serOf C₁ i₁ s := by
    linarith [serOf_eq_one_sub_pep_self C₁ i₁ s]
  have h2 : pep C₂ i₂ i₂ s = 1 - serOf C₂ i₂ s := by
    linarith [serOf_eq_one_sub_pep_self C₂ i₂ s]
  rw [h1, h2]
  ring

/-- Average SER bounds for a Cartesian product code when the first factor has
maximal symbol error at most `ε₁`. -/
lemma avgSER_prodCode_bounds {L D M₁ M₂ : ℕ} (hM₁ : 0 < M₁) (hM₂ : 0 < M₂)
    (C₁ : EqualEnergyCode L M₁) (C₂ : EqualEnergyCode D M₂) {s ε₁ : ℝ}
    (hmax : ∀ i₁ : Fin M₁, serOf C₁ i₁ s ≤ ε₁) :
    (1 - ε₁) * avgSER C₂ s ≤ avgSER (prodCode C₁ C₂) s ∧
      avgSER (prodCode C₁ C₂) s ≤ ε₁ + avgSER C₂ s := by
  have hM₁pos : (0 : ℝ) < (M₁ : ℝ) := Nat.cast_pos.mpr hM₁
  have hM₂pos : (0 : ℝ) < (M₂ : ℝ) := Nat.cast_pos.mpr hM₂
  have hsum_eq : ∑ m : Fin (M₁ * M₂), serOf (prodCode C₁ C₂) m s =
      ∑ i₁ : Fin M₁, ∑ i₂ : Fin M₂,
        (serOf C₁ i₁ s + serOf C₂ i₂ s - serOf C₁ i₁ s * serOf C₂ i₂ s) := by
    rw [← finProdFinEquiv.sum_comp, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun i₁ _ => Finset.sum_congr rfl fun i₂ _ => ?_
    exact serOf_prodCode C₁ C₂ i₁ i₂ s
  have hlow_pt : ∀ i₁ : Fin M₁, ∀ i₂ : Fin M₂,
      (1 - ε₁) * serOf C₂ i₂ s ≤
        serOf C₁ i₁ s + serOf C₂ i₂ s - serOf C₁ i₁ s * serOf C₂ i₂ s := by
    intro i₁ i₂
    have h1 := serOf_nonneg C₁ i₁ s
    have h2 := serOf_nonneg C₂ i₂ s
    have h3 := hmax i₁
    nlinarith
  have hhigh_pt : ∀ i₁ : Fin M₁, ∀ i₂ : Fin M₂,
      serOf C₁ i₁ s + serOf C₂ i₂ s - serOf C₁ i₁ s * serOf C₂ i₂ s ≤
        ε₁ + serOf C₂ i₂ s := by
    intro i₁ i₂
    have h1 := serOf_nonneg C₁ i₁ s
    have h2 := serOf_nonneg C₂ i₂ s
    have h3 := hmax i₁
    nlinarith
  unfold avgSER
  rw [hsum_eq, Nat.cast_mul]
  constructor
  · have hsum_low : ∑ i₁ : Fin M₁, ∑ i₂ : Fin M₂, ((1 - ε₁) * serOf C₂ i₂ s) ≤
        ∑ i₁ : Fin M₁, ∑ i₂ : Fin M₂,
          (serOf C₁ i₁ s + serOf C₂ i₂ s - serOf C₁ i₁ s * serOf C₂ i₂ s) :=
      Finset.sum_le_sum fun i₁ _ => Finset.sum_le_sum fun i₂ _ => hlow_pt i₁ i₂
    have hval : ∑ _i₁ : Fin M₁, ∑ i₂ : Fin M₂, ((1 - ε₁) * serOf C₂ i₂ s) =
        (M₁ : ℝ) * ((1 - ε₁) * ∑ i₂ : Fin M₂, serOf C₂ i₂ s) := by
      simp [Finset.mul_sum]
    rw [hval] at hsum_low
    have hmul := mul_le_mul_of_nonneg_left hsum_low (by positivity : (0 : ℝ) ≤ 1 / ((M₁ : ℝ) * (M₂ : ℝ)))
    have hlhs : 1 / ((M₁ : ℝ) * (M₂ : ℝ)) * ((M₁ : ℝ) * ((1 - ε₁) * ∑ i₂ : Fin M₂, serOf C₂ i₂ s)) =
        (1 - ε₁) * (1 / (M₂ : ℝ) * ∑ i₂ : Fin M₂, serOf C₂ i₂ s) := by
      field_simp [hM₁pos.ne', hM₂pos.ne']
    linarith
  · have hsum_high : ∑ i₁ : Fin M₁, ∑ i₂ : Fin M₂,
        (serOf C₁ i₁ s + serOf C₂ i₂ s - serOf C₁ i₁ s * serOf C₂ i₂ s) ≤
        ∑ i₁ : Fin M₁, ∑ i₂ : Fin M₂, (ε₁ + serOf C₂ i₂ s) :=
      Finset.sum_le_sum fun i₁ _ => Finset.sum_le_sum fun i₂ _ => hhigh_pt i₁ i₂
    have hval : ∑ _i₁ : Fin M₁, ∑ i₂ : Fin M₂, (ε₁ + serOf C₂ i₂ s) =
        (M₁ : ℝ) * ((M₂ : ℝ) * ε₁ + ∑ i₂ : Fin M₂, serOf C₂ i₂ s) := by
      simp [Finset.sum_add_distrib]
      ring
    rw [hval] at hsum_high
    have hmul := mul_le_mul_of_nonneg_left hsum_high (by positivity : (0 : ℝ) ≤ 1 / ((M₁ : ℝ) * (M₂ : ℝ)))
    have hrhs : 1 / ((M₁ : ℝ) * (M₂ : ℝ)) * ((M₁ : ℝ) * ((M₂ : ℝ) * ε₁ + ∑ i₂ : Fin M₂, serOf C₂ i₂ s)) =
        ε₁ + 1 / (M₂ : ℝ) * ∑ i₂ : Fin M₂, serOf C₂ i₂ s := by
      field_simp [hM₁pos.ne', hM₂pos.ne']
    linarith

/-! ## Binary Labelings, Hamming Weight Sum, and Exact Product BER Identity -/

/-- Equivalence between `Bool` and `Fin 2`. -/
def boolEquivFin2 : Bool ≃ Fin 2 where
  toFun b := if b then 1 else 0
  invFun i := i.1 == 1
  left_inv b := by cases b <;> rfl
  right_inv i := by fin_cases i <;> rfl

/-- Computable binary labeling `Fin (2^B) ≃ (Fin B → Bool)`. -/
def bitEquiv : (B : ℕ) → Fin (2 ^ B) ≃ (Fin B → Bool)
  | 0 =>
      { toFun := fun _ i => Fin.elim0 i
        invFun := fun _ => ⟨0, by norm_num⟩
        left_inv := fun i => by fin_cases i; rfl
        right_inv := fun f => funext fun i => Fin.elim0 i }
  | B + 1 =>
      let eProd := (finCastEquiv (by rw [pow_succ, mul_comm] : 2 ^ (B + 1) = 2 * 2 ^ B)).trans
        finProdFinEquiv.symm
      let eSplit : (Fin 2 × Fin (2 ^ B)) ≃ (Bool × (Fin B → Bool)) :=
        boolEquivFin2.symm.prodCongr (bitEquiv B)
      let eCons : (Bool × (Fin B → Bool)) ≃ (Fin (B + 1) → Bool) :=
        { toFun := fun p => Fin.cons p.1 p.2
          invFun := fun f => (f 0, fun i => f i.succ)
          left_inv := fun ⟨b, g⟩ => by ext <;> simp
          right_inv := fun f => by
            funext i
            refine Fin.cases ?_ ?_ i <;> simp }
      (eProd.trans eSplit).trans eCons

/-- Reindex a code along a cardinality equality `M₁ = M₂`. -/
def reindexCode {N M₁ M₂ : ℕ} (h : M₁ = M₂) (C : EqualEnergyCode N M₁) :
    EqualEnergyCode N M₂ where
  codeword i := C.codeword (Fin.cast h.symm i)
  injective i j hij := by
    have h1 := C.injective hij
    exact Fin.ext (by simpa using congrArg Fin.val h1)
  energy i := C.energy (Fin.cast h.symm i)

lemma pep_reindexCode {N M₁ M₂ : ℕ} (h : M₁ = M₂) (C : EqualEnergyCode N M₁)
    (i j : Fin M₂) (s : ℝ) :
    pep (reindexCode h C) i j s = pep C (Fin.cast h.symm i) (Fin.cast h.symm j) s := by
  unfold pep mlVoronoi reindexCode
  congr 3
  ext z
  simp only [Set.mem_ofPred_eq]
  constructor
  · intro hz k hk
    have hne : Fin.cast h k ≠ j := fun heq => hk (by
      have := congrArg (Fin.cast h.symm) heq
      simpa using this)
    simpa using hz (Fin.cast h k) hne
  · intro hz k hk
    have hne : Fin.cast h.symm k ≠ Fin.cast h.symm j := fun heq => hk (by
      have := congrArg (Fin.cast h) heq
      simpa using this)
    exact hz (Fin.cast h.symm k) hne

lemma serOf_reindexCode {N M₁ M₂ : ℕ} (h : M₁ = M₂) (C : EqualEnergyCode N M₁)
    (i : Fin M₂) (s : ℝ) :
    serOf (reindexCode h C) i s = serOf C (Fin.cast h.symm i) s := by
  rw [serOf_eq_one_sub_pep_self, serOf_eq_one_sub_pep_self, pep_reindexCode]

lemma avgSER_reindexCode {N M₁ M₂ : ℕ} (h : M₁ = M₂) (C : EqualEnergyCode N M₁) (s : ℝ) :
    avgSER (reindexCode h C) s = avgSER C s := by
  subst h
  rfl

/-- Product code with binary message count `2 ^ (B₁ + B₂)`. -/
def prodCodePow {L D B₁ B₂ : ℕ} (C₁ : EqualEnergyCode L (2 ^ B₁))
    (C₂ : EqualEnergyCode D (2 ^ B₂)) : EqualEnergyCode (L + D) (2 ^ (B₁ + B₂)) :=
  reindexCode (pow_add 2 B₁ B₂).symm (prodCode C₁ C₂)

/-- Product binary labeling concatenating a `B₁`-bit label and a `B₂`-bit label. -/
def prodLabel {B₁ B₂ : ℕ} (label₁ : Fin (2 ^ B₁) ≃ (Fin B₁ → Bool))
    (label₂ : Fin (2 ^ B₂) ≃ (Fin B₂ → Bool)) :
    Fin (2 ^ (B₁ + B₂)) ≃ (Fin (B₁ + B₂) → Bool) :=
  ((finCastEquiv (pow_add 2 B₁ B₂)).trans finProdFinEquiv.symm).trans
    ((label₁.prodCongr label₂).trans
      ((Equiv.sumArrowEquivProdArrow (Fin B₁) (Fin B₂) Bool).symm.trans
        (Equiv.arrowCongr finSumFinEquiv (Equiv.refl Bool))))

lemma hammingDist_prodLabel {B₁ B₂ : ℕ} (label₁ : Fin (2 ^ B₁) ≃ (Fin B₁ → Bool))
    (label₂ : Fin (2 ^ B₂) ≃ (Fin B₂ → Bool))
    (i₁ j₁ : Fin (2 ^ B₁)) (i₂ j₂ : Fin (2 ^ B₂)) :
    hammingDist
      (prodLabel label₁ label₂ (Fin.cast (pow_add 2 B₁ B₂).symm (finProdFinEquiv (i₁, i₂))))
      (prodLabel label₁ label₂ (Fin.cast (pow_add 2 B₁ B₂).symm (finProdFinEquiv (j₁, j₂)))) =
      hammingDist (label₁ i₁) (label₁ j₁) + hammingDist (label₂ i₂) (label₂ j₂) := by
  let p₁ := prodLabel label₁ label₂ (Fin.cast (pow_add 2 B₁ B₂).symm (finProdFinEquiv (i₁, i₂)))
  let p₂ := prodLabel label₁ label₂ (Fin.cast (pow_add 2 B₁ B₂).symm (finProdFinEquiv (j₁, j₂)))
  have hp_left : ∀ t : Fin B₁,
      (p₁ (finSumFinEquiv (Sum.inl t)) ≠ p₂ (finSumFinEquiv (Sum.inl t))) ↔
        (label₁ i₁ t ≠ label₁ j₁ t) := by
    intro t
    simp [p₁, p₂, prodLabel, finCastEquiv, Equiv.sumArrowEquivProdArrow]
  have hp_right : ∀ t : Fin B₂,
      (p₁ (finSumFinEquiv (Sum.inr t)) ≠ p₂ (finSumFinEquiv (Sum.inr t))) ↔
        (label₂ i₂ t ≠ label₂ j₂ t) := by
    intro t
    simp [p₁, p₂, prodLabel, finCastEquiv, Equiv.sumArrowEquivProdArrow]
  unfold hammingDist
  simp only [Finset.card_filter]
  rw [← finSumFinEquiv.sum_comp, Fintype.sum_sum_type]
  congr 1
  · refine Finset.sum_congr rfl fun t _ => ?_
    change (if p₁ (finSumFinEquiv (Sum.inl t)) ≠ p₂ (finSumFinEquiv (Sum.inl t)) then 1 else 0) =
      (if label₁ i₁ t ≠ label₁ j₁ t then 1 else 0)
    simp only [hp_left t]
  · refine Finset.sum_congr rfl fun t _ => ?_
    change (if p₁ (finSumFinEquiv (Sum.inr t)) ≠ p₂ (finSumFinEquiv (Sum.inr t)) then 1 else 0) =
      (if label₂ i₂ t ≠ label₂ j₂ t then 1 else 0)
    simp only [hp_right t]

lemma hammingDist_self {B : ℕ} (a : Fin B → Bool) : hammingDist a a = 0 := by
  simp [hammingDist]

lemma hammingDist_le {B : ℕ} (a b : Fin B → Bool) : hammingDist a b ≤ B := by
  unfold hammingDist
  calc (Finset.univ.filter (fun t : Fin B => a t ≠ b t)).card
      ≤ (Finset.univ : Finset (Fin B)).card := Finset.card_filter_le _ _
    _ = B := Finset.card_fin B

/-- Exact Hamming-distance sum over all `B`-bit strings: `2 * ∑ b, d_H(a, b) = B * 2^B`. -/
lemma two_mul_sum_hammingDist (B : ℕ) (a : Fin B → Bool) :
    2 * ∑ b : Fin B → Bool, hammingDist a b = B * 2 ^ B := by
  have hswap : ∑ b : Fin B → Bool, hammingDist a b =
      ∑ t : Fin B, (Finset.univ.filter (fun b : Fin B → Bool => a t ≠ b t)).card := by
    simp only [hammingDist, Finset.card_filter]
    exact Finset.sum_comm
  rw [hswap, Finset.mul_sum]
  have hbit : ∀ t : Fin B,
      2 * (Finset.univ.filter (fun b : Fin B → Bool => a t ≠ b t)).card = 2 ^ B := by
    intro t
    let flip : (Fin B → Bool) → (Fin B → Bool) := fun b => Function.update b t (!(b t))
    have hflip_inv : ∀ b : Fin B → Bool, flip (flip b) = b := by
      intro b
      funext s
      by_cases hs : s = t
      · subst hs; simp [flip]
      · simp [flip, hs]
    have hcard_eq : (Finset.univ.filter (fun b : Fin B → Bool => a t ≠ b t)).card =
        (Finset.univ.filter (fun b : Fin B → Bool => a t = b t)).card := by
      refine Finset.card_bij (fun b _ => flip b) ?_ ?_ ?_
      · intro b hb
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hb ⊢
        simp only [flip, Function.update_self]
        cases ha : a t <;> cases hbt : b t <;> simp_all
      · intro b₁ _ b₂ _ heq
        have := congrArg flip heq
        rwa [hflip_inv, hflip_inv] at this
      · intro b hb
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hb
        refine ⟨flip b, ?_, hflip_inv b⟩
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, flip, Function.update_self]
        cases ha : a t <;> cases hbt : b t <;> simp_all
    have hadd : (Finset.univ.filter (fun b : Fin B → Bool => a t ≠ b t)).card +
        (Finset.univ.filter (fun b : Fin B → Bool => a t = b t)).card =
        (Finset.univ : Finset (Fin B → Bool)).card := by
      have h1 := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin B → Bool)))
        (p := fun b => a t = b t)
      simpa [add_comm, ne_eq] using h1
    have htot : (Finset.univ : Finset (Fin B → Bool)).card = 2 ^ B := by
      rw [Finset.card_univ, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]
    omega
  simp_rw [hbit, Finset.sum_const, Finset.card_fin, smul_eq_mul]

/-- Exact product BER identity: for `0 < B₁`, `0 < B₂`, `0 < s`, `avgBER` of the
Cartesian product code is the exact bit-length weighted average of the factor BERs. -/
lemma avgBER_prodCodePow {L D B₁ B₂ : ℕ} (hB₁ : 0 < B₁) (hB₂ : 0 < B₂)
    (C₁ : EqualEnergyCode L (2 ^ B₁)) (C₂ : EqualEnergyCode D (2 ^ B₂))
    (label₁ : Fin (2 ^ B₁) ≃ (Fin B₁ → Bool))
    (label₂ : Fin (2 ^ B₂) ≃ (Fin B₂ → Bool)) {s : ℝ} (hs : 0 < s) :
    avgBER (prodCodePow C₁ C₂) (prodLabel label₁ label₂) s =
      ((B₁ : ℝ) / ((B₁ + B₂ : ℕ) : ℝ)) * avgBER C₁ label₁ s +
        ((B₂ : ℝ) / ((B₁ + B₂ : ℕ) : ℝ)) * avgBER C₂ label₂ s := by
  let e : Fin (2 ^ B₁) × Fin (2 ^ B₂) ≃ Fin (2 ^ (B₁ + B₂)) :=
    finProdFinEquiv.trans (finCastEquiv (pow_add 2 B₁ B₂).symm)
  have hsum :
      ∑ i : Fin (2 ^ (B₁ + B₂)), ∑ j : Fin (2 ^ (B₁ + B₂)),
        (hammingDist (prodLabel label₁ label₂ i) (prodLabel label₁ label₂ j) : ℝ) *
          pep (prodCodePow C₁ C₂) i j s =
      ((2 ^ B₂ : ℕ) : ℝ) *
        (∑ i₁ : Fin (2 ^ B₁), ∑ j₁ : Fin (2 ^ B₁),
          (hammingDist (label₁ i₁) (label₁ j₁) : ℝ) * pep C₁ i₁ j₁ s) +
      ((2 ^ B₁ : ℕ) : ℝ) *
        (∑ i₂ : Fin (2 ^ B₂), ∑ j₂ : Fin (2 ^ B₂),
          (hammingDist (label₂ i₂) (label₂ j₂) : ℝ) * pep C₂ i₂ j₂ s) := by
    rw [← e.sum_comp, Fintype.sum_prod_type]
    have hinner : ∀ i₁ : Fin (2 ^ B₁), ∀ i₂ : Fin (2 ^ B₂),
        ∑ j : Fin (2 ^ (B₁ + B₂)),
          (hammingDist (prodLabel label₁ label₂ (e (i₁, i₂)))
            (prodLabel label₁ label₂ j) : ℝ) *
            pep (prodCodePow C₁ C₂) (e (i₁, i₂)) j s =
        (∑ j₁ : Fin (2 ^ B₁), (hammingDist (label₁ i₁) (label₁ j₁) : ℝ) * pep C₁ i₁ j₁ s) +
        (∑ j₂ : Fin (2 ^ B₂), (hammingDist (label₂ i₂) (label₂ j₂) : ℝ) * pep C₂ i₂ j₂ s) := by
      intro i₁ i₂
      rw [← e.sum_comp, Fintype.sum_prod_type]
      have hterm : ∀ j₁ : Fin (2 ^ B₁), ∀ j₂ : Fin (2 ^ B₂),
          (hammingDist (prodLabel label₁ label₂ (e (i₁, i₂)))
            (prodLabel label₁ label₂ (e (j₁, j₂))) : ℝ) *
            pep (prodCodePow C₁ C₂) (e (i₁, i₂)) (e (j₁, j₂)) s =
          ((hammingDist (label₁ i₁) (label₁ j₁) : ℝ) * pep C₁ i₁ j₁ s) * pep C₂ i₂ j₂ s +
          pep C₁ i₁ j₁ s * ((hammingDist (label₂ i₂) (label₂ j₂) : ℝ) * pep C₂ i₂ j₂ s) := by
        intro j₁ j₂
        have hd := hammingDist_prodLabel label₁ label₂ i₁ j₁ i₂ j₂
        have hpep : pep (prodCodePow C₁ C₂) (e (i₁, i₂)) (e (j₁, j₂)) s =
            pep C₁ i₁ j₁ s * pep C₂ i₂ j₂ s := by
          unfold prodCodePow e finCastEquiv
          simp only [Equiv.trans_apply, Equiv.coe_fn_mk]
          rw [pep_reindexCode]
          simpa using pep_prodCode C₁ C₂ i₁ j₁ i₂ j₂ s
        have hhd : hammingDist (prodLabel label₁ label₂ (e (i₁, i₂)))
            (prodLabel label₁ label₂ (e (j₁, j₂))) =
            hammingDist (label₁ i₁) (label₁ j₁) + hammingDist (label₂ i₂) (label₂ j₂) := hd
        rw [hhd, hpep, Nat.cast_add]
        ring
      simp_rw [hterm, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_mul,
        sum_pep_eq_one C₁ i₁ hs, sum_pep_eq_one C₂ i₂ hs, mul_one, one_mul]
    simp_rw [hinner, Finset.sum_add_distrib]
    congr 1
    · simp_rw [Finset.sum_const, Finset.card_fin, nsmul_eq_mul, ← Finset.mul_sum]
    · simp_rw [Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
  unfold avgBER
  rw [hsum]
  have hM₁ : (0 : ℝ) < ((2 ^ B₁ : ℕ) : ℝ) := by positivity
  have hM₂ : (0 : ℝ) < ((2 ^ B₂ : ℕ) : ℝ) := by positivity
  have hB₁r : (0 : ℝ) < (B₁ : ℝ) := Nat.cast_pos.mpr hB₁
  have hB₂r : (0 : ℝ) < (B₂ : ℝ) := Nat.cast_pos.mpr hB₂
  have hB12 : (0 : ℝ) < ((B₁ + B₂ : ℕ) : ℝ) := by positivity
  have hpow : ((2 ^ (B₁ + B₂) : ℕ) : ℝ) = ((2 ^ B₁ : ℕ) : ℝ) * ((2 ^ B₂ : ℕ) : ℝ) := by
    rw [pow_add, Nat.cast_mul]
  rw [hpow]
  field_simp [hM₁.ne', hM₂.ne', hB₁r.ne', hB₂r.ne', hB12.ne']

/-- Average BER is bounded above by the maximal symbol error rate. -/
lemma avgBER_le_maxSER {N M B : ℕ} (hM : 0 < M) (hB : 0 < B)
    (C : EqualEnergyCode N M) (label : Fin M ≃ (Fin B → Bool)) {s ε : ℝ} (hs : 0 < s)
    (hmax : ∀ i : Fin M, serOf C i s ≤ ε) :
    avgBER C label s ≤ ε := by
  have hMpos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr hM
  have hBpos : (0 : ℝ) < (B : ℝ) := Nat.cast_pos.mpr hB
  unfold avgBER
  have hrow : ∀ i : Fin M,
      ∑ j : Fin M, (hammingDist (label i) (label j) : ℝ) * pep C i j s ≤ (B : ℝ) * ε := by
    intro i
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i), hammingDist_self, Nat.cast_zero,
      zero_mul, zero_add]
    calc ∑ j ∈ Finset.univ.erase i, (hammingDist (label i) (label j) : ℝ) * pep C i j s
        ≤ ∑ j ∈ Finset.univ.erase i, (B : ℝ) * pep C i j s := by
          refine Finset.sum_le_sum fun j _ => ?_
          exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (hammingDist_le _ _))
            (pep_nonneg C i j s)
      _ = (B : ℝ) * ∑ j ∈ Finset.univ.erase i, pep C i j s := (Finset.mul_sum _ _ _).symm
      _ = (B : ℝ) * serOf C i s := by rw [← serOf_eq_sum_pep C i hs]
      _ ≤ (B : ℝ) * ε := mul_le_mul_of_nonneg_left (hmax i) hBpos.le
  have htot : ∑ i : Fin M, ∑ j : Fin M, (hammingDist (label i) (label j) : ℝ) * pep C i j s ≤
      (M : ℝ) * ((B : ℝ) * ε) := by
    calc ∑ i : Fin M, ∑ j : Fin M, (hammingDist (label i) (label j) : ℝ) * pep C i j s
        ≤ ∑ _i : Fin M, ((B : ℝ) * ε) := Finset.sum_le_sum fun i _ => hrow i
      _ = (M : ℝ) * ((B : ℝ) * ε) := by simp
  have hmul := mul_le_mul_of_nonneg_left htot (by positivity : (0 : ℝ) ≤ 1 / ((M : ℝ) * (B : ℝ)))
  have hrhs : 1 / ((M : ℝ) * (B : ℝ)) * ((M : ℝ) * ((B : ℝ) * ε)) = ε := by
    field_simp [hMpos.ne', hBpos.ne']
  linarith

lemma avgBER_nonneg {N M B : ℕ} (C : EqualEnergyCode N M)
    (label : Fin M ≃ (Fin B → Bool)) (s : ℝ) :
    0 ≤ avgBER C label s := by
  unfold avgBER
  refine mul_nonneg (by positivity) ?_
  exact Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ =>
    mul_nonneg (Nat.cast_nonneg _) (pep_nonneg C i j s)

end ErrorProbConvexity
