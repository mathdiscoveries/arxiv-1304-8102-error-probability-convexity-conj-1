/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import ErrorProbConvexity.Defs

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.Lebesgue.Markov
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.Probability.Distributions.Gaussian.Multivariate
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.SplitIfs

/-!
# Gaussian Tail, Projection, Chi-Squared, Spherical-Cap, and Convexity Tools

Self-contained analytical and probabilistic foundations for the AWGN error-rate
convexity refutation:
- Euclidean distance identities, positive SNR rescaling (`convexOn_snr_rescaling_iff`),
  radial nesting of ML Voronoi cells (`serOf_antitoneOn_Ioi`), and monotonicity of
  bounded-above convex functions on `[a, ∞)` (`antitoneOn_of_convexOn_bddAbove`).
- Standard Gaussian tail `gaussTail t = Q(t)` with Chernoff upper bound, Mills-ratio
  upper bound (`exp(-t²/2) / (t √(2π))`), and interval lower bound.
- Exact 1D Gaussian projection law for `dot v Z` via `stdGaussian`, zero-measure tie
  hyperplanes, and the universal pairwise ML union bound `serOf_le_sum_gaussTail`.
- Chi-squared MGF and upper tail bound, Householder orthogonal invariance on
  `EuclideanSpace ℝ (Fin L)`, spherical-cap tail bound `2 √L (1 - τ²)^((L-1)/2)`,
  and i.i.d. Gaussian maximum bounds.
-/

@[expose] public section

namespace ErrorProbConvexity

open scoped BigOperators ENNReal NNReal RealInnerProductSpace
open MeasureTheory ProbabilityTheory Filter Topology

/-! ## Basic Euclidean Algebra & Measure Properties -/

instance instIsProbabilityMeasureStdGauss (N : ℕ) : IsProbabilityMeasure (stdGauss N) := by
  unfold stdGauss
  infer_instance

lemma normSq_nonneg {N : ℕ} (x : Fin N → ℝ) : 0 ≤ normSq x :=
  Finset.sum_nonneg fun _ _ => sq_nonneg _

lemma normSq_eq_zero_iff {N : ℕ} (x : Fin N → ℝ) : normSq x = 0 ↔ x = 0 := by
  unfold normSq
  rw [Finset.sum_eq_zero_iff_of_nonneg (fun _ _ => sq_nonneg _)]
  constructor
  · intro h
    funext i
    exact sq_eq_zero_iff.mp (h i (Finset.mem_univ i))
  · intro h i _
    simp [h]

lemma distSq_nonneg {N : ℕ} (x y : Fin N → ℝ) : 0 ≤ distSq x y :=
  Finset.sum_nonneg fun _ _ => sq_nonneg _

lemma distSq_symm {N : ℕ} (x y : Fin N → ℝ) : distSq x y = distSq y x := by
  unfold distSq
  refine Finset.sum_congr rfl fun i _ => ?_
  ring

lemma distSq_eq_zero_iff {N : ℕ} (x y : Fin N → ℝ) : distSq x y = 0 ↔ x = y := by
  unfold distSq
  rw [Finset.sum_eq_zero_iff_of_nonneg (fun _ _ => sq_nonneg _)]
  constructor
  · intro h
    funext i
    have hi : x i - y i = 0 := sq_eq_zero_iff.mp (h i (Finset.mem_univ i))
    linarith
  · intro h i _
    simp [h]

lemma distSq_pos_of_ne {N : ℕ} {x y : Fin N → ℝ} (h : x ≠ y) : 0 < distSq x y :=
  lt_of_le_of_ne (distSq_nonneg x y) (fun h0 => h ((distSq_eq_zero_iff x y).mp h0.symm))

lemma distSq_expand {N : ℕ} (x y : Fin N → ℝ) :
    distSq x y = normSq x - 2 * dot x y + normSq y := by
  unfold distSq normSq dot
  rw [Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  ring

lemma dot_comm {N : ℕ} (x y : Fin N → ℝ) : dot x y = dot y x := by
  unfold dot
  refine Finset.sum_congr rfl fun i _ => mul_comm _ _

lemma dot_add_left {N : ℕ} (x y z : Fin N → ℝ) : dot (x + y) z = dot x z + dot y z := by
  unfold dot
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [Pi.add_apply]
  ring

lemma dot_sub_left {N : ℕ} (x y z : Fin N → ℝ) : dot (x - y) z = dot x z - dot y z := by
  unfold dot
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [Pi.sub_apply]
  ring

lemma dot_smul_left {N : ℕ} (c : ℝ) (x y : Fin N → ℝ) :
    dot (fun i => c * x i) y = c * dot x y := by
  unfold dot
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  ring

lemma normSq_add {N : ℕ} (x y : Fin N → ℝ) :
    normSq (x + y) = normSq x + 2 * dot x y + normSq y := by
  unfold normSq dot
  rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [Pi.add_apply]
  ring

lemma normSq_sub {N : ℕ} (x y : Fin N → ℝ) : normSq (x - y) = distSq x y := rfl

lemma distSq_scaleAdd_sub_self {N : ℕ} (x k z : Fin N → ℝ) {s : ℝ} (hs : 0 < s) :
    distSq (scaleAdd x z s) k - distSq (scaleAdd x z s) x =
      distSq x k - 2 * dot (k - x) z / Real.sqrt s := by
  unfold distSq scaleAdd dot
  rw [Finset.mul_sum, Finset.sum_div, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [Pi.sub_apply]
  have hsq : Real.sqrt s ≠ 0 := (Real.sqrt_pos.mpr hs).ne'
  field_simp [hsq]
  ring

lemma distSq_scaleAdd_lt_iff {N : ℕ} (x k z : Fin N → ℝ) {s : ℝ} (hs : 0 < s) :
    distSq (scaleAdd x z s) x < distSq (scaleAdd x z s) k ↔
      2 * dot (k - x) z < Real.sqrt s * distSq x k := by
  have hsqrt : 0 < Real.sqrt s := Real.sqrt_pos.mpr hs
  have hdiff := distSq_scaleAdd_sub_self x k z hs
  constructor
  · intro h
    have h1 : 0 < distSq x k - 2 * dot (k - x) z / Real.sqrt s := by linarith
    have h2 : 2 * dot (k - x) z / Real.sqrt s < distSq x k := by linarith
    have h3 := (div_lt_iff₀ hsqrt).mp h2
    linarith
  · intro h
    have h1 : 2 * dot (k - x) z / Real.sqrt s < distSq x k := (div_lt_iff₀ hsqrt).mpr (by linarith)
    linarith

lemma distSq_scaleAdd_le_iff {N : ℕ} (x k z : Fin N → ℝ) {s : ℝ} (hs : 0 < s) :
    distSq (scaleAdd x z s) k ≤ distSq (scaleAdd x z s) x ↔
      Real.sqrt s * distSq x k ≤ 2 * dot (k - x) z := by
  constructor
  · intro h
    by_contra hlt
    have hlt' : 2 * dot (k - x) z < Real.sqrt s * distSq x k := lt_of_not_ge hlt
    have := (distSq_scaleAdd_lt_iff x k z hs).mpr hlt'
    linarith
  · intro h
    by_contra hlt
    have hlt' : distSq (scaleAdd x z s) x < distSq (scaleAdd x z s) k := lt_of_not_ge hlt
    have := (distSq_scaleAdd_lt_iff x k z hs).mp hlt'
    linarith

lemma distSq_scaleAdd_pair_diff {N : ℕ} (x a b z : Fin N → ℝ) {s : ℝ} (hs : 0 < s) :
    distSq (scaleAdd x z s) b - distSq (scaleAdd x z s) a =
      distSq x b - distSq x a - 2 * dot (b - a) z / Real.sqrt s := by
  have h1 := distSq_scaleAdd_sub_self x b z hs
  have h2 := distSq_scaleAdd_sub_self x a z hs
  have hsub : b - a = (b - x) - (a - x) := by ext i; simp
  rw [hsub, dot_sub_left]
  have hdiv : 2 * (dot (b - x) z - dot (a - x) z) / Real.sqrt s =
      2 * dot (b - x) z / Real.sqrt s - 2 * dot (a - x) z / Real.sqrt s := by ring
  linarith

/-! ## Compared Theorems 1–3: SNR Rescaling, Voronoi Radial Nesting, Bounded Convexity -/

/-- Positive linear rescaling `γ = N s` between unit-average-energy SNR and per-use SNR
preserves convexity at and above the design value `s = 1` (`γ = N`). -/
theorem convexOn_snr_rescaling_iff (N : ℕ) (hN : 0 < N) (f : ℝ → ℝ) :
    ConvexOn ℝ (Set.Ici (N : ℝ)) (energyOneError N f) ↔ ConvexOn ℝ (Set.Ici (1 : ℝ)) f := by
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  have hNne : (N : ℝ) ≠ 0 := hNpos.ne'
  constructor
  · intro h
    refine ⟨convex_Ici (1 : ℝ), ?_⟩
    intro x hx y hy a b ha hb hab
    have hNx : (N : ℝ) ≤ (N : ℝ) * x := by nlinarith [Set.mem_Ici.mp hx]
    have hNy : (N : ℝ) ≤ (N : ℝ) * y := by nlinarith [Set.mem_Ici.mp hy]
    have hstep := h.2 hNx hNy ha hb hab
    simp only [energyOneError, smul_eq_mul] at hstep ⊢
    have harg : (a * ((N : ℝ) * x) + b * ((N : ℝ) * y)) / (N : ℝ) = a * x + b * y := by
      field_simp [hNne]
    have hx' : (N : ℝ) * x / (N : ℝ) = x := by field_simp [hNne]
    have hy' : (N : ℝ) * y / (N : ℝ) = y := by field_simp [hNne]
    rwa [harg, hx', hy'] at hstep
  · intro h
    refine ⟨convex_Ici (N : ℝ), ?_⟩
    intro x hx y hy a b ha hb hab
    have hx1 : (1 : ℝ) ≤ x / (N : ℝ) := (one_le_div hNpos).mpr (Set.mem_Ici.mp hx)
    have hy1 : (1 : ℝ) ≤ y / (N : ℝ) := (one_le_div hNpos).mpr (Set.mem_Ici.mp hy)
    have hstep := h.2 hx1 hy1 ha hb hab
    simp only [energyOneError, smul_eq_mul] at hstep ⊢
    have harg : (a * x + b * y) / (N : ℝ) = a * (x / (N : ℝ)) + b * (y / (N : ℝ)) := by
      field_simp [hNne]
    rwa [harg]

/-- Radial nesting of ML Voronoi cells around each codeword: every individual conditional
symbol error probability `SER_i(s)` is non-increasing in `s > 0`. -/
theorem serOf_antitoneOn_Ioi {N M : ℕ} (C : EqualEnergyCode N M) (i : Fin M) :
    AntitoneOn (serOf C i) (Set.Ioi (0 : ℝ)) := by
  intro s₁ hs₁ s₂ hs₂ hle
  have hs₁pos : 0 < s₁ := Set.mem_Ioi.mp hs₁
  have hs₂pos : 0 < s₂ := Set.mem_Ioi.mp hs₂
  have hsub : {z | scaleAdd (C.codeword i) z s₂ ∉ mlVoronoi C i} ⊆
      {z | scaleAdd (C.codeword i) z s₁ ∉ mlVoronoi C i} := by
    intro z hz hmem₁
    apply hz
    intro k hk
    have hlt₁ := (distSq_scaleAdd_lt_iff (C.codeword i) (C.codeword k) z hs₁pos).mp (hmem₁ k hk)
    have hsqrt_le : Real.sqrt s₁ ≤ Real.sqrt s₂ := Real.sqrt_le_sqrt hle
    have hdist_nn : 0 ≤ distSq (C.codeword i) (C.codeword k) := distSq_nonneg _ _
    have hlt₂ : 2 * dot (C.codeword k - C.codeword i) z <
        Real.sqrt s₂ * distSq (C.codeword i) (C.codeword k) :=
      lt_of_lt_of_le hlt₁ (mul_le_mul_of_nonneg_right hsqrt_le hdist_nn)
    exact (distSq_scaleAdd_lt_iff (C.codeword i) (C.codeword k) z hs₂pos).mpr hlt₂
  unfold serOf
  exact ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono hsub)

/-- Every convex function on `[a, ∞)` that is bounded above is non-increasing on `[a, ∞)`. -/
theorem antitoneOn_of_convexOn_bddAbove {f : ℝ → ℝ} {a B : ℝ}
    (hconv : ConvexOn ℝ (Set.Ici a) f) (hbdd : ∀ x ∈ Set.Ici a, f x ≤ B) :
    AntitoneOn f (Set.Ici a) := by
  intro x hx y hy hxy
  by_contra hlt
  have hf : f x < f y := lt_of_not_ge hlt
  have hxy_lt : x < y := lt_of_le_of_ne hxy (fun heq => by subst heq; linarith)
  have hd : 0 < f y - f x := sub_pos.mpr hf
  let K : ℝ := max 2 ((B - f x) / (f y - f x) + 1)
  have hK2 : 2 ≤ K := le_max_left _ _
  have hKpos : 0 < K := by linarith
  have hKgt : (B - f x) / (f y - f x) < K := by
    have h1 : (B - f x) / (f y - f x) + 1 ≤ K := le_max_right _ _
    linarith
  let t : ℝ := x + K * (y - x)
  have ht_mem : t ∈ Set.Ici a := by
    have hxa : a ≤ x := Set.mem_Ici.mp hx
    have hge : x ≤ t := by
      dsimp only [t]
      nlinarith
    exact le_trans hxa hge
  have hw1_nn : 0 ≤ 1 - 1 / K := by
    have : 1 / K ≤ 1 := (div_le_one hKpos).mpr (by linarith)
    linarith
  have hw2_nn : 0 ≤ 1 / K := by positivity
  have hw_sum : (1 - 1 / K) + 1 / K = 1 := by ring
  have hcomb : (1 - 1 / K) • x + (1 / K) • t = y := by
    simp only [smul_eq_mul, t]
    field_simp [hKpos.ne']
    ring
  have hineq := hconv.2 hx ht_mem hw1_nn hw2_nn hw_sum
  rw [hcomb] at hineq
  simp only [smul_eq_mul] at hineq
  have hft : f t ≤ B := hbdd t ht_mem
  have hstep : f y ≤ (1 - 1 / K) * f x + (1 / K) * B := by
    nlinarith
  have hmul : K * (f y - f x) ≤ B - f x := by
    have h1 : (1 / K) * (K * (f y - f x)) ≤ (1 / K) * (B - f x) := by
      have : (1 / K) * (K * (f y - f x)) = f y - f x := by
        field_simp [hKpos.ne']
      linarith
    have h2 := mul_le_mul_of_nonneg_left h1 hKpos.le
    have hl : K * ((1 / K) * (K * (f y - f x))) = K * (f y - f x) := by
      field_simp [hKpos.ne']
    have hr : K * ((1 / K) * (B - f x)) = B - f x := by
      field_simp [hKpos.ne']
    linarith
  have hcontra : B - f x < K * (f y - f x) := by
    have := (div_lt_iff₀ hd).mp hKgt
    linarith
  linarith

/-! ## 1D Standard Gaussian Tail `gaussTail` and Mills-Ratio Bounds -/

/-- Upper tail `Q(t) = P(Z ≥ t)` of a standard real Gaussian `Z ~ N(0, 1)`. -/
noncomputable def gaussTail (t : ℝ) : ℝ :=
  ((gaussianReal 0 1) (Set.Ici t)).toReal

lemma gaussTail_nonneg (t : ℝ) : 0 ≤ gaussTail t := ENNReal.toReal_nonneg

lemma gaussTail_le_one (t : ℝ) : gaussTail t ≤ 1 := by
  unfold gaussTail
  exact ENNReal.toReal_le_of_le_ofReal zero_le_one (by simpa using prob_le_one)

lemma gaussTail_antitone : Antitone gaussTail := by
  intro a b hab
  unfold gaussTail
  exact ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono (Set.Ici_subset_Ici.mpr hab))

lemma gaussianReal_Ioi_eq_Ici (t : ℝ) :
    (gaussianReal 0 1) (Set.Ioi t) = (gaussianReal 0 1) (Set.Ici t) := by
  haveI : NullSingletonClass (gaussianReal 0 1) := nullSingletonClass_gaussianReal one_ne_zero
  exact measure_congr Ioi_ae_eq_Ici

lemma gaussianReal_Iio_eq_Iic (t : ℝ) :
    (gaussianReal 0 1) (Set.Iio t) = (gaussianReal 0 1) (Set.Iic t) := by
  haveI : NullSingletonClass (gaussianReal 0 1) := nullSingletonClass_gaussianReal one_ne_zero
  exact measure_congr Iio_ae_eq_Iic

lemma gaussTail_eq_Ioi (t : ℝ) : gaussTail t = ((gaussianReal 0 1) (Set.Ioi t)).toReal := by
  rw [gaussTail, gaussianReal_Ioi_eq_Ici]

lemma gaussianReal_Iic_neg_eq_Ici (t : ℝ) :
    (gaussianReal 0 1) (Set.Iic (-t)) = (gaussianReal 0 1) (Set.Ici t) := by
  have hneg : (gaussianReal 0 1).map (fun x : ℝ => -x) = gaussianReal 0 1 := by
    simpa using gaussianReal_map_neg (μ := (0 : ℝ)) (v := (1 : ℝ≥0))
  have hpre : (fun x : ℝ => -x) ⁻¹' Set.Ici t = Set.Iic (-t) := by
    ext x
    simp only [Set.mem_preimage, Set.mem_Ici, Set.mem_Iic]
    constructor <;> intro h <;> linarith
  have hmeas_neg : Measurable (fun x : ℝ => -x) := measurable_neg
  rw [← hpre, ← Measure.map_apply hmeas_neg measurableSet_Ici, hneg]

lemma gaussianReal_Iic_eq_one_sub_Ici (t : ℝ) :
    ((gaussianReal 0 1) (Set.Iic t)).toReal = 1 - gaussTail t := by
  have hcompl : (Set.Ioi t)ᶜ = Set.Iic t := by
    ext x
    simp
  rw [← hcompl, prob_compl_eq_one_sub measurableSet_Ioi]
  have hle : (gaussianReal 0 1) (Set.Ioi t) ≤ 1 := prob_le_one
  rw [ENNReal.toReal_sub_of_le hle ENNReal.one_ne_top, ENNReal.toReal_one, gaussTail_eq_Ioi]

lemma gaussTail_eq_integral (t : ℝ) :
    gaussTail t = ∫ x in Set.Ici t, gaussianPDFReal 0 1 x := by
  unfold gaussTail
  rw [gaussianReal_apply_eq_integral 0 one_ne_zero (Set.Ici t)]
  exact ENNReal.toReal_ofReal (setIntegral_nonneg measurableSet_Ici fun x _ =>
    gaussianPDFReal_nonneg 0 1 x)

/-- Chernoff upper bound `Q(t) ≤ exp(-t² / 2)` for all `t ≥ 0`. -/
lemma gaussTail_le_exp {t : ℝ} (ht : 0 ≤ t) :
    gaussTail t ≤ Real.exp (-t ^ 2 / 2) := by
  have hmgf : ∫ x : ℝ, Real.exp (t * x) ∂(gaussianReal 0 1) = Real.exp (t ^ 2 / 2) := by
    have h := congrFun (mgf_fun_id_gaussianReal (μ := (0 : ℝ)) (v := (1 : ℝ≥0))) t
    simpa [mgf] using h
  have hint : Integrable (fun x : ℝ => Real.exp (t * x)) (gaussianReal 0 1) :=
    integrable_exp_mul_gaussianReal t
  have hle_int : Real.exp (t ^ 2) * gaussTail t ≤
      ∫ x : ℝ, Real.exp (t * x) ∂(gaussianReal 0 1) := by
    calc Real.exp (t ^ 2) * gaussTail t
        = ∫ _ in Set.Ici t, Real.exp (t ^ 2) ∂(gaussianReal 0 1) := by
          rw [setIntegral_const, smul_eq_mul, mul_comm, measureReal_def, gaussTail]
      _ ≤ ∫ x in Set.Ici t, Real.exp (t * x) ∂(gaussianReal 0 1) := by
          refine setIntegral_mono_on (integrableOn_const (measure_ne_top _ _))
            hint.integrableOn measurableSet_Ici fun x hx => ?_
          exact Real.exp_le_exp.mpr (by nlinarith [Set.mem_Ici.mp hx])
      _ ≤ ∫ x : ℝ, Real.exp (t * x) ∂(gaussianReal 0 1) :=
          setIntegral_le_integral hint (ae_of_all _ fun x => (Real.exp_pos _).le)
  rw [hmgf] at hle_int
  have hexp_pos : 0 < Real.exp (t ^ 2) := Real.exp_pos _
  have hdiv : gaussTail t ≤ Real.exp (t ^ 2 / 2) / Real.exp (t ^ 2) :=
    (le_div_iff₀' hexp_pos).mpr hle_int
  rw [← Real.exp_sub] at hdiv
  have harg : t ^ 2 / 2 - t ^ 2 = -t ^ 2 / 2 := by ring
  rwa [harg] at hdiv

/-- Mills-ratio upper bound `Q(t) ≤ exp(-t² / 2) / (t √(2π))` for all `t > 0`. -/
lemma gaussTail_le_mills {t : ℝ} (ht : 0 < t) :
    gaussTail t ≤ Real.exp (-t ^ 2 / 2) / (t * Real.sqrt (2 * Real.pi)) := by
  have hsqrt_pos : 0 < Real.sqrt (2 * Real.pi) := Real.sqrt_pos.mpr (by positivity)
  have hg_deriv : ∀ x : ℝ, HasDerivAt (fun y : ℝ => -Real.exp (-y ^ 2 / 2))
      (x * Real.exp (-x ^ 2 / 2)) x := by
    intro x
    have h1 : HasDerivAt (fun y : ℝ => -y ^ 2 / 2) (-x) x := by
      have hsq : HasDerivAt (fun y : ℝ => y ^ 2) (2 * x) x := by
        simpa using (hasDerivAt_pow 2 x)
      convert (hsq.neg.div_const 2) using 1
      ring
    have h2 := h1.exp.neg
    convert h2 using 1
    ring
  have hg_tendsto : Tendsto (fun y : ℝ => -Real.exp (-y ^ 2 / 2)) atTop (𝓝 0) := by
    have hquad : Tendsto (fun y : ℝ => -y ^ 2 / 2) atTop atBot := by
      rw [Filter.tendsto_atBot]
      intro b
      refine Filter.eventually_atTop.mpr ⟨max 1 (-2 * b), fun y hy => ?_⟩
      have hy1 : 1 ≤ y := le_trans (le_max_left _ _) hy
      have hy2 : -2 * b ≤ y := le_trans (le_max_right _ _) hy
      nlinarith
    have hexp : Tendsto (fun y : ℝ => Real.exp (-y ^ 2 / 2)) atTop (𝓝 0) :=
      Real.tendsto_exp_atBot.comp hquad
    simpa using hexp.neg
  have hint_g' : IntegrableOn (fun x : ℝ => x * Real.exp (-x ^ 2 / 2)) (Set.Ioi t) :=
    integrableOn_Ioi_deriv_of_nonneg
      (hg_deriv t).continuousAt.continuousWithinAt
      (fun x _ => hg_deriv x)
      (fun x hx => mul_nonneg (le_trans ht.le (le_of_lt (Set.mem_Ioi.mp hx))) (Real.exp_pos _).le)
      hg_tendsto
  have hint_val : ∫ x in Set.Ioi t, x * Real.exp (-x ^ 2 / 2) = Real.exp (-t ^ 2 / 2) := by
    rw [integral_Ioi_of_hasDerivAt_of_tendsto' (fun x _ => hg_deriv x) hint_g' hg_tendsto]
    ring
  rw [gaussTail_eq_integral, integral_Ici_eq_integral_Ioi]
  have hbound : ∫ x in Set.Ioi t, gaussianPDFReal 0 1 x ≤
      ∫ x in Set.Ioi t, (t * Real.sqrt (2 * Real.pi))⁻¹ * (x * Real.exp (-x ^ 2 / 2)) := by
    refine setIntegral_mono_on (integrable_gaussianPDFReal 0 1).integrableOn
      (hint_g'.const_mul _) measurableSet_Ioi fun x hx => ?_
    have hxt : t < x := Set.mem_Ioi.mp hx
    simp only [gaussianPDFReal, NNReal.coe_one, mul_one, sub_zero]
    have h1 : 1 ≤ x / t := (one_le_div ht).mpr hxt.le
    have h2 : Real.exp (-x ^ 2 / 2) ≤ (x / t) * Real.exp (-x ^ 2 / 2) :=
      le_mul_of_one_le_left (Real.exp_pos _).le h1
    have h3 := mul_le_mul_of_nonneg_left h2 (inv_nonneg.mpr hsqrt_pos.le)
    calc (Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-x ^ 2 / 2)
        ≤ (Real.sqrt (2 * Real.pi))⁻¹ * ((x / t) * Real.exp (-x ^ 2 / 2)) := h3
      _ = (t * Real.sqrt (2 * Real.pi))⁻¹ * (x * Real.exp (-x ^ 2 / 2)) := by
          field_simp [ht.ne', hsqrt_pos.ne']
  rw [integral_const_mul, hint_val] at hbound
  simpa [div_eq_inv_mul] using hbound

/-- Elementary lower bound `Q(t) ≥ (h / √(2π)) exp(-(t + h)² / 2)` for `t ≥ 0`, `h > 0`. -/
lemma gaussTail_ge_interval {t h : ℝ} (ht : 0 ≤ t) (hh : 0 < h) :
    (h / Real.sqrt (2 * Real.pi)) * Real.exp (-(t + h) ^ 2 / 2) ≤ gaussTail t := by
  have hsqrt_pos : 0 < Real.sqrt (2 * Real.pi) := Real.sqrt_pos.mpr (by positivity)
  rw [gaussTail_eq_integral]
  have hsub : Set.Icc t (t + h) ⊆ Set.Ici t := fun x hx => hx.1
  have h1 : ∫ x in Set.Icc t (t + h), gaussianPDFReal 0 1 x ≤
      ∫ x in Set.Ici t, gaussianPDFReal 0 1 x :=
    setIntegral_mono_set (integrable_gaussianPDFReal 0 1).integrableOn
      (ae_of_all _ (gaussianPDFReal_nonneg 0 1)) (Filter.Eventually.of_forall hsub)
  have hconst : (h / Real.sqrt (2 * Real.pi)) * Real.exp (-(t + h) ^ 2 / 2) =
      ∫ _ in Set.Icc t (t + h), ((Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-(t + h) ^ 2 / 2)) := by
    rw [setIntegral_const, smul_eq_mul, measureReal_def, Real.volume_Icc,
      ENNReal.toReal_ofReal (by linarith)]
    field_simp [hsqrt_pos.ne']
    ring
  rw [hconst]
  refine le_trans ?_ h1
  refine setIntegral_mono_on (integrableOn_const (by rw [Real.volume_Icc]; exact ENNReal.ofReal_ne_top))
    (integrable_gaussianPDFReal 0 1).integrableOn measurableSet_Icc fun x hx => ?_
  simp only [gaussianPDFReal, NNReal.coe_one, mul_one, sub_zero]
  refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (inv_nonneg.mpr hsqrt_pos.le)
  have hx1 : 0 ≤ x := le_trans ht hx.1
  have hx2 : x ≤ t + h := hx.2
  nlinarith

/-- Mills-ratio lower bound `Q(t) ≥ exp(-(t + 1/t)² / 2) / (t √(2π))` for `t > 0`. -/
lemma gaussTail_ge_mills {t : ℝ} (ht : 0 < t) :
    Real.exp (-(t + 1 / t) ^ 2 / 2) / (t * Real.sqrt (2 * Real.pi)) ≤ gaussTail t := by
  have h := gaussTail_ge_interval ht.le (one_div_pos.mpr ht)
  have hsqrt_ne : Real.sqrt (2 * Real.pi) ≠ 0 := (Real.sqrt_pos.mpr (by positivity)).ne'
  calc Real.exp (-(t + 1 / t) ^ 2 / 2) / (t * Real.sqrt (2 * Real.pi))
      = ((1 / t) / Real.sqrt (2 * Real.pi)) * Real.exp (-(t + 1 / t) ^ 2 / 2) := by
        field_simp [ht.ne', hsqrt_ne]
    _ ≤ gaussTail t := h

/-! ## 1D Linear Projection Law, Tie-Hyperplane Nullity, and Universal ML Bounds -/

lemma measurable_dot {N : ℕ} (v : Fin N → ℝ) : Measurable (fun z : Fin N → ℝ => dot v z) := by
  unfold dot
  exact Finset.measurable_sum Finset.univ fun i _ =>
    measurable_const.mul (measurable_pi_apply i)

lemma measurable_normSq (N : ℕ) : Measurable (fun z : Fin N → ℝ => normSq z) := by
  unfold normSq
  exact Finset.measurable_sum Finset.univ fun i _ => (measurable_pi_apply i).pow_const 2

lemma measurable_distSq_right {N : ℕ} (x : Fin N → ℝ) :
    Measurable (fun y : Fin N → ℝ => distSq y x) := by
  unfold distSq
  exact Finset.measurable_sum Finset.univ fun i _ =>
    ((measurable_pi_apply i).sub measurable_const).pow_const 2

lemma measurable_scaleAdd {N : ℕ} (x : Fin N → ℝ) (s : ℝ) :
    Measurable (fun z : Fin N → ℝ => scaleAdd x z s) := by
  unfold scaleAdd
  exact measurable_pi_iff.mpr fun i => by fun_prop

/-- The linear functional `z ↦ dot v z` under `stdGauss N` has law `N(0, normSq v)`. -/
lemma stdGauss_map_dot (N : ℕ) (v : Fin N → ℝ) :
    (stdGauss N).map (fun z => dot v z) = gaussianReal 0 ⟨normSq v, normSq_nonneg v⟩ := by
  have hcomp : (fun z : Fin N → ℝ => dot v z) =
      (innerSL ℝ (WithLp.toLp 2 v)) ∘ (WithLp.toLp 2) := by
    funext z
    simp only [Function.comp_apply, innerSL_apply_apply, PiLp.inner_apply, RCLike.inner_apply,
      conj_trivial, dot]
    refine Finset.sum_congr rfl fun i _ => mul_comm _ _
  have htoLp : Measurable (WithLp.toLp 2 : (Fin N → ℝ) → EuclideanSpace ℝ (Fin N)) := by
    fun_prop
  have hinner : Measurable (innerSL ℝ (WithLp.toLp 2 v) : EuclideanSpace ℝ (Fin N) → ℝ) :=
    (innerSL ℝ (WithLp.toLp 2 v)).continuous.measurable
  rw [hcomp, ← Measure.map_map hinner htoLp, stdGauss, map_pi_eq_stdGaussian,
    IsGaussian.map_eq_gaussianReal, integral_strongDual_stdGaussian, variance_dual_stdGaussian]
  congr 1
  ext
  rw [Real.coe_toNNReal _ (sq_nonneg _), innerSL_apply_norm, EuclideanSpace.real_norm_sq_eq]
  rfl

/-- Probability that `dot v z ≥ a` for `v ≠ 0` under `stdGauss N` equals `gaussTail (a / ‖v‖)`. -/
lemma stdGauss_dot_ge {N : ℕ} {v : Fin N → ℝ} (hv : v ≠ 0) (a : ℝ) :
    ((stdGauss N) {z | a ≤ dot v z}).toReal = gaussTail (a / Real.sqrt (normSq v)) := by
  have hnv : 0 < normSq v := lt_of_le_of_ne (normSq_nonneg v)
    (fun h0 => hv ((normSq_eq_zero_iff v).mp h0.symm))
  have hsqrt : 0 < Real.sqrt (normSq v) := Real.sqrt_pos.mpr hnv
  let vnn : ℝ≥0 := ⟨normSq v, normSq_nonneg v⟩
  have hset : {z : Fin N → ℝ | a ≤ dot v z} = (fun z => dot v z) ⁻¹' Set.Ici a := rfl
  rw [hset, ← Measure.map_apply (measurable_dot v) measurableSet_Ici, stdGauss_map_dot]
  change ((gaussianReal 0 vnn) (Set.Ici a)).toReal = gaussTail (a / Real.sqrt (normSq v))
  have hdiv : (gaussianReal 0 vnn).map
      (fun x : ℝ => x / Real.sqrt (normSq v)) = gaussianReal 0 1 := by
    rw [gaussianReal_map_div_const]
    congr 1
    · simp
    · apply NNReal.eq
      rw [NNReal.coe_div, NNReal.coe_one]
      change normSq v / (Real.sqrt (normSq v)) ^ 2 = 1
      rw [Real.sq_sqrt hnv.le, div_self hnv.ne']
  have hpre : (fun x : ℝ => x / Real.sqrt (normSq v)) ⁻¹'
      Set.Ici (a / Real.sqrt (normSq v)) = Set.Ici a := by
    ext x
    simp only [Set.mem_preimage, Set.mem_Ici, div_le_div_iff_of_pos_right hsqrt]
  have hmeas_div : Measurable (fun x : ℝ => x / Real.sqrt (normSq v)) :=
    measurable_id'.div_const _
  rw [← hpre, ← Measure.map_apply hmeas_div measurableSet_Ici, hdiv]
  rfl

lemma stdGauss_dot_gt {N : ℕ} {v : Fin N → ℝ} (hv : v ≠ 0) (a : ℝ) :
    ((stdGauss N) {z | a < dot v z}).toReal = gaussTail (a / Real.sqrt (normSq v)) := by
  have hnv : 0 < normSq v := lt_of_le_of_ne (normSq_nonneg v)
    (fun h0 => hv ((normSq_eq_zero_iff v).mp h0.symm))
  have hne : (⟨normSq v, normSq_nonneg v⟩ : ℝ≥0) ≠ 0 := by
    intro h0
    have : normSq v = 0 := congrArg NNReal.toReal h0
    linarith
  haveI : NullSingletonClass (gaussianReal 0 ⟨normSq v, normSq_nonneg v⟩) :=
    nullSingletonClass_gaussianReal hne
  have hset1 : {z : Fin N → ℝ | a < dot v z} = (fun z => dot v z) ⁻¹' Set.Ioi a := rfl
  have hset2 : {z : Fin N → ℝ | a ≤ dot v z} = (fun z => dot v z) ⁻¹' Set.Ici a := rfl
  rw [← stdGauss_dot_ge hv a, hset1, hset2,
    ← Measure.map_apply (measurable_dot v) measurableSet_Ioi,
    ← Measure.map_apply (measurable_dot v) measurableSet_Ici, stdGauss_map_dot,
    measure_congr Ioi_ae_eq_Ici]

lemma stdGauss_dot_le {N : ℕ} {v : Fin N → ℝ} (hv : v ≠ 0) (a : ℝ) :
    ((stdGauss N) {z | dot v z ≤ a}).toReal = gaussTail (-a / Real.sqrt (normSq v)) := by
  have hneg : {z : Fin N → ℝ | dot v z ≤ a} = {z : Fin N → ℝ | -a ≤ dot (-v) z} := by
    ext z
    simp only [Set.mem_ofPred_eq, dot, Pi.neg_apply, neg_mul, Finset.sum_neg_distrib]
    constructor <;> intro h <;> linarith
  have hnv : normSq (-v) = normSq v := by
    unfold normSq
    refine Finset.sum_congr rfl fun i _ => ?_
    simp
  rw [hneg, stdGauss_dot_ge (neg_ne_zero.mpr hv), hnv]

lemma stdGauss_abs_dot_gt {N : ℕ} {v : Fin N → ℝ} (hv : v ≠ 0) {a : ℝ} (ha : 0 ≤ a) :
    ((stdGauss N) {z | a < |dot v z|}).toReal ≤ 2 * gaussTail (a / Real.sqrt (normSq v)) := by
  have hsub : {z : Fin N → ℝ | a < |dot v z|} ⊆
      {z : Fin N → ℝ | a < dot v z} ∪ {z : Fin N → ℝ | dot v z ≤ -a} := by
    intro z hz
    change a < |dot v z| at hz
    rcases lt_or_ge (dot v z) 0 with hlt | hge
    · right
      change dot v z ≤ -a
      rw [abs_of_neg hlt] at hz
      linarith
    · left
      change a < dot v z
      rw [abs_of_nonneg hge] at hz
      exact hz
  have hmu := le_trans (measure_mono (μ := stdGauss N) hsub) (measure_union_le (μ := stdGauss N) _ _)
  have hto := ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨measure_ne_top _ _, measure_ne_top _ _⟩) hmu
  rw [ENNReal.toReal_add (measure_ne_top _ _) (measure_ne_top _ _),
    stdGauss_dot_gt hv a, stdGauss_dot_le hv (-a), neg_neg] at hto
  linarith

/-- Any affine hyperplane `{z | dot v z = a}` with `v ≠ 0` has `stdGauss N`-measure zero. -/
lemma stdGauss_hyperplane_null {N : ℕ} {v : Fin N → ℝ} (hv : v ≠ 0) (a : ℝ) :
    (stdGauss N) {z | dot v z = a} = 0 := by
  have hnv : normSq v ≠ 0 := fun h0 => hv ((normSq_eq_zero_iff v).mp h0)
  have hne : (⟨normSq v, normSq_nonneg v⟩ : ℝ≥0) ≠ 0 := fun h0 =>
    hnv (congrArg NNReal.toReal h0)
  haveI : NullSingletonClass (gaussianReal 0 ⟨normSq v, normSq_nonneg v⟩) :=
    nullSingletonClass_gaussianReal hne
  have hset : {z : Fin N → ℝ | dot v z = a} = (fun z => dot v z) ⁻¹' {a} := rfl
  rw [hset, ← Measure.map_apply (measurable_dot v) (measurableSet_singleton a),
    stdGauss_map_dot, measure_singleton]

lemma mlVoronoi_measurableSet {N M : ℕ} (C : EqualEnergyCode N M) (j : Fin M) :
    MeasurableSet (mlVoronoi C j) := by
  have hEq : mlVoronoi C j = ⋂ k ∈ (Finset.univ.erase j : Finset (Fin M)),
      {y | distSq y (C.codeword j) < distSq y (C.codeword k)} := by
    ext y
    simp [mlVoronoi, Finset.mem_erase]
  rw [hEq]
  exact Finset.measurableSet_biInter _ fun k _ =>
    measurableSet_lt (measurable_distSq_right _) (measurable_distSq_right _)

lemma mlVoronoi_disjoint {N M : ℕ} (C : EqualEnergyCode N M) {j₁ j₂ : Fin M} (hne : j₁ ≠ j₂) :
    Disjoint (mlVoronoi C j₁) (mlVoronoi C j₂) := by
  rw [Set.disjoint_left]
  intro y hy₁ hy₂
  have h1 := hy₁ j₂ hne.symm
  have h2 := hy₂ j₁ hne
  linarith

/-- For any `s > 0`, ML Voronoi ties have `stdGauss N`-measure zero. -/
lemma mlVoronoi_ties_null {N M : ℕ} (C : EqualEnergyCode N M) (i : Fin M) {s : ℝ} (hs : 0 < s) :
    (stdGauss N) ((⋃ j : Fin M, {z | scaleAdd (C.codeword i) z s ∈ mlVoronoi C j})ᶜ) = 0 := by
  let ties : Set (Fin N → ℝ) :=
    ⋃ (a : Fin M) (b : Fin M) (_ : a ≠ b),
      {z | distSq (scaleAdd (C.codeword i) z s) (C.codeword a) =
           distSq (scaleAdd (C.codeword i) z s) (C.codeword b)}
  have hsub : (⋃ j : Fin M, {z | scaleAdd (C.codeword i) z s ∈ mlVoronoi C j})ᶜ ⊆ ties := by
    intro z hz
    have hne : (Finset.univ : Finset (Fin M)).Nonempty := ⟨i, Finset.mem_univ i⟩
    obtain ⟨j, _, hj_min⟩ := Finset.exists_min_image Finset.univ
      (fun k => distSq (scaleAdd (C.codeword i) z s) (C.codeword k)) hne
    have hnotj : scaleAdd (C.codeword i) z s ∉ mlVoronoi C j := by
      intro hmem
      exact hz (Set.mem_iUnion.mpr ⟨j, hmem⟩)
    simp only [mlVoronoi, Set.mem_ofPred_eq, not_forall] at hnotj
    obtain ⟨k, hne_kj, hnotlt⟩ := hnotj
    have hle1 : distSq (scaleAdd (C.codeword i) z s) (C.codeword j) ≤
        distSq (scaleAdd (C.codeword i) z s) (C.codeword k) := hj_min k (Finset.mem_univ k)
    have heq : distSq (scaleAdd (C.codeword i) z s) (C.codeword j) =
        distSq (scaleAdd (C.codeword i) z s) (C.codeword k) :=
      le_antisymm hle1 (le_of_not_gt hnotlt)
    exact Set.mem_iUnion.mpr ⟨j, Set.mem_iUnion.mpr ⟨k, Set.mem_iUnion.mpr ⟨hne_kj.symm, heq⟩⟩⟩
  refine measure_mono_null hsub ?_
  refine measure_iUnion_null fun a => measure_iUnion_null fun b => measure_iUnion_null fun hab => ?_
  have hdiff_ne : C.codeword b - C.codeword a ≠ 0 := by
    intro h0
    apply hab
    apply C.injective
    funext t
    have ht := congrFun h0 t
    simp only [Pi.sub_apply, Pi.zero_apply] at ht
    linarith
  have heq_set :
      {z : Fin N → ℝ | distSq (scaleAdd (C.codeword i) z s) (C.codeword a) =
        distSq (scaleAdd (C.codeword i) z s) (C.codeword b)} =
      {z : Fin N → ℝ | dot (C.codeword b - C.codeword a) z =
        Real.sqrt s * (distSq (C.codeword i) (C.codeword b) -
          distSq (C.codeword i) (C.codeword a)) / 2} := by
    ext z
    simp only [Set.mem_ofPred_eq]
    have hpair := distSq_scaleAdd_pair_diff (C.codeword i) (C.codeword a) (C.codeword b) z hs
    have hsqrt_ne : Real.sqrt s ≠ 0 := (Real.sqrt_pos.mpr hs).ne'
    constructor
    · intro h
      have h0 : distSq (C.codeword i) (C.codeword b) - distSq (C.codeword i) (C.codeword a) -
          2 * dot (C.codeword b - C.codeword a) z / Real.sqrt s = 0 := by linarith
      field_simp [hsqrt_ne] at h0 ⊢
      linarith
    · intro h
      field_simp [hsqrt_ne] at h
      have h0 : 2 * dot (C.codeword b - C.codeword a) z / Real.sqrt s =
          distSq (C.codeword i) (C.codeword b) - distSq (C.codeword i) (C.codeword a) := by
        field_simp [hsqrt_ne]
        linarith
      linarith
  rw [heq_set]
  exact stdGauss_hyperplane_null hdiff_ne _

lemma pep_nonneg {N M : ℕ} (C : EqualEnergyCode N M) (i j : Fin M) (s : ℝ) :
    0 ≤ pep C i j s := ENNReal.toReal_nonneg

lemma pep_le_one {N M : ℕ} (C : EqualEnergyCode N M) (i j : Fin M) (s : ℝ) :
    pep C i j s ≤ 1 := by
  unfold pep
  exact ENNReal.toReal_le_of_le_ofReal zero_le_one (by simpa using prob_le_one)

lemma serOf_nonneg {N M : ℕ} (C : EqualEnergyCode N M) (i : Fin M) (s : ℝ) :
    0 ≤ serOf C i s := ENNReal.toReal_nonneg

lemma serOf_le_one {N M : ℕ} (C : EqualEnergyCode N M) (i : Fin M) (s : ℝ) :
    serOf C i s ≤ 1 := by
  unfold serOf
  exact ENNReal.toReal_le_of_le_ofReal zero_le_one (by simpa using prob_le_one)

lemma serOf_eq_one_sub_pep_self {N M : ℕ} (C : EqualEnergyCode N M) (i : Fin M) (s : ℝ) :
    serOf C i s = 1 - pep C i i s := by
  unfold serOf pep
  have hmeas : MeasurableSet {z | scaleAdd (C.codeword i) z s ∈ mlVoronoi C i} :=
    (measurable_scaleAdd (C.codeword i) s) (mlVoronoi_measurableSet C i)
  have hcompl : {z | scaleAdd (C.codeword i) z s ∉ mlVoronoi C i} =
      {z | scaleAdd (C.codeword i) z s ∈ mlVoronoi C i}ᶜ := rfl
  rw [hcompl, prob_compl_eq_one_sub hmeas,
    ENNReal.toReal_sub_of_le prob_le_one ENNReal.one_ne_top, ENNReal.toReal_one]

lemma sum_pep_eq_one {N M : ℕ} (C : EqualEnergyCode N M) (i : Fin M) {s : ℝ} (hs : 0 < s) :
    ∑ j : Fin M, pep C i j s = 1 := by
  let S : Fin M → Set (Fin N → ℝ) := fun j => {z | scaleAdd (C.codeword i) z s ∈ mlVoronoi C j}
  have hmeas : ∀ j : Fin M, MeasurableSet (S j) := fun j =>
    (measurable_scaleAdd (C.codeword i) s) (mlVoronoi_measurableSet C j)
  have hdisj : Set.PairwiseDisjoint (Finset.univ : Finset (Fin M)) S := by
    intro a _ b _ hab
    exact (mlVoronoi_disjoint C hab).preimage (fun z => scaleAdd (C.codeword i) z s)
  have hsum_enn : (stdGauss N) (⋃ j ∈ (Finset.univ : Finset (Fin M)), S j) =
      ∑ j : Fin M, (stdGauss N) (S j) :=
    measure_biUnion_finset hdisj (fun j _ => hmeas j)
  have hunion_eq : (⋃ j ∈ (Finset.univ : Finset (Fin M)), S j) = ⋃ j : Fin M, S j := by
    ext z; simp
  have hunion_meas : MeasurableSet (⋃ j : Fin M, S j) := MeasurableSet.iUnion hmeas
  have hcompl : (stdGauss N) (⋃ j : Fin M, S j) = 1 := by
    have h1 := prob_compl_eq_one_sub (μ := stdGauss N) hunion_meas
    rw [mlVoronoi_ties_null C i hs] at h1
    have h2 : (1 : ℝ≥0∞) - (stdGauss N) (⋃ j : Fin M, S j) = 0 := h1.symm
    have h3 : (1 : ℝ≥0∞) ≤ (stdGauss N) (⋃ j : Fin M, S j) := tsub_eq_zero_iff_le.mp h2
    exact le_antisymm prob_le_one h3
  rw [hunion_eq, hcompl] at hsum_enn
  have hto := congrArg ENNReal.toReal hsum_enn.symm
  rw [ENNReal.toReal_one, ENNReal.toReal_sum (fun j _ => measure_ne_top _ _)] at hto
  exact hto

lemma serOf_eq_sum_pep {N M : ℕ} (C : EqualEnergyCode N M) (i : Fin M) {s : ℝ} (hs : 0 < s) :
    serOf C i s = ∑ j ∈ Finset.univ.erase i, pep C i j s := by
  have h1 := sum_pep_eq_one C i hs
  have h2 := Finset.add_sum_erase Finset.univ (fun j => pep C i j s) (Finset.mem_univ i)
  rw [serOf_eq_one_sub_pep_self]
  linarith

/-- Universal pairwise union bound for ML symbol error probability of any equal-energy code. -/
lemma serOf_le_sum_gaussTail {N M : ℕ} (C : EqualEnergyCode N M) (i : Fin M) {s : ℝ} (hs : 0 < s) :
    serOf C i s ≤ ∑ k ∈ Finset.univ.erase i,
      gaussTail (Real.sqrt s * Real.sqrt (distSq (C.codeword i) (C.codeword k)) / 2) := by
  let E : Fin M → Set (Fin N → ℝ) := fun k =>
    {z | Real.sqrt s * distSq (C.codeword i) (C.codeword k) / 2 ≤
         dot (C.codeword k - C.codeword i) z}
  have hsub : {z | scaleAdd (C.codeword i) z s ∉ mlVoronoi C i} ⊆
      ⋃ k ∈ Finset.univ.erase i, E k := by
    intro z hz
    simp only [mlVoronoi, Set.mem_ofPred_eq, not_forall] at hz
    obtain ⟨k, hki, hnotlt⟩ := hz
    have hle : distSq (scaleAdd (C.codeword i) z s) (C.codeword k) ≤
        distSq (scaleAdd (C.codeword i) z s) (C.codeword i) :=
      le_of_not_gt hnotlt
    have hdot := (distSq_scaleAdd_le_iff (C.codeword i) (C.codeword k) z hs).mp hle
    refine Set.mem_biUnion (Finset.mem_erase.mpr ⟨hki, Finset.mem_univ k⟩) ?_
    change Real.sqrt s * distSq (C.codeword i) (C.codeword k) / 2 ≤
      dot (C.codeword k - C.codeword i) z
    linarith
  have hmu : (stdGauss N) {z | scaleAdd (C.codeword i) z s ∉ mlVoronoi C i} ≤
      ∑ k ∈ Finset.univ.erase i, (stdGauss N) (E k) :=
    le_trans (measure_mono hsub) (measure_biUnion_finset_le _ _)
  have hto := ENNReal.toReal_mono
    (ENNReal.sum_ne_top.mpr fun k _ => measure_ne_top _ _) hmu
  rw [ENNReal.toReal_sum (fun k _ => measure_ne_top _ _)] at hto
  refine le_trans hto (Finset.sum_le_sum fun k hk => ?_)
  have hki : k ≠ i := (Finset.mem_erase.mp hk).1
  have hdiff_ne : C.codeword k - C.codeword i ≠ 0 := by
    intro h0
    apply hki
    apply C.injective
    funext t
    have ht := congrFun h0 t
    simp only [Pi.sub_apply, Pi.zero_apply] at ht
    linarith
  have hnorm : normSq (C.codeword k - C.codeword i) = distSq (C.codeword i) (C.codeword k) := by
    rw [normSq_sub, distSq_symm]
  rw [stdGauss_dot_ge hdiff_ne, hnorm]
  have hpos : 0 < distSq (C.codeword i) (C.codeword k) :=
    distSq_pos_of_ne (fun heq => hki (C.injective heq).symm)
  have hsqrt_ne : Real.sqrt (distSq (C.codeword i) (C.codeword k)) ≠ 0 :=
    (Real.sqrt_pos.mpr hpos).ne'
  have harg : Real.sqrt s * distSq (C.codeword i) (C.codeword k) / 2 /
      Real.sqrt (distSq (C.codeword i) (C.codeword k)) =
      Real.sqrt s * Real.sqrt (distSq (C.codeword i) (C.codeword k)) / 2 := by
    have hsq := Real.sq_sqrt hpos.le
    field_simp [hsqrt_ne]
    nlinarith
  rw [harg]

/-! ## Chi-Squared MGF and Upper Tail Bound -/

/-- Exact 1D Gaussian quadratic MGF: `E[exp(c X²)] = (1 - 2 c)^{-1/2}` for `c < 1/2`. -/
lemma integral_exp_mul_sq_gaussianReal {c : ℝ} (hc : c < 1 / 2) :
    ∫ x : ℝ, Real.exp (c * x ^ 2) ∂(gaussianReal 0 1) = (Real.sqrt (1 - 2 * c))⁻¹ := by
  have hb : 0 < 1 / 2 - c := by linarith
  rw [integral_gaussianReal_eq_integral_smul one_ne_zero]
  have hfun : (fun x : ℝ => gaussianPDFReal 0 1 x • Real.exp (c * x ^ 2)) =
      fun x : ℝ => (Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-(1 / 2 - c) * x ^ 2) := by
    funext x
    simp only [gaussianPDFReal, smul_eq_mul, NNReal.coe_one, mul_one, sub_zero]
    rw [mul_assoc, ← Real.exp_add]
    congr 2
    ring
  rw [hfun, integral_const_mul, integral_gaussian (1 / 2 - c)]
  have h12 : 0 < 1 - 2 * c := by linarith
  have h2pi : 0 < 2 * Real.pi := by positivity
  have harg : Real.pi / (1 / 2 - c) = 2 * Real.pi / (1 - 2 * c) := by
    field_simp [hb.ne', h12.ne']
  rw [harg, Real.sqrt_div h2pi.le]
  have hsqrt_2pi_ne : Real.sqrt (2 * Real.pi) ≠ 0 := (Real.sqrt_pos.mpr h2pi).ne'
  have hsqrt_12_ne : Real.sqrt (1 - 2 * c) ≠ 0 := (Real.sqrt_pos.mpr h12).ne'
  field_simp [hsqrt_2pi_ne, hsqrt_12_ne]

lemma integrable_exp_mul_sq_gaussianReal {c : ℝ} (hc : c < 1 / 2) :
    Integrable (fun x : ℝ => Real.exp (c * x ^ 2)) (gaussianReal 0 1) := by
  have hb : 0 < 1 / 2 - c := by linarith
  rw [gaussianReal_of_var_ne_zero 0 one_ne_zero,
    integrable_withDensity_iff (measurable_gaussianPDF 0 1)
      (ae_of_all _ fun _ => gaussianPDF_lt_top)]
  have hfun : (fun x : ℝ => Real.exp (c * x ^ 2) * (gaussianPDF 0 1 x).toReal) =
      fun x : ℝ => (Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-(1 / 2 - c) * x ^ 2) := by
    funext x
    simp only [toReal_gaussianPDF, gaussianPDFReal, NNReal.coe_one, mul_one, sub_zero]
    rw [mul_comm, mul_assoc, ← Real.exp_add]
    congr 2
    ring
  rw [hfun]
  exact (integrable_exp_neg_mul_sq hb).const_mul _

lemma lintegral_exp_mul_sq_gaussianReal {c : ℝ} (hc : c < 1 / 2) :
    ∫⁻ x : ℝ, ENNReal.ofReal (Real.exp (c * x ^ 2)) ∂(gaussianReal 0 1) =
      ENNReal.ofReal ((Real.sqrt (1 - 2 * c))⁻¹) := by
  rw [← ofReal_integral_eq_lintegral_ofReal (integrable_exp_mul_sq_gaussianReal hc)
    (ae_of_all _ fun x => (Real.exp_pos _).le), integral_exp_mul_sq_gaussianReal hc]

lemma integral_exp_mul_normSq_stdGauss {N : ℕ} {c : ℝ} (hc : c < 1 / 2) :
    ∫ z : Fin N → ℝ, Real.exp (c * normSq z) ∂(stdGauss N) =
      ((Real.sqrt (1 - 2 * c))⁻¹) ^ N := by
  have hprod : (fun z : Fin N → ℝ => Real.exp (c * normSq z)) =
      fun z : Fin N → ℝ => ∏ i : Fin N, Real.exp (c * (z i) ^ 2) := by
    funext z
    unfold normSq
    rw [Finset.mul_sum, Real.exp_sum]
  rw [hprod, stdGauss, integral_fintype_prod_eq_pow (f := fun x : ℝ => Real.exp (c * x ^ 2)),
    Fintype.card_fin, integral_exp_mul_sq_gaussianReal hc]

/-- Elementary calculus inequality: `1 ≤ (1 - x) exp(x + x²)` for `0 ≤ x ≤ 1/2`. -/
lemma one_le_one_sub_mul_exp {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1 / 2) :
    1 ≤ (1 - x) * Real.exp (x + x ^ 2) := by
  let f : ℝ → ℝ := fun t => (1 - t) * Real.exp (t + t ^ 2)
  have hderiv : ∀ t : ℝ, HasDerivAt f (t * (1 - 2 * t) * Real.exp (t + t ^ 2)) t := by
    intro t
    have h1 : HasDerivAt (fun s : ℝ => 1 - s) (-1) t :=
      (hasDerivAt_id' t).const_sub (1 : ℝ)
    have h2 : HasDerivAt (fun s : ℝ => s + s ^ 2) (1 + 2 * t) t := by
      convert (hasDerivAt_id' t).add (hasDerivAt_pow 2 t) using 1
      ring
    have h3 := h1.mul h2.exp
    convert h3 using 1
    ring
  have hmono : MonotoneOn f (Set.Icc 0 (1 / 2)) := by
    refine monotoneOn_of_deriv_nonneg (convex_Icc 0 (1 / 2))
      (fun t _ => (hderiv t).continuousAt.continuousWithinAt)
      (fun t _ => (hderiv t).differentiableAt.differentiableWithinAt)
      (fun t ht => ?_)
    rw [interior_Icc] at ht
    rw [(hderiv t).deriv]
    have h1 : 0 ≤ t := ht.1.le
    have h2 : 0 ≤ 1 - 2 * t := by linarith [ht.2]
    exact mul_nonneg (mul_nonneg h1 h2) (Real.exp_pos _).le
  have h0 : f 0 ≤ f x := hmono ⟨le_rfl, by norm_num⟩ ⟨hx0, hx1⟩ hx0
  simpa [f] using h0

/-- Chi-squared upper tail bound: `P(‖Z‖² > L + L^{3/4}) ≤ exp(-(3/32) √L)` for `L ≥ 1`. -/
lemma stdGauss_normSq_tail {L : ℕ} (hL : 1 ≤ L) :
    ((stdGauss L) {z | (L : ℝ) + (L : ℝ) ^ ((3 : ℝ) / 4) < normSq z}).toReal ≤
      Real.exp (-(3 / 32 : ℝ) * Real.sqrt (L : ℝ)) := by
  have hLpos : (0 : ℝ) < (L : ℝ) := Nat.cast_pos.mpr hL
  have hL1 : (1 : ℝ) ≤ (L : ℝ) := Nat.one_le_cast.mpr hL
  let lam : ℝ := (L : ℝ) ^ (-(1 : ℝ) / 4) / 8
  have hLpow_pos : 0 < (L : ℝ) ^ (-(1 : ℝ) / 4) := Real.rpow_pos_of_pos hLpos _
  have hLpow_le1 : (L : ℝ) ^ (-(1 : ℝ) / 4) ≤ 1 :=
    Real.rpow_le_one_of_one_le_of_nonpos hL1 (by norm_num)
  have hlam_pos : 0 < lam := by positivity
  have h2lam_le : 2 * lam ≤ 1 / 4 := by
    dsimp only [lam]
    linarith
  have hlam_lt : lam < 1 / 2 := by linarith
  have hmgf : ∫⁻ z : Fin L → ℝ, ENNReal.ofReal (Real.exp (lam * normSq z)) ∂(stdGauss L) =
      ENNReal.ofReal (((Real.sqrt (1 - 2 * lam))⁻¹) ^ L) := by
    have hprod : (fun z : Fin L → ℝ => ENNReal.ofReal (Real.exp (lam * normSq z))) =
        fun z : Fin L → ℝ => ∏ i : Fin L, ENNReal.ofReal (Real.exp (lam * (z i) ^ 2)) := by
      funext z
      unfold normSq
      rw [Finset.mul_sum, Real.exp_sum,
        ENNReal.ofReal_prod_of_nonneg (fun i _ => (Real.exp_pos _).le)]
    have hint_g : Integrable (fun z : Fin L → ℝ => Real.exp (lam * normSq z)) (stdGauss L) := by
      have h1 : (fun z : Fin L → ℝ => Real.exp (lam * normSq z)) =
          fun z : Fin L → ℝ => ∏ i : Fin L, Real.exp (lam * (z i) ^ 2) := by
        funext z
        unfold normSq
        rw [Finset.mul_sum, Real.exp_sum]
      rw [h1, stdGauss]
      exact Integrable.fintype_prod (f := fun (_ : Fin L) (x : ℝ) => Real.exp (lam * x ^ 2))
        (fun _ => integrable_exp_mul_sq_gaussianReal hlam_lt)
    rw [← ofReal_integral_eq_lintegral_ofReal hint_g (ae_of_all _ fun _ => (Real.exp_pos _).le),
      integral_exp_mul_normSq_stdGauss hlam_lt]
  let thresh : ℝ := (L : ℝ) + (L : ℝ) ^ ((3 : ℝ) / 4)
  have hsub : {z : Fin L → ℝ | thresh < normSq z} ⊆
      {z : Fin L → ℝ | ENNReal.ofReal (Real.exp (lam * thresh)) ≤
        ENNReal.ofReal (Real.exp (lam * normSq z))} := by
    intro z hz
    exact ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hz.le hlam_pos.le))
  have hmeas_f : Measurable (fun z : Fin L → ℝ => ENNReal.ofReal (Real.exp (lam * normSq z))) :=
    (Real.continuous_exp.measurable.comp (measurable_const.mul (measurable_normSq L))).ennreal_ofReal
  have hmarkov := mul_meas_ge_le_lintegral (μ := stdGauss L) hmeas_f (ENNReal.ofReal (Real.exp (lam * thresh)))
  rw [hmgf] at hmarkov
  have hle_enn : ENNReal.ofReal (Real.exp (lam * thresh)) *
      (stdGauss L) {z | thresh < normSq z} ≤
      ENNReal.ofReal (((Real.sqrt (1 - 2 * lam))⁻¹) ^ L) :=
    le_trans (mul_le_mul_right (measure_mono (μ := stdGauss L) hsub) _) hmarkov
  have hto := ENNReal.toReal_mono ENNReal.ofReal_ne_top hle_enn
  rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (Real.exp_pos _).le,
    ENNReal.toReal_ofReal (by positivity)] at hto
  have hprob_le : ((stdGauss L) {z | thresh < normSq z}).toReal ≤
      ((Real.sqrt (1 - 2 * lam))⁻¹) ^ L / Real.exp (lam * thresh) :=
    (le_div_iff₀' (Real.exp_pos _)).mpr hto
  have h1sub : 1 ≤ (1 - 2 * lam) * Real.exp (2 * lam + (2 * lam) ^ 2) :=
    one_le_one_sub_mul_exp (by linarith) (by linarith)
  have h12_pos : 0 < 1 - 2 * lam := by linarith
  have hinv_le : (1 - 2 * lam)⁻¹ ≤ Real.exp (2 * lam + (2 * lam) ^ 2) := by
    rw [inv_le_iff_one_le_mul₀' h12_pos]
    exact h1sub
  have hsqrt_inv_le : (Real.sqrt (1 - 2 * lam))⁻¹ ≤ Real.exp (lam + 2 * lam ^ 2) := by
    have hsq1 : ((Real.sqrt (1 - 2 * lam))⁻¹) ^ 2 = (1 - 2 * lam)⁻¹ := by
      rw [inv_pow, Real.sq_sqrt h12_pos.le]
    have hsq2 : (Real.exp (lam + 2 * lam ^ 2)) ^ 2 = Real.exp (2 * lam + (2 * lam) ^ 2) := by
      rw [← Real.exp_nat_mul]
      congr 1
      ring
    nlinarith [Real.exp_pos (lam + 2 * lam ^ 2), Real.sqrt_nonneg (1 - 2 * lam),
      inv_nonneg.mpr (Real.sqrt_nonneg (1 - 2 * lam))]
  have hpow_le : ((Real.sqrt (1 - 2 * lam))⁻¹) ^ L ≤
      Real.exp ((L : ℝ) * (lam + 2 * lam ^ 2)) := by
    calc ((Real.sqrt (1 - 2 * lam))⁻¹) ^ L
        ≤ (Real.exp (lam + 2 * lam ^ 2)) ^ L :=
          pow_le_pow_left₀ (by positivity) hsqrt_inv_le L
      _ = Real.exp ((L : ℝ) * (lam + 2 * lam ^ 2)) := by rw [← Real.exp_nat_mul]
  refine le_trans hprob_le ?_
  calc ((Real.sqrt (1 - 2 * lam))⁻¹) ^ L / Real.exp (lam * thresh)
      ≤ Real.exp ((L : ℝ) * (lam + 2 * lam ^ 2)) / Real.exp (lam * thresh) :=
        div_le_div_of_nonneg_right hpow_le (Real.exp_pos _).le
    _ = Real.exp ((L : ℝ) * (lam + 2 * lam ^ 2) - lam * thresh) := (Real.exp_sub _ _).symm
    _ = Real.exp (-(3 / 32 : ℝ) * Real.sqrt (L : ℝ)) := by
        congr 1
        have hsqrt_rpow : Real.sqrt (L : ℝ) = (L : ℝ) ^ ((1 : ℝ) / 2) := Real.sqrt_eq_rpow _
        have hlam_sq : lam ^ 2 = (L : ℝ) ^ (-(1 : ℝ) / 2) / 64 := by
          dsimp only [lam]
          rw [div_pow, ← Real.rpow_natCast ((L : ℝ) ^ (-(1 : ℝ) / 4)) 2,
            ← Real.rpow_mul hLpos.le]
          norm_num
        have h1 : (L : ℝ) * lam ^ 2 = Real.sqrt (L : ℝ) / 64 := by
          rw [hlam_sq, hsqrt_rpow]
          have hmul : (L : ℝ) * (L : ℝ) ^ (-(1 : ℝ) / 2) = (L : ℝ) ^ ((1 : ℝ) / 2) := by
            conv_lhs => arg 1; rw [← Real.rpow_one (L : ℝ)]
            rw [← Real.rpow_add hLpos]
            norm_num
          linarith
        have h2 : lam * (L : ℝ) ^ ((3 : ℝ) / 4) = Real.sqrt (L : ℝ) / 8 := by
          dsimp only [lam]
          rw [hsqrt_rpow]
          have hmul : (L : ℝ) ^ (-(1 : ℝ) / 4) * (L : ℝ) ^ ((3 : ℝ) / 4) =
              (L : ℝ) ^ ((1 : ℝ) / 2) := by
            rw [← Real.rpow_add hLpos]
            norm_num
          linarith
        dsimp only [thresh]
        linarith

/-! ## Householder Orthogonal Invariance and Spherical-Cap Tail Bound -/

/-- Explicit Householder `LinearIsometryEquiv` on `EuclideanSpace ℝ (Fin L)` mapping
`e₀ = basisFun ⟨0, hL⟩` to any unit vector `u`. -/
noncomputable def householderToUnit {L : ℕ} (hL : 0 < L) (u : EuclideanSpace ℝ (Fin L))
    (hu : ‖u‖ = 1) : EuclideanSpace ℝ (Fin L) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin L) :=
  let e0 : EuclideanSpace ℝ (Fin L) := EuclideanSpace.basisFun (Fin L) ℝ ⟨0, hL⟩
  if heq : u = e0 then
    LinearIsometryEquiv.refl ℝ _
  else
    let w : EuclideanSpace ℝ (Fin L) := u - e0
    have hw_ne : w ≠ 0 := sub_ne_zero.mpr heq
    have hw_sq_pos : 0 < ‖w‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hw_ne)
    let f : EuclideanSpace ℝ (Fin L) →ₗ[ℝ] EuclideanSpace ℝ (Fin L) :=
      { toFun := fun x => x - ((2 * ⟪w, x⟫) / ‖w‖ ^ 2) • w
        map_add' := fun x y => by
          rw [inner_add_right]
          have h : 2 * (⟪w, x⟫ + ⟪w, y⟫) / ‖w‖ ^ 2 =
              2 * ⟪w, x⟫ / ‖w‖ ^ 2 + 2 * ⟪w, y⟫ / ‖w‖ ^ 2 := by ring
          rw [h, add_smul]
          abel
        map_smul' := fun c x => by
          simp only [RingHom.id_apply, inner_smul_right]
          have h : 2 * (c * ⟪w, x⟫) / ‖w‖ ^ 2 = c * (2 * ⟪w, x⟫ / ‖w‖ ^ 2) := by ring
          rw [h, mul_smul, ← smul_sub c x] }
    have hinv : ∀ x, f (f x) = x := fun x => by
      change (x - ((2 * ⟪w, x⟫) / ‖w‖ ^ 2) • w) -
          ((2 * ⟪w, x - ((2 * ⟪w, x⟫) / ‖w‖ ^ 2) • w⟫) / ‖w‖ ^ 2) • w = x
      rw [inner_sub_right, inner_smul_right, real_inner_self_eq_norm_sq]
      have hc : 2 * (⟪w, x⟫ - 2 * ⟪w, x⟫ / ‖w‖ ^ 2 * ‖w‖ ^ 2) / ‖w‖ ^ 2 =
          -(2 * ⟪w, x⟫ / ‖w‖ ^ 2) := by
        field_simp [hw_sq_pos.ne']
        ring
      rw [hc, neg_smul, sub_neg_eq_add, sub_add_cancel]
    have hnorm : ∀ x, ‖f x‖ = ‖x‖ := fun x => by
      have hsq : ‖f x‖ ^ 2 = ‖x‖ ^ 2 := by
        rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq]
        change ⟪x - ((2 * ⟪w, x⟫) / ‖w‖ ^ 2) • w, x - ((2 * ⟪w, x⟫) / ‖w‖ ^ 2) • w⟫ = ⟪x, x⟫
        simp only [inner_sub_left, inner_sub_right, inner_smul_left, inner_smul_right,
          real_inner_self_eq_norm_sq, conj_trivial]
        rw [real_inner_comm x w]
        field_simp [hw_sq_pos.ne']
        ring
      nlinarith [norm_nonneg (f x), norm_nonneg x]
    { toLinearEquiv :=
        { toLinearMap := f
          invFun := f
          left_inv := hinv
          right_inv := hinv }
      norm_map' := hnorm }

lemma householderToUnit_apply_e0 {L : ℕ} (hL : 0 < L) (u : EuclideanSpace ℝ (Fin L))
    (hu : ‖u‖ = 1) :
    householderToUnit hL u hu (EuclideanSpace.basisFun (Fin L) ℝ ⟨0, hL⟩) = u := by
  let e0 : EuclideanSpace ℝ (Fin L) := EuclideanSpace.basisFun (Fin L) ℝ ⟨0, hL⟩
  have he0 : ‖e0‖ = 1 := (EuclideanSpace.basisFun (Fin L) ℝ).orthonormal.1 ⟨0, hL⟩
  unfold householderToUnit
  dsimp only
  split_ifs with heq
  · exact heq.symm
  · change e0 - ((2 * ⟪u - e0, e0⟫) / ‖u - e0‖ ^ 2) • (u - e0) = u
    have hw_ne : u - e0 ≠ 0 := sub_ne_zero.mpr heq
    have hw_sq_pos : 0 < ‖u - e0‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hw_ne)
    have hsq : ‖u - e0‖ ^ 2 = 2 - 2 * ⟪u, e0⟫ := by
      rw [← real_inner_self_eq_norm_sq, inner_sub_left, inner_sub_right, inner_sub_right,
        real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq, hu, he0, real_inner_comm e0 u]
      ring
    have hdot : ⟪u - e0, e0⟫ = ⟪u, e0⟫ - 1 := by
      rw [inner_sub_left, real_inner_self_eq_norm_sq, he0]
      ring
    have hcoeff : 2 * ⟪u - e0, e0⟫ / ‖u - e0‖ ^ 2 = -1 := by
      rw [hdot, hsq]
      have hden : 2 - 2 * ⟪u, e0⟫ ≠ 0 := by linarith
      have h1 : 1 - ⟪u, e0⟫ ≠ 0 := by
        intro h
        exact hden (by linarith)
      rw [show 2 * (⟪u, e0⟫ - 1) = -(2 * (1 - ⟪u, e0⟫)) by ring,
        show 2 - 2 * ⟪u, e0⟫ = 2 * (1 - ⟪u, e0⟫) by ring, neg_div]
      exact congrArg Neg.neg (div_self (mul_ne_zero two_ne_zero h1))
    rw [hcoeff, neg_one_smul, sub_neg_eq_add]
    abel

/-- Spherical-cap tail bound for an isotropic Gaussian vector: for any unit vector `v ∈ ℝ^L`
(`L ≥ 2`) and `0 < τ < 1`,
`P(⟨G, v⟩² ≥ τ² ‖G‖²) ≤ 2 √L (1 - τ²)^{(L - 1) / 2}`. -/
lemma stdGauss_spherical_cap_bound {L : ℕ} (hL : 2 ≤ L) {v : Fin L → ℝ} (hv : normSq v = 1)
    {τ : ℝ} (hτ0 : 0 < τ) (hτ1 : τ < 1) :
    ((stdGauss L) {g | τ ^ 2 * normSq g ≤ (dot g v) ^ 2}).toReal ≤
      2 * Real.sqrt (L : ℝ) * (1 - τ ^ 2) ^ (((L : ℝ) - 1) / 2) := by
  have hL0 : 0 < L := by omega
  have hLpos : (0 : ℝ) < (L : ℝ) := Nat.cast_pos.mpr hL0
  have hLm1_pos : (0 : ℝ) < (L : ℝ) - 1 := by
    have : (2 : ℝ) ≤ (L : ℝ) := Nat.ofNat_le_cast.mpr hL
    linarith
  let u : EuclideanSpace ℝ (Fin L) := WithLp.toLp 2 v
  have hu : ‖u‖ = 1 := by
    have hsq : ‖u‖ ^ 2 = 1 := by
      rw [EuclideanSpace.real_norm_sq_eq]
      exact hv
    nlinarith [norm_nonneg u]
  let H := householderToUnit hL0 u hu
  let e0 : EuclideanSpace ℝ (Fin L) := EuclideanSpace.basisFun (Fin L) ℝ ⟨0, hL0⟩
  have hHe0 : H e0 = u := householderToUnit_apply_e0 hL0 u hu
  -- Rotate the event to the first coordinate via `stdGaussian_map H`.
  have hrot : (stdGauss L) {g | τ ^ 2 * normSq g ≤ (dot g v) ^ 2} =
      (stdGauss L) {g | τ ^ 2 * normSq g ≤ (g ⟨0, hL0⟩) ^ 2} := by
    let S₁ : Set (EuclideanSpace ℝ (Fin L)) := {x | τ ^ 2 * ‖x‖ ^ 2 ≤ ⟪x, u⟫ ^ 2}
    let S₀ : Set (EuclideanSpace ℝ (Fin L)) := {x | τ ^ 2 * ‖x‖ ^ 2 ≤ ⟪x, e0⟫ ^ 2}
    have hS₁_meas : MeasurableSet S₁ :=
      measurableSet_le (measurable_const.mul (continuous_norm.measurable.pow_const 2))
        ((continuous_id'.inner continuous_const).measurable.pow_const 2)
    have hS₀_meas : MeasurableSet S₀ :=
      measurableSet_le (measurable_const.mul (continuous_norm.measurable.pow_const 2))
        ((continuous_id'.inner continuous_const).measurable.pow_const 2)
    have hpre₁ : (WithLp.toLp 2 : (Fin L → ℝ) → EuclideanSpace ℝ (Fin L)) ⁻¹' S₁ =
        {g | τ ^ 2 * normSq g ≤ (dot g v) ^ 2} := by
      ext g
      simp only [Set.mem_preimage, Set.mem_ofPred_eq, S₁, EuclideanSpace.real_norm_sq_eq,
        PiLp.inner_apply, RCLike.inner_apply, conj_trivial, u]
      have hdot : ∑ i : Fin L, v i * g i = dot g v := by
        unfold dot
        exact Finset.sum_congr rfl fun i _ => mul_comm _ _
      rw [hdot]
      rfl
    have hpre₀ : (WithLp.toLp 2 : (Fin L → ℝ) → EuclideanSpace ℝ (Fin L)) ⁻¹' S₀ =
        {g | τ ^ 2 * normSq g ≤ (g ⟨0, hL0⟩) ^ 2} := by
      ext g
      simp only [Set.mem_preimage, Set.mem_ofPred_eq, S₀, EuclideanSpace.real_norm_sq_eq,
        PiLp.inner_apply, RCLike.inner_apply, conj_trivial, e0,
        EuclideanSpace.basisFun_apply]
      have hdot0 : ∑ i : Fin L, (EuclideanSpace.single (⟨0, hL0⟩ : Fin L) (1 : ℝ)) i * g i =
          g ⟨0, hL0⟩ := by
        rw [Finset.sum_eq_single ⟨0, hL0⟩]
        · simp [PiLp.single_apply]
        · intro b _ hb
          simp [PiLp.single_apply, hb]
        · intro h; exact absurd (Finset.mem_univ _) h
      rw [hdot0]
      rfl
    have hHpre : H ⁻¹' S₁ = S₀ := by
      ext x
      simp only [Set.mem_preimage, Set.mem_ofPred_eq, S₁, S₀, LinearIsometryEquiv.norm_map, ← hHe0,
        LinearIsometryEquiv.inner_map_map]
    have htoLp_meas : Measurable (WithLp.toLp 2 : (Fin L → ℝ) → EuclideanSpace ℝ (Fin L)) := by
      fun_prop
    rw [← hpre₁, ← Measure.map_apply htoLp_meas hS₁_meas, stdGauss, map_pi_eq_stdGaussian,
      ← stdGaussian_map H, Measure.map_apply H.continuous.measurable hS₁_meas, hHpre,
      ← map_pi_eq_stdGaussian, Measure.map_apply htoLp_meas hS₀_meas, hpre₀]
  rw [hrot]
  -- Apply Chernoff bound to `(1 - τ²) g₀² - τ² ∑_{i ≠ 0} gᵢ² ≥ 0`.
  have h1τ_pos : 0 < 1 - τ ^ 2 := by nlinarith
  let c₁ : ℝ := (1 - 1 / (L : ℝ)) / 2
  let t : ℝ := c₁ / (1 - τ ^ 2)
  let c₂ : ℝ := t * τ ^ 2
  have hc₁_pos : 0 < c₁ := by
    have : 1 / (L : ℝ) < 1 := (div_lt_one hLpos).mpr (by exact_mod_cast (by omega : 1 < L))
    dsimp only [c₁]
    linarith
  have hc₁_lt : c₁ < 1 / 2 := by
    have : 0 < 1 / (L : ℝ) := one_div_pos.mpr hLpos
    dsimp only [c₁]
    linarith
  have ht_pos : 0 < t := div_pos hc₁_pos h1τ_pos
  have hc₂_pos : 0 < c₂ := mul_pos ht_pos (sq_pos_of_pos hτ0)
  let coeff : Fin L → ℝ := fun i => if i = ⟨0, hL0⟩ then c₁ else -c₂
  have hcoeff_lt : ∀ i : Fin L, coeff i < 1 / 2 := by
    intro i
    dsimp only [coeff]
    split_ifs
    · exact hc₁_lt
    · linarith
  let F : (Fin L → ℝ) → ℝ := fun g => ∏ i : Fin L, Real.exp (coeff i * (g i) ^ 2)
  have hF_ge_one : ∀ g : Fin L → ℝ, τ ^ 2 * normSq g ≤ (g ⟨0, hL0⟩) ^ 2 → 1 ≤ F g := by
    intro g hg
    have hsplit : normSq g = (g ⟨0, hL0⟩) ^ 2 +
        ∑ i ∈ Finset.univ.erase ⟨0, hL0⟩, (g i) ^ 2 := by
      unfold normSq
      exact (Finset.add_sum_erase Finset.univ (fun i => (g i) ^ 2) (Finset.mem_univ _)).symm
    have hnonneg : 0 ≤ (1 - τ ^ 2) * (g ⟨0, hL0⟩) ^ 2 -
        τ ^ 2 * ∑ i ∈ Finset.univ.erase ⟨0, hL0⟩, (g i) ^ 2 := by
      rw [hsplit] at hg
      have h1 : τ ^ 2 * ((g ⟨0, hL0⟩) ^ 2 + ∑ i ∈ Finset.univ.erase ⟨0, hL0⟩, (g i) ^ 2) =
          τ ^ 2 * (g ⟨0, hL0⟩) ^ 2 + τ ^ 2 * ∑ i ∈ Finset.univ.erase ⟨0, hL0⟩, (g i) ^ 2 := by ring
      have h2 : (1 - τ ^ 2) * (g ⟨0, hL0⟩) ^ 2 = (g ⟨0, hL0⟩) ^ 2 - τ ^ 2 * (g ⟨0, hL0⟩) ^ 2 := by
        ring
      linarith
    have hprod_eq : F g = Real.exp (t * ((1 - τ ^ 2) * (g ⟨0, hL0⟩) ^ 2 -
        τ ^ 2 * ∑ i ∈ Finset.univ.erase ⟨0, hL0⟩, (g i) ^ 2)) := by
      dsimp only [F]
      rw [← Real.exp_sum, ← Finset.add_sum_erase _ _ (Finset.mem_univ (⟨0, hL0⟩ : Fin L))]
      congr 1
      have h0 : coeff ⟨0, hL0⟩ = c₁ := by simp [coeff]
      have hrest : ∑ i ∈ Finset.univ.erase ⟨0, hL0⟩, coeff i * (g i) ^ 2 =
          -c₂ * ∑ i ∈ Finset.univ.erase ⟨0, hL0⟩, (g i) ^ 2 := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun i hi => ?_
        have hne : i ≠ ⟨0, hL0⟩ := (Finset.mem_erase.mp hi).1
        simp [coeff, hne]
      rw [h0, hrest]
      have htc₁ : t * (1 - τ ^ 2) = c₁ := div_mul_cancel₀ c₁ h1τ_pos.ne'
      rw [← htc₁]
      dsimp only [c₂]
      ring
    rw [hprod_eq]
    exact Real.one_le_exp (mul_nonneg ht_pos.le hnonneg)
  have hF_int : Integrable F (stdGauss L) := by
    rw [stdGauss]
    exact Integrable.fintype_prod (f := fun (i : Fin L) (x : ℝ) => Real.exp (coeff i * x ^ 2))
      (fun i => integrable_exp_mul_sq_gaussianReal (hcoeff_lt i))
  have hF_eval : ∫ g : Fin L → ℝ, F g ∂(stdGauss L) =
      Real.sqrt (L : ℝ) * ((Real.sqrt (1 + 2 * c₂))⁻¹) ^ (L - 1) := by
    rw [stdGauss, integral_fintype_prod_eq_prod
      (f := fun (i : Fin L) (x : ℝ) => Real.exp (coeff i * x ^ 2))]
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ (⟨0, hL0⟩ : Fin L))]
    have h0 : ∫ x : ℝ, Real.exp (coeff ⟨0, hL0⟩ * x ^ 2) ∂(gaussianReal 0 1) =
        Real.sqrt (L : ℝ) := by
      have hc0 : coeff ⟨0, hL0⟩ = c₁ := by simp [coeff]
      rw [hc0, integral_exp_mul_sq_gaussianReal hc₁_lt]
      have h12c : 1 - 2 * c₁ = 1 / (L : ℝ) := by dsimp only [c₁]; ring
      rw [h12c, one_div, Real.sqrt_inv, inv_inv]
    have hrest : ∏ i ∈ Finset.univ.erase ⟨0, hL0⟩,
        ∫ x : ℝ, Real.exp (coeff i * x ^ 2) ∂(gaussianReal 0 1) =
        ((Real.sqrt (1 + 2 * c₂))⁻¹) ^ (L - 1) := by
      have hcongr : ∀ i ∈ Finset.univ.erase (⟨0, hL0⟩ : Fin L),
          ∫ x : ℝ, Real.exp (coeff i * x ^ 2) ∂(gaussianReal 0 1) =
            (Real.sqrt (1 + 2 * c₂))⁻¹ := by
        intro i hi
        have hne : i ≠ ⟨0, hL0⟩ := (Finset.mem_erase.mp hi).1
        have hci : coeff i = -c₂ := by simp [coeff, hne]
        rw [hci, integral_exp_mul_sq_gaussianReal (by linarith)]
        congr 2
        ring
      rw [Finset.prod_congr rfl hcongr, Finset.prod_const, Finset.card_erase_of_mem (Finset.mem_univ _),
        Finset.card_fin]
    rw [h0, hrest]
  -- Markov inequality in `ℝ≥0∞` using `hF_ge_one`.
  have hsub_m : {g : Fin L → ℝ | τ ^ 2 * normSq g ≤ (g ⟨0, hL0⟩) ^ 2} ⊆
      {g : Fin L → ℝ | (1 : ℝ≥0∞) ≤ ENNReal.ofReal (F g)} := by
    intro g hg
    simpa using ENNReal.ofReal_le_ofReal (hF_ge_one g hg)
  have hF_meas : Measurable (fun g : Fin L → ℝ => ENNReal.ofReal (F g)) := by
    refine Measurable.ennreal_ofReal ?_
    refine Finset.measurable_prod Finset.univ fun i _ => ?_
    exact Real.continuous_exp.measurable.comp
      (measurable_const.mul ((measurable_pi_apply i).pow_const 2))
  have hmarkov := mul_meas_ge_le_lintegral (μ := stdGauss L) hF_meas (1 : ℝ≥0∞)
  rw [one_mul, ← ofReal_integral_eq_lintegral_ofReal hF_int
    (ae_of_all _ fun g => Finset.prod_nonneg fun i _ => (Real.exp_pos _).le), hF_eval] at hmarkov
  have hprob : ((stdGauss L) {g | τ ^ 2 * normSq g ≤ (g ⟨0, hL0⟩) ^ 2}).toReal ≤
      Real.sqrt (L : ℝ) * ((Real.sqrt (1 + 2 * c₂))⁻¹) ^ (L - 1) := by
    have h1 := ENNReal.toReal_mono ENNReal.ofReal_ne_top (le_trans (measure_mono hsub_m) hmarkov)
    rwa [ENNReal.toReal_ofReal (by positivity)] at h1
  -- Bound `(1 + 2 c₂)⁻¹ ≤ (1 - τ²) * (L / (L - 1))` and `(L / (L - 1))^{(L-1)/2} ≤ 2`.
  have h12c₂ : 1 + 2 * c₂ = (1 - τ ^ 2 / (L : ℝ)) / (1 - τ ^ 2) := by
    dsimp only [c₂, t, c₁]
    field_simp [h1τ_pos.ne', hLpos.ne']
    ring
  have hden_ge : ((L : ℝ) - 1) / (L : ℝ) ≤ 1 - τ ^ 2 / (L : ℝ) := by
    have hτ_le1 : τ ^ 2 ≤ 1 := by nlinarith
    have hdiv_le : τ ^ 2 / (L : ℝ) ≤ 1 / (L : ℝ) := div_le_div_of_nonneg_right hτ_le1 hLpos.le
    have : ((L : ℝ) - 1) / (L : ℝ) = 1 - 1 / (L : ℝ) := by field_simp [hLpos.ne']
    linarith
  have hden_pos : 0 < 1 - τ ^ 2 / (L : ℝ) := lt_of_lt_of_le (div_pos hLm1_pos hLpos) hden_ge
  have hinv_c₂ : (1 + 2 * c₂)⁻¹ ≤ (1 - τ ^ 2) * ((L : ℝ) / ((L : ℝ) - 1)) := by
    rw [h12c₂, inv_div]
    calc (1 - τ ^ 2) / (1 - τ ^ 2 / (L : ℝ))
        ≤ (1 - τ ^ 2) / (((L : ℝ) - 1) / (L : ℝ)) :=
          div_le_div_of_nonneg_left h1τ_pos.le (div_pos hLm1_pos hLpos) hden_ge
      _ = (1 - τ ^ 2) * ((L : ℝ) / ((L : ℝ) - 1)) := by
          field_simp [hLpos.ne', hLm1_pos.ne']
  have hsqrt_c₂ : (Real.sqrt (1 + 2 * c₂))⁻¹ ≤
      Real.sqrt ((1 - τ ^ 2) * ((L : ℝ) / ((L : ℝ) - 1))) := by
    rw [← Real.sqrt_inv]
    exact Real.sqrt_le_sqrt hinv_c₂
  have hpow_bound : ((Real.sqrt (1 + 2 * c₂))⁻¹) ^ (L - 1) ≤
      2 * (1 - τ ^ 2) ^ (((L : ℝ) - 1) / 2) := by
    have hstep1 : ((Real.sqrt (1 + 2 * c₂))⁻¹) ^ (L - 1) ≤
        (Real.sqrt ((1 - τ ^ 2) * ((L : ℝ) / ((L : ℝ) - 1)))) ^ (L - 1) :=
      pow_le_pow_left₀ (by positivity) hsqrt_c₂ (L - 1)
    have hL1 : 1 ≤ L := by omega
    have hcast : ((L - 1 : ℕ) : ℝ) = (L : ℝ) - 1 := by rw [Nat.cast_sub hL1, Nat.cast_one]
    have hsplit : (Real.sqrt ((1 - τ ^ 2) * ((L : ℝ) / ((L : ℝ) - 1)))) ^ (L - 1) =
        (1 - τ ^ 2) ^ (((L : ℝ) - 1) / 2) *
          ((L : ℝ) / ((L : ℝ) - 1)) ^ (((L : ℝ) - 1) / 2) := by
      rw [Real.sqrt_mul h1τ_pos.le, mul_pow, Real.sqrt_eq_rpow, Real.sqrt_eq_rpow,
        ← Real.rpow_natCast ((1 - τ ^ 2) ^ ((1 : ℝ) / 2)),
        ← Real.rpow_natCast (((L : ℝ) / ((L : ℝ) - 1)) ^ ((1 : ℝ) / 2)),
        ← Real.rpow_mul h1τ_pos.le, ← Real.rpow_mul (div_pos hLpos hLm1_pos).le, hcast]
      congr 2 <;> ring
    have hratio : (L : ℝ) / ((L : ℝ) - 1) = 1 + 1 / ((L : ℝ) - 1) := by
      field_simp [hLm1_pos.ne']
      ring
    have hratio_le : (L : ℝ) / ((L : ℝ) - 1) ≤ Real.exp (1 / ((L : ℝ) - 1)) := by
      rw [hratio, add_comm]
      exact Real.add_one_le_exp _
    have hexp_half : ((L : ℝ) / ((L : ℝ) - 1)) ^ (((L : ℝ) - 1) / 2) ≤ 2 := by
      calc ((L : ℝ) / ((L : ℝ) - 1)) ^ (((L : ℝ) - 1) / 2)
          ≤ (Real.exp (1 / ((L : ℝ) - 1))) ^ (((L : ℝ) - 1) / 2) :=
            Real.rpow_le_rpow (div_pos hLpos hLm1_pos).le hratio_le (by positivity)
        _ = Real.exp ((1 / ((L : ℝ) - 1)) * (((L : ℝ) - 1) / 2)) :=
            (Real.exp_mul _ _).symm
        _ = Real.exp (1 / 2) := by
            congr 1
            field_simp [hLm1_pos.ne']
        _ ≤ 2 := by
            have h1 : Real.exp (1 / 2 : ℝ) ^ 2 = Real.exp 1 := by
              rw [← Real.exp_nat_mul]
              norm_num
            have he : Real.exp 1 < 4 := lt_trans Real.exp_one_lt_d9 (by norm_num)
            nlinarith [Real.exp_pos (1 / 2 : ℝ)]
    have hτpow_nn : 0 ≤ (1 - τ ^ 2) ^ (((L : ℝ) - 1) / 2) :=
      Real.rpow_nonneg h1τ_pos.le _
    calc ((Real.sqrt (1 + 2 * c₂))⁻¹) ^ (L - 1)
        ≤ (1 - τ ^ 2) ^ (((L : ℝ) - 1) / 2) *
            ((L : ℝ) / ((L : ℝ) - 1)) ^ (((L : ℝ) - 1) / 2) := by
          rw [← hsplit]; exact hstep1
      _ ≤ (1 - τ ^ 2) ^ (((L : ℝ) - 1) / 2) * 2 :=
          mul_le_mul_of_nonneg_left hexp_half hτpow_nn
      _ = 2 * (1 - τ ^ 2) ^ (((L : ℝ) - 1) / 2) := mul_comm _ _
  calc ((stdGauss L) {g | τ ^ 2 * normSq g ≤ (g ⟨0, hL0⟩) ^ 2}).toReal
      ≤ Real.sqrt (L : ℝ) * ((Real.sqrt (1 + 2 * c₂))⁻¹) ^ (L - 1) := hprob
    _ ≤ Real.sqrt (L : ℝ) * (2 * (1 - τ ^ 2) ^ (((L : ℝ) - 1) / 2)) :=
        mul_le_mul_of_nonneg_left hpow_bound (Real.sqrt_nonneg _)
    _ = 2 * Real.sqrt (L : ℝ) * (1 - τ ^ 2) ^ (((L : ℝ) - 1) / 2) := by ring

/-! ## Maximum of `n` Independent Standard Gaussians -/

lemma stdGauss_all_le_eq (n : ℕ) (t : ℝ) :
    ((stdGauss n) {z : Fin n → ℝ | ∀ l : Fin n, z l ≤ t}).toReal = (1 - gaussTail t) ^ n := by
  have hpi : {z : Fin n → ℝ | ∀ l : Fin n, z l ≤ t} = Set.univ.pi (fun _ : Fin n => Set.Iic t) := by
    ext z
    simp only [Set.mem_ofPred_eq, Set.mem_pi, Set.mem_univ, Set.mem_Iic, forall_true_left]
  rw [hpi, stdGauss, Measure.pi_pi, Finset.prod_const, Finset.card_fin,
    ENNReal.toReal_pow, gaussianReal_Iic_eq_one_sub_Ici]

lemma stdGauss_all_lt_eq (n : ℕ) (t : ℝ) :
    ((stdGauss n) {z : Fin n → ℝ | ∀ l : Fin n, z l < t}).toReal = (1 - gaussTail t) ^ n := by
  have hpi : {z : Fin n → ℝ | ∀ l : Fin n, z l < t} = Set.univ.pi (fun _ : Fin n => Set.Iio t) := by
    ext z
    simp only [Set.mem_ofPred_eq, Set.mem_pi, Set.mem_univ, Set.mem_Iio, forall_true_left]
  rw [hpi, stdGauss, Measure.pi_pi, Finset.prod_const, Finset.card_fin,
    gaussianReal_Iio_eq_Iic, ENNReal.toReal_pow, gaussianReal_Iic_eq_one_sub_Ici]

lemma stdGauss_all_le_le_exp (n : ℕ) (t : ℝ) :
    ((stdGauss n) {z : Fin n → ℝ | ∀ l : Fin n, z l ≤ t}).toReal ≤
      Real.exp (-(n : ℝ) * gaussTail t) := by
  rw [stdGauss_all_le_eq]
  have hnn : 0 ≤ 1 - gaussTail t := sub_nonneg.mpr (gaussTail_le_one t)
  have h1 : 1 - gaussTail t ≤ Real.exp (-gaussTail t) := by
    simpa [sub_eq_add_neg, add_comm] using Real.add_one_le_exp (-gaussTail t)
  calc (1 - gaussTail t) ^ n
      ≤ (Real.exp (-gaussTail t)) ^ n := pow_le_pow_left₀ hnn h1 n
    _ = Real.exp ((n : ℝ) * (-gaussTail t)) := (Real.exp_nat_mul _ n).symm
    _ = Real.exp (-(n : ℝ) * gaussTail t) := by ring_nf

lemma stdGauss_all_lt_le_exp (n : ℕ) (t : ℝ) :
    ((stdGauss n) {z : Fin n → ℝ | ∀ l : Fin n, z l < t}).toReal ≤
      Real.exp (-(n : ℝ) * gaussTail t) := by
  rw [stdGauss_all_lt_eq, ← stdGauss_all_le_eq]
  exact stdGauss_all_le_le_exp n t

lemma stdGauss_exists_gt_le (n : ℕ) (t : ℝ) :
    ((stdGauss n) {z : Fin n → ℝ | ∃ l : Fin n, t < z l}).toReal ≤ (n : ℝ) * gaussTail t := by
  have hunion : {z : Fin n → ℝ | ∃ l : Fin n, t < z l} =
      ⋃ l ∈ (Finset.univ : Finset (Fin n)), {z : Fin n → ℝ | t < z l} := by
    ext z
    simp
  rw [hunion]
  have hmu := measure_biUnion_finset_le (μ := stdGauss n) (Finset.univ : Finset (Fin n))
    (fun l => {z : Fin n → ℝ | t < z l})
  have hto := ENNReal.toReal_mono (ENNReal.sum_ne_top.mpr fun _ _ => measure_ne_top _ _) hmu
  rw [ENNReal.toReal_sum (fun _ _ => measure_ne_top _ _)] at hto
  refine le_trans hto ?_
  have hterm : ∀ l : Fin n, ((stdGauss n) {z : Fin n → ℝ | t < z l}).toReal = gaussTail t := by
    intro l
    have hpre : {z : Fin n → ℝ | t < z l} = Function.eval l ⁻¹' Set.Ioi t := rfl
    rw [hpre, ← Measure.map_apply (measurable_pi_apply l) measurableSet_Ioi,
      stdGauss, (measurePreserving_eval (fun _ : Fin n => gaussianReal 0 1) l).map_eq,
      gaussTail_eq_Ioi]
  simp_rw [hterm]
  simp

end ErrorProbConvexity
