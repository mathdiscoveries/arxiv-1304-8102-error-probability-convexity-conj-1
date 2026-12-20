/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import Mathlib.Analysis.Convex.Function
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Real.Archimedean
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.Probability.Distributions.Gaussian.Real

/-!
# Palomar Challenge: Refutation of Conjecture 1 on Convexity of Error Rates of Capacity-Achieving Codes

Definitions verbatim as in `ErrorProbConvexity/Defs.lean`; six compared
theorems matched by `Solution.lean` via `comparator.json`:
1. `convexOn_snr_rescaling_iff`
2. `serOf_antitoneOn_Ioi`
3. `antitoneOn_of_convexOn_bddAbove`
4. `spherical_capacity_code_exists`
5. `refutation_avg_ser_and_ber_convexity`
6. `refutation_max_error_pep_convexity`
-/

@[expose] public section

namespace ErrorProbConvexity

open scoped BigOperators ENNReal NNReal
open MeasureTheory ProbabilityTheory

/-- Standard isotropic `N`-dimensional Gaussian distribution `𝓝(0, I_N)` on `Fin N → ℝ`. -/
noncomputable def stdGauss (N : ℕ) : Measure (Fin N → ℝ) :=
  Measure.pi (fun _ : Fin N => gaussianReal 0 1)

/-- Squared Euclidean norm `‖x‖₂² = ∑ i, (x i)²` on `Fin N → ℝ`. -/
def normSq {N : ℕ} (x : Fin N → ℝ) : ℝ :=
  ∑ i : Fin N, (x i) ^ 2

/-- Standard Euclidean inner product `⟨x, y⟩ = ∑ i, x i * y i` on `Fin N → ℝ`. -/
def dot {N : ℕ} (x y : Fin N → ℝ) : ℝ :=
  ∑ i : Fin N, x i * y i

/-- Squared Euclidean distance `‖x - y‖₂² = ∑ i, (x i - y i)²` on `Fin N → ℝ`. -/
def distSq {N : ℕ} (x y : Fin N → ℝ) : ℝ :=
  ∑ i : Fin N, (x i - y i) ^ 2

/-- Received channel output `x + z / √s` when codeword `x` is transmitted at per-use
SNR `s > 0` with standard Gaussian noise `z`. -/
noncomputable def scaleAdd {N : ℕ} (x z : Fin N → ℝ) (s : ℝ) : Fin N → ℝ :=
  fun i => x i + z i / Real.sqrt s

/-- An equal-energy code of blocklength `N` and cardinality `M`: `M` distinct
codewords in `ℝ^N`, each lying on the sphere of squared radius `N`. -/
structure EqualEnergyCode (N M : ℕ) where
  codeword : Fin M → (Fin N → ℝ)
  injective : Function.Injective codeword
  energy : ∀ i : Fin M, normSq (codeword i) = (N : ℝ)

/-- Strict minimum-distance (maximum-likelihood) Voronoi decision region of codeword `j`.
Since distinct codewords differ, tie hyperplanes have `stdGauss N`-measure zero for
every `s > 0`, so every ML tie-breaking rule yields identical error probabilities. -/
def mlVoronoi {N M : ℕ} (C : EqualEnergyCode N M) (j : Fin M) : Set (Fin N → ℝ) :=
  {y | ∀ k : Fin M, k ≠ j → distSq y (C.codeword j) < distSq y (C.codeword k)}

/-- Decoded-pair pairwise error probability `PEP(i → j; s)` (eq. (7) of Loyka, Kostina,
and Gagnon): probability under ML decoding over the entire constellation `C` that
message `j` is decoded when message `i` is transmitted at per-use SNR `s`. -/
noncomputable def pep {N M : ℕ} (C : EqualEnergyCode N M) (i j : Fin M) (s : ℝ) : ℝ :=
  ((stdGauss N) {z | scaleAdd (C.codeword i) z s ∈ mlVoronoi C j}).toReal

/-- Conditional symbol error probability `SER_i(s)` given codeword `i` is transmitted:
probability that the received vector falls outside `mlVoronoi C i`. -/
noncomputable def serOf {N M : ℕ} (C : EqualEnergyCode N M) (i : Fin M) (s : ℝ) : ℝ :=
  ((stdGauss N) {z | scaleAdd (C.codeword i) z s ∉ mlVoronoi C i}).toReal

/-- Average symbol error rate `SER(s) = (1 / M) ∑_i SER_i(s)` under uniform messages. -/
noncomputable def avgSER {N M : ℕ} (C : EqualEnergyCode N M) (s : ℝ) : ℝ :=
  (1 / (M : ℝ)) * ∑ i : Fin M, serOf C i s

/-- Hamming distance between two `B`-bit binary labels. -/
def hammingDist {B : ℕ} (a b : Fin B → Bool) : ℕ :=
  (Finset.univ.filter (fun t : Fin B => a t ≠ b t)).card

/-- Average bit error rate `BER(s)` under uniform messages and a binary labeling
`label : Fin M ≃ (Fin B → Bool)`: expected fraction of incorrect decoded bits. -/
noncomputable def avgBER {N M B : ℕ} (C : EqualEnergyCode N M)
    (label : Fin M ≃ (Fin B → Bool)) (s : ℝ) : ℝ :=
  (1 / ((M : ℝ) * (B : ℝ))) *
    ∑ i : Fin M, ∑ j : Fin M, (hammingDist (label i) (label j) : ℝ) * pep C i j s

/-- Error rate reparameterized in the source paper's unit-average-energy SNR
`γ = N s` (`s = γ / N`). -/
noncomputable def energyOneError (N : ℕ) (f : ℝ → ℝ) (γ : ℝ) : ℝ :=
  f (γ / (N : ℝ))

/-- Real AWGN channel capacity `C(s) = (1/2) log₂(1 + s)` in bits per channel use.
At unit per-use design SNR `s = 1`, `awgnCapacity 1 = 1/2`. -/
noncomputable def awgnCapacity (s : ℝ) : ℝ :=
  (1 / 2 : ℝ) * Real.log (1 + s) / Real.log 2

/-- Code rate `log₂(M) / N` in bits per channel use for `M` codewords in `ℝ^N`. -/
noncomputable def codeRate (N M : ℕ) : ℝ :=
  Real.log (M : ℝ) / ((N : ℝ) * Real.log 2)

/-- Positive linear rescaling `γ = N s` between unit-average-energy SNR and per-use SNR
preserves convexity at and above the design value `s = 1` (`γ = N`). -/
theorem convexOn_snr_rescaling_iff (N : ℕ) (hN : 0 < N) (f : ℝ → ℝ) :
    ConvexOn ℝ (Set.Ici (N : ℝ)) (energyOneError N f) ↔ ConvexOn ℝ (Set.Ici (1 : ℝ)) f := by
  sorry

/-- Radial nesting of ML Voronoi cells around each codeword: every individual conditional
symbol error probability `SER_i(s)` is non-increasing in `s > 0`. -/
theorem serOf_antitoneOn_Ioi {N M : ℕ} (C : EqualEnergyCode N M) (i : Fin M) :
    AntitoneOn (serOf C i) (Set.Ioi (0 : ℝ)) := by
  sorry

/-- Every convex function on `[a, ∞)` that is bounded above is non-increasing on `[a, ∞)`. -/
theorem antitoneOn_of_convexOn_bddAbove {f : ℝ → ℝ} {a B : ℝ}
    (hconv : ConvexOn ℝ (Set.Ici a) f) (hbdd : ∀ x ∈ Set.Ici a, f x ≤ B) :
    AntitoneOn f (Set.Ici a) := by
  sorry

/-- Existence of capacity-achieving equal-energy spherical codes in `ℝ^L` with
`2^k` codewords (`k = ⌊L/2 - L^{7/8}⌋`) and maximal symbol error at most
`exp(-√L / 32)` uniformly for all `s ≥ 1`. -/
theorem spherical_capacity_code_exists :
    ∃ L₀ : ℕ, ∀ L : ℕ, L₀ ≤ L →
      let k := Nat.floor ((L : ℝ) / 2 - (L : ℝ) ^ ((7 : ℝ) / 8))
      ∃ C : EqualEnergyCode L (2 ^ k),
        ∀ s : ℝ, 1 ≤ s → ∀ i : Fin (2 ^ k),
          serOf C i s ≤ Real.exp (-Real.sqrt (L : ℝ) / 32) := by
  sorry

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
  sorry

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
  sorry

end ErrorProbConvexity
