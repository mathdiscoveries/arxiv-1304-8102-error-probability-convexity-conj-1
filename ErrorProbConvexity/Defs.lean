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
# Core Definitions for AWGN Error-Probability Convexity Refutation

Single source of truth for the real `N`-dimensional additive white Gaussian noise
(AWGN) channel with equal-energy codewords of squared norm `N`, standard Gaussian
noise `Z / √s` at per-use SNR `s > 0`, strict minimum-distance (maximum-likelihood)
Voronoi regions, decoded-pair pairwise error probability (PEP, eq. (7) of Loyka,
Kostina, and Gagnon), individual and average symbol error rates (SER), average bit
error rate (BER) under a binary labeling, unit-energy SNR rescaling `γ = N s`, and
real AWGN capacity `C(s) = (1/2) log₂(1 + s)`. The 14 definitions used in the
compared statements are shared verbatim with `Challenge.lean`; `dot` is a proof helper.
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

end ErrorProbConvexity
