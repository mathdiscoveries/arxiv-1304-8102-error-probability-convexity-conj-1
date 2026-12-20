/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import ErrorProbConvexity.Defs
public import ErrorProbConvexity.GaussianTools
public import ErrorProbConvexity.SphericalCode
public import ErrorProbConvexity.ProductDecoding
public import ErrorProbConvexity.Construction1
public import ErrorProbConvexity.Construction2

/-!
# Palomar Solution: Refutation of Conjecture 1 on Convexity of Error Rates of Capacity-Achieving Codes

Exports all six compared theorems declared in `Challenge.lean` via `ErrorProbConvexity`:
1. `ErrorProbConvexity.convexOn_snr_rescaling_iff`
2. `ErrorProbConvexity.serOf_antitoneOn_Ioi`
3. `ErrorProbConvexity.antitoneOn_of_convexOn_bddAbove`
4. `ErrorProbConvexity.spherical_capacity_code_exists`
5. `ErrorProbConvexity.refutation_avg_ser_and_ber_convexity`
6. `ErrorProbConvexity.refutation_max_error_pep_convexity`
-/
