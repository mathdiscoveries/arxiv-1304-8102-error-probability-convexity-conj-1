# Refutation of Conjecture 1 on Convexity of Error Rates of Capacity-Achieving Codes (Lean 4)

> **Disclosure:** Generated and checked by AI systems. No human mathematician has yet refereed the proof.

Pure-kernel Lean 4 (`v4.35.0` + Mathlib `v4.35.0`) formalization of the two
counterexample constructions refuting Conjecture 1 of Sergey Loyka, Victoria
Kostina, and Francois Gagnon (*On Convexity of Error Rates in Digital
Communications*, `arXiv:1304.8102v1`, Section IV, pp. 21–22).

## Scope and Verified Claims

This package formalizes all **6 of 6** compared declarations (all 6 marked
`is_main: true` in `ErrorProbConvexity/fidelity.json` as compared target claims;
grouped in prose as 3 main theorems and 3 supporting lemmas) declared in `Challenge.lean`, exported in
`Solution.lean`, and listed in `comparator.json` (138 explicitly listed public
theorems and lemmas checked in `ErrorProbConvexity/Verify.lean` — 6 compared
and 132 supporting, excluding `Sanity.lean` and unqueried internal helpers —
with zero `sorry` outside `Challenge.lean`, zero `native_decide`, and standard
Lean 4 axioms `propext`, `Classical.choice`, `Quot.sound` only):

1. `ErrorProbConvexity.convexOn_snr_rescaling_iff`: Positive linear rescaling
   `γ = N s` preserves convexity between `[N, ∞)` and `[1, ∞)` for every `N > 0`.
2. `ErrorProbConvexity.serOf_antitoneOn_Ioi`: Radial nesting of strict ML
   Voronoi regions makes every individual symbol error probability `serOf C i`
   non-increasing on `(0, ∞)`.
3. `ErrorProbConvexity.antitoneOn_of_convexOn_bddAbove`: Every bounded-above
   convex function on `[a, ∞)` is non-increasing on `[a, ∞)`.
4. `ErrorProbConvexity.spherical_capacity_code_exists`: Non-axiomatic random
   coding + expurgation proof of existence of capacity-achieving equal-energy
   spherical codes in `ℝ^L` (`2^k` codewords, `k = ⌊L/2 - L^{7/8}⌋`) with
   maximal symbol error at most `exp(-√L / 32)` uniformly for all `s ≥ 1`.
5. `ErrorProbConvexity.refutation_avg_ser_and_ber_convexity`: Construction 1 —
   existence of a sequence of binary-labeled equal-energy codes (`2^(B n)`
   codewords) with `N n → ∞`, `B n > 0`, rate approaching `awgnCapacity 1 = 1/2`,
   and `avgSER(1), avgBER(1) → 0`, such that neither `avgSER` nor `avgBER` is
   convex on `[1, ∞)` for any `n`.
6. `ErrorProbConvexity.refutation_max_error_pep_convexity`: Construction 2 —
   existence of a sequence of equal-energy codes of binary cardinality
   `2^(B n)` with `N n → ∞`, rate approaching `awgnCapacity 1 = 1/2`, and
   maximal SER vanishing uniformly on `[1, ∞)`, together with distinct message
   pairs `i₀ n ≠ j₀ n` whose decoded-pair PEP (eq. (7)) strictly increases from
   `s = 1` to `s = 16/9` and fails convexity on `[1, ∞)`.

### Proof Account

- **Construction 1 (`ErrorProbConvexity/Construction1.lean`):** The compared
  theorem quantifies existentially over equal-energy binary-labeled codes
  without asserting a product decomposition or specific test points. In the
  proof, the witnessing family is constructed as Cartesian-product codes
  combining capacity-approaching spherical codes (`SphericalCode.lean`) with an
  auxiliary constellation in dimension `D = m² + 1`, and nonconvexity on
  `[1, ∞)` is established via midpoint violations at `s ∈ {1, 3, 5}`.
- **Construction 2 (`ErrorProbConvexity/Construction2.lean`):** The compared
  theorem quantifies existentially over equal-energy binary-cardinality codes
  without asserting a product decomposition. In the proof, the witnessing
  family is constructed as Cartesian-product codes combining spherical codes
  with an auxiliary constellation in dimension `D = m + 2`, yielding the strict
  decoded-pair PEP increase from `s = 1` to `s = 16/9` and hence nonconvexity
  via `antitoneOn_of_convexOn_bddAbove`.

## Layout

- `ErrorProbConvexity/Defs.lean`: Core channel, code, Voronoi, PEP/SER/BER,
  rescaling, and capacity definitions (byte-identical to `Challenge.lean`).
- `ErrorProbConvexity/GaussianTools.lean`: Convexity/nesting lemmas, Mills-ratio
  upper and lower tail bounds, 1D Gaussian projection law, tie-hyperplane
  nullity, universal ML union bound, chi-squared MGF/tail, Householder
  orthogonal invariance, spherical-cap Chernoff bound, and Gaussian maxima.
- `ErrorProbConvexity/SphericalCode.lean`: Random-coding and expurgation proof
  of `spherical_capacity_code_exists`.
- `ErrorProbConvexity/ProductDecoding.lean`: Separable ML Voronoi decoding,
  exact product PEP factorization, average SER bounds, computable binary
  labelings, Hamming-sum identity, and exact weighted-average product BER.
- `ErrorProbConvexity/Construction1.lean`: Auxiliary constellation `D = m² + 1`
  and proof of `refutation_avg_ser_and_ber_convexity`.
- `ErrorProbConvexity/Construction2.lean`: Auxiliary constellation `D = m + 2`
  and proof of `refutation_max_error_pep_convexity`.
- `ErrorProbConvexity/Verify.lean`: `#print axioms` audit for 138 explicitly
  listed public theorems and lemmas (6 compared, 132 supporting; excluding
  `Sanity.lean` and unqueried internal helpers).
- `ErrorProbConvexity/Sanity.lean`: 42 public sanity theorems (2
  hypothesis-satisfiability witnesses and 1 binder-inhabitation witness for the
  3 parametrized lemmas, 3 existential conclusion-instantiation checks for the
  3 closed existential theorems marked inapplicable for binder-witness coverage
  in `receipt.json`, 16 affirmative evaluations, 14 negative definition tests,
  3 hypothesis-removal counterexamples, and 3 model checks (tie exclusion,
  one-word code rate, and zero-energy rejection)).
- `Challenge.lean`, `Solution.lean`, `comparator.json`: Palomar submission files.

## Prior Work and Antecedents

- Sergey Loyka, Victoria Kostina, and Francois Gagnon, *On Convexity of Error
  Rates in Digital Communications*, `arXiv:1304.8102v1` (eqs. (3)–(9), Section IV,
  Theorem 9 eq. (34), and Conjecture 1, pp. 21–22), *IEEE Trans. Inf. Theory*
  59(10):6501–6516, Oct. 2013, `doi:10.1109/TIT.2013.2267772`.
- Sergey Loyka, Francois Gagnon, and Victoria Kostina, *Error Rates of
  Capacity-Achieving Codes Are Convex*, `arXiv:1004.2683v1` (Section V earlier
  statement of the conjecture and Theorems 3–4), *Proc. IEEE Int. Symp. Inf.
  Theory (ISIT)*, pp. 325–329, June 2010, `doi:10.1109/ISIT.2010.5513337`.
- Sergey Loyka, Victoria Kostina, and Francois Gagnon, *Error Rates of the
  Maximum-Likelihood Detector for Arbitrary Constellations: Convex/Concave
  Behavior and Applications*, `arXiv:0911.3921v1` (Theorems 1–4 and Footnote 7
  distinguishing decoded-pair PEP), *IEEE Trans. Inf. Theory* 56(4):1948–1960,
  Apr. 2010, `doi:10.1109/TIT.2010.2040965`.
- Adithya Rajan and Cihan Tepedelenlioğlu, *A Representation for the Symbol
  Error Rate Using Completely Monotone Functions*, `arXiv:1206.3189v2` (Theorem
  1, Corollaries 1–2), *IEEE Trans. Inf. Theory* 59(6):3922–3931, June 2013,
  `doi:10.1109/TIT.2013.2243801`.
- Antoine Ehrhard, *Symétrisation dans l'espace de Gauss*, *Math. Scand.*
  53(2):281–301, Dec. 1983, `doi:10.7146/math.scand.a-12035` (Théorèmes 3.2–3.3,
  pp. 294–295; cited in the companion paper's unformalized Remark 7 for
  maximal-error SER convexity on `[s₀, ∞)` whenever `max_i P_{ei}(s₀) ≤ 1/2`,
  and hence eventually for code families with vanishing maximal SER at design SNR).
- Berkan Dulek, *Comments on “A Representation for the Symbol Error Rate Using
  Completely Monotone Functions”*, *IEEE Trans. Inf. Theory* 60(2):1367–1370
  (2014), `doi:10.1109/TIT.2013.2290712`. Proposition 1 corrects the support
  limit in the Laplace representation to one eighth of the squared minimum
  separation.
- Berkan Dulek, *Universal Bounds on the Derivatives of the Symbol Error Rate
  for Arbitrary Constellations*, *IEEE Trans. Signal Process.* 62(5):1070–1077
  (2014), `doi:10.1109/TSP.2013.2296273`. Example 2.1 gives a sufficient
  condition for SER convexity in terms of the minimum boundary distance.
- Berkan Dulek, Sinan Gezici, and Orhan Arikan, *Convexity Properties of
  Detection Probability Under Additive Gaussian Noise: Optimal Signaling and
  Jamming Strategies*, *IEEE Trans. Signal Process.* 61(13):3303–3310 (2013),
  `doi:10.1109/TSP.2013.2259820`. Proposition 1 concerns a Neyman–Pearson
  detector at a fixed false-alarm level.
- Minoh Jeong, Alex Dytso, Martina Cardone, "Gradient of Error Probability of $M$-ary Hypothesis Testing Problems Under Multivariate Gaussian Noise" ([doi:10.1109/lsp.2020.3031487](https://doi.org/10.1109/lsp.2020.3031487)).

## Caveats

- Construction 1 uses vanishing average error to refute average SER and BER
  convexity; Construction 2 uses vanishing maximal error to refute decoded-pair
  PEP convexity (eq. (7)) and makes no claim of maximal-error SER or BER
  failure.
- Theorem 9 and its separate sufficient minimum-distance condition (eq. (34))
  in Loyka, Kostina, and Gagnon remain unaffected.
- Generated and checked by AI systems. No human mathematician has yet refereed
  the proof.

Note: Checksums printed in the paper or companion dossier identify the audited source files as of that document's build. `READER_CHECKSUMS.json` maps each shipped file whose bytes differ from those digests to the copy supplied here: `reader_sha256` is the digest of the shipped file in this repository, `source_sha256` is the pre-export source digest before reader-copy edits, and `dossier_sha256` records the pre-edit dossier digest for Lean files whose comments changed after the dossier was built while their Lean code stayed identical. Verification receipts and fidelity manifests (`receipt.json`, `fidelity.json`) are reissued on recertification and do not carry `dossier_sha256` entries in `READER_CHECKSUMS.json` (and appear there only when reader-copy sanitization modifies them), so their digests can differ from the printed ones.
