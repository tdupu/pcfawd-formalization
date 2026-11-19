/-
Copyright (c) 2026 Taylor Dupuy, Thomas Tucker, Zhuoran Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Taylor Dupuy, Thomas Tucker, Zhuoran Wang
-/
module

public import Pcf.Examples.PaperP.PinchedPresentation
public import Pcf.Examples.PaperP.PinchedDegreeReverseLex

/-!
# Critical-pair identities for the pinched-ring presentation

For graded lexicographic order with variables `a > b > c > d`, the
leading monomials of the first four relations in `PinchedPresentation.rel`
are `ad`, `b³`, `ab²`, and `a²b`. The first six identities below are
their S-polynomial reductions, written without a monomial-order dependency.
The remaining identities use the degree reverse lexicographic (`dp`)
leading monomial `bc` for the first relation. These are algebraic
certificates toward the Singular computation. The `dp` order and leading
terms of all five relations are proved in adjacent modules. All ten
`dp` pairs also have degree-bounded reductions. The Buchberger descent
and the manuscript's Gröbner-basis claim are proved in
`PinchedGroebnerDescent`.
-/

@[expose] public section

namespace Pcf.Examples.PaperP.PinchedGroebnerPairs

open MvPolynomial
open Pcf.Examples.PaperP.PinchedPresentation

universe u

variable (k : Type u) [Field k]

noncomputable abbrev a : MvPolynomial (Fin 4) k := X 0
noncomputable abbrev b : MvPolynomial (Fin 4) k := X 1
noncomputable abbrev c : MvPolynomial (Fin 4) k := X 2
noncomputable abbrev d : MvPolynomial (Fin 4) k := X 3

/-- Reduction identity for the pair `(K₀, K₁)`. -/
theorem pair_01 :
    -(b k) ^ 3 * rel k 0 - (a k * d k) * rel k 1 =
      (-8 * (b k) ^ 2 + 16 * b k - (d k) ^ 2) * rel k 0 +
      (-(b k * c k) + 4 * c k - d k) * rel k 1 := by
  simp [a, b, c, d, rel]
  ring

/-- Reduction identity for the pair `(K₀, K₂)`. -/
theorem pair_02 :
    -(b k) ^ 2 * rel k 0 - d k * rel k 2 =
      (-4 * b k) * rel k 0 - c k * rel k 1 := by
  simp [b, c, d, rel]
  ring

/-- Reduction identity for the pair `(K₀, K₃)`. -/
theorem pair_03 :
    -(a k * b k) * rel k 0 - d k * rel k 3 =
      (-b k) * rel k 0 - c k * rel k 2 := by
  simp [a, b, c, d, rel]
  ring

/-- Reduction identity for the pair `(K₁, K₂)`. -/
theorem pair_12 :
    a k * rel k 1 - b k * rel k 2 =
      d k * rel k 0 + rel k 1 - 4 * rel k 2 := by
  simp [a, b, d, rel]
  ring

/-- Reduction identity for the pair `(K₁, K₃)`. -/
theorem pair_13 :
    (a k) ^ 2 * rel k 1 - (b k) ^ 2 * rel k 3 =
      (a k * d k + b k * c k + 4 * c k - d k) * rel k 0 +
      (2 * a k - 1) * rel k 1 + (8 - 8 * a k) * rel k 2 -
      16 * rel k 3 := by
  simp [a, b, c, d, rel]
  ring

/-- Reduction identity for the pair `(K₂, K₃)`. -/
theorem pair_23 :
    a k * rel k 2 - b k * rel k 3 =
      c k * rel k 0 + rel k 2 - 4 * rel k 3 := by
  simp [a, b, c, rel]
  ring

/-! The three critical pairs involving `K₀` change under Singular's
degree reverse lexicographic order. The other three pairs among
`K₀, …, K₃` have the same identities as above. -/

/-- `dp` reduction identity for `(K₀, K₁)`. -/
theorem dp_pair_01 :
    (b k) ^ 2 * rel k 0 - c k * rel k 1 =
      4 * b k * rel k 0 - d k * rel k 2 := by
  simp [b, c, d, rel]
  ring

/-- `dp` reduction identity for `(K₀, K₂)`. -/
theorem dp_pair_02 :
    (a k * b k) * rel k 0 - c k * rel k 2 =
      b k * rel k 0 - d k * rel k 3 := by
  simp [a, b, c, d, rel]
  ring

/-- `dp` reduction identity for `(K₀, K₃)`, using the fifth relation. -/
theorem dp_pair_03 :
    (a k) ^ 2 * rel k 0 - c k * rel k 3 =
      (2 * a k - 1) * rel k 0 - rel k 4 := by
  simp [a, c, rel]
  ring

/-- `dp` reduction identity for `(K₀, K₄)`. -/
theorem dp_pair_04 :
    ((a k) ^ 3 * d k) * rel k 0 - (b k * c k) * rel k 4 =
      (-4 * (a k) ^ 2 * c k + 3 * (a k) ^ 2 * d k + 8 * a k * c k -
        3 * a k * d k + (c k) ^ 3 - 4 * c k + d k) * rel k 0 +
      (-(a k * d k) - 4 * c k + d k) * rel k 4 := by
  simp [a, b, c, d, rel]
  ring

/-- `dp` reduction identity for `(K₁, K₄)`. -/
theorem dp_pair_14 :
    ((a k) ^ 3 * d k) * rel k 1 - (b k) ^ 3 * rel k 4 =
      (-4 * (a k) ^ 2 * (b k) ^ 2 - 16 * (a k) ^ 2 * b k +
        (a k) ^ 2 * (d k) ^ 2 - 64 * (a k) ^ 2 +
        8 * a k * (b k) ^ 2 + a k * b k * c k * d k +
        32 * a k * b k + 8 * a k * c k * d k -
        2 * a k * (d k) ^ 2 + 128 * a k +
        (b k) ^ 2 * (c k) ^ 2 - 4 * (b k) ^ 2 +
        4 * b k * (c k) ^ 2 - b k * c k * d k - 16 * b k +
        16 * (c k) ^ 2 - 8 * c k * d k + (d k) ^ 2 - 64) * rel k 0 +
      (3 * (a k) ^ 2 * d k - 3 * a k * d k + d k) * rel k 1 +
      (-12 * (a k) ^ 2 * d k + 24 * a k * d k - 12 * d k) * rel k 2 +
      (-48 * a k * d k + 48 * d k) * rel k 3 - 64 * rel k 4 := by
  simp [a, b, c, d, rel]
  ring

/-- `dp` reduction identity for `(K₂, K₄)`. -/
theorem dp_pair_24 :
    ((a k) ^ 2 * d k) * rel k 2 - (b k) ^ 2 * rel k 4 =
      (-4 * (a k) ^ 2 * b k - 16 * (a k) ^ 2 + 8 * a k * b k +
        a k * c k * d k + 32 * a k + b k * (c k) ^ 2 -
        4 * b k + 4 * (c k) ^ 2 - c k * d k - 16) * rel k 0 +
      (2 * a k * d k - d k) * rel k 2 +
      (-8 * a k * d k + 8 * d k) * rel k 3 - 16 * rel k 4 := by
  simp [a, b, c, d, rel]
  ring

/-- `dp` reduction identity for `(K₃, K₄)`. -/
theorem dp_pair_34 :
    (a k * d k) * rel k 3 - b k * rel k 4 =
      (-4 * (a k) ^ 2 + 8 * a k + (c k) ^ 2 - 4) * rel k 0 +
      d k * rel k 3 - 4 * rel k 4 := by
  simp [a, b, c, d, rel]
  ring

#print axioms pair_01
#print axioms pair_13
#print axioms dp_pair_03
#print axioms dp_pair_24
#print axioms dp_pair_14

end Pcf.Examples.PaperP.PinchedGroebnerPairs
