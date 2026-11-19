/-
Copyright (c) 2026 Taylor Dupuy, Thomas Tucker, Zhuoran Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Taylor Dupuy, Thomas Tucker, Zhuoran Wang
-/
module

public import Pcf.PaperP.AbelianClosedPointDecomposition
public import Mathlib.AlgebraicGeometry.ZariskisMainTheorem

/-!
# Properness reduces finite doubling to local quasi-finiteness

For the proper group scheme in `paper-p.tex`, Example
`ex:periodic-curve-no-divisor`, every endomorphism over the base is proper.
Consequently its multiplication-by-two map is finite precisely when it is
locally quasi-finite. The local quasi-finiteness and the construction of the
paper's abelian product remain geometric inputs.
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory MonoidalCategory MonObj

namespace Pcf.PaperP.AbelianProperDouble

set_option linter.style.haveILetI false

universe u

variable (k : Type u) [Field k]
variable (G : Over (Spec (.of k))) [GrpObj G] [IsProper G.hom]

omit [GrpObj G] in
/-- Every over-base endomorphism of a proper scheme is proper. -/
theorem isProper_overEndomorphism (f : G ⟶ G) : IsProper f.left := by
  haveI : IsProper (f.left ≫ G.hom) := by
    rw [Over.w f]
    infer_instance
  exact IsProper.of_comp f.left G.hom

/-- Doubling on a proper group scheme is proper. -/
theorem isProper_doubleMap : IsProper (AbelianDouble.doubleMap k G).left :=
  isProper_overEndomorphism k G (AbelianDouble.doubleMap k G)

/-- For a proper group scheme, the only remaining condition for finite
doubling is local quasi-finiteness of the actual doubling morphism. -/
theorem isFinite_doubleMap_iff_locallyQuasiFinite :
    IsFinite (AbelianDouble.doubleMap k G).left ↔
      LocallyQuasiFinite (AbelianDouble.doubleMap k G).left := by
  constructor
  · intro h
    letI : IsFinite (AbelianDouble.doubleMap k G).left := h
    infer_instance
  · intro h
    letI : LocallyQuasiFinite (AbelianDouble.doubleMap k G).left := h
    letI : IsProper (AbelianDouble.doubleMap k G).left := isProper_doubleMap k G
    exact IsFinite.of_isProper_of_locallyQuasiFinite _

variable [IsAlgClosed k] [IsCommMonObj G]

/-- Local quasi-finiteness of doubling on a proper group scheme makes every
rational `2^r`-torsion subgroup finite. -/
theorem finite_torsion_of_locallyQuasiFinite_double
    [LocallyQuasiFinite (AbelianDouble.doubleMap k G).left] (r : ℕ) :
    Finite (powMonoidHom
      (α := 𝟙_ (Over (Spec (.of k))) ⟶ G) (2 ^ r)).ker := by
  letI : IsFinite (AbelianDouble.doubleMap k G).left :=
    (isFinite_doubleMap_iff_locallyQuasiFinite k G).mpr inferInstance
  exact AbelianTorsionFinite.finite_torsion_of_finite_double k G r

/-- The underlying point-set decomposition of a periodic integral effective
divisor support follows from properness and local quasi-finiteness of doubling.
These hypotheses do not give the source's degree or stabilizer calculation. -/
theorem periodic_divisor_support_preimage_eq_iUnion
    [LocallyQuasiFinite (AbelianDouble.doubleMap k G).left]
    (r : ℕ) (P : Pcf.SchemeDivisorPoint G.left)
    (hP : (AbelianTranslationIterate.doubleIter k G r).left ''
        closure ({P.1} : Set G.left) = closure ({P.1} : Set G.left)) :
    (AbelianTranslationIterate.doubleIter k G r).left ⁻¹'
        closure ({P.1} : Set G.left) =
      ⋃ a : (powMonoidHom
        (α := 𝟙_ (Over (Spec (.of k))) ⟶ G) (2 ^ r)).ker,
        (AbelianTranslation.translate k G (a : _)).hom.left ''
          closure ({P.1} : Set G.left) := by
  letI : IsFinite (AbelianDouble.doubleMap k G).left :=
    (isFinite_doubleMap_iff_locallyQuasiFinite k G).mpr inferInstance
  exact AbelianClosedPointDecomposition.periodic_divisor_support_preimage_eq_iUnion
    k G r P hP

end Pcf.PaperP.AbelianProperDouble
