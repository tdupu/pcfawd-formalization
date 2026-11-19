/-
Copyright (c) 2026 Taylor Dupuy, Thomas Tucker, Zhuoran Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Taylor Dupuy, Thomas Tucker, Zhuoran Wang
-/
module

public import Pcf.PaperP.SixLoci
public import Pcf.PaperCharZero.SupportingAffineNormalization

/-!
# The explicit normalization in the six-loci example is the canonical one
-/

@[expose] public section

universe u

open AlgebraicGeometry CategoryTheory

namespace Pcf.PaperP.SixLoci

variable (k : Type u) [Field k] [CharZero k]

section Canonical

set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 1000000

local instance : IsIntegralClosure (Norm k) (Base k) (FractionRing (Norm k)) :=
  norm_isIntegralClosure k

/-- The explicit affine normalization of the six-loci example identifies with
the canonical normalization. -/
noncomputable def normalizationIso :
    Spec (.of (Norm k)) ≅ Palomar.normalization (Spec (.of (Base k))) := by
  let e : Norm k ≃ₐ[Base k] integralClosure (Base k) (FractionRing (Norm k)) :=
    IsIntegralClosure.equiv (Base k) (Norm k) (FractionRing (Norm k))
      (integralClosure (Base k) (FractionRing (Norm k)))
  exact Scheme.Spec.mapIso (RingEquiv.toCommRingCatIso e.toRingEquiv).symm.op ≪≫
    PaperCharZero.affineNormalizationIso (.of (Base k)) (FractionRing (Norm k))

set_option backward.isDefEq.respectTransparency false in
theorem normalizationIso_comm :
    (normalizationIso k).hom ≫ Palomar.normalizationMap (Spec (.of (Base k))) =
      nuMap k := by
  simp only [normalizationIso, Iso.trans_hom, Category.assoc,
    PaperCharZero.affineNormalizationIso_hom_normalizationMap]
  change Spec.map _ ≫ Spec.map _ = _
  rw [← Spec.map_comp]
  congr 1
  apply CommRingCat.hom_ext
  apply RingHom.ext
  intro r
  exact (IsIntegralClosure.equiv (Base k) (Norm k) (FractionRing (Norm k))
    (integralClosure (Base k) (FractionRing (Norm k)))).symm.commutes r

end Canonical

end Pcf.PaperP.SixLoci
