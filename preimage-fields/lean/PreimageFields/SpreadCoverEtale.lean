/-
Copyright (c) 2026 Taylor Dupuy, Thomas Tucker, Zhuoran Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Taylor Dupuy, Thomas Tucker, Zhuoran Wang
-/
module

public import Pcf.Bounding.CriticalLoci
public import Pcf.Bounding.AllCodimBlowupIsoOffCentre

/-!
# `φ| : φ⁻¹(U) → U` is étale

* `etale_morphismRestrict` — a morphism locally of finite type to a locally noetherian scheme
  that is formally étale at every point of `φ⁻¹(U)` restricts to an étale `φ⁻¹(U) → U`.
-/

@[expose] public section

universe u

open CategoryTheory AlgebraicGeometry

namespace PreimageFields

/-- **`φ| : φ⁻¹(U) → U` is étale** when `φ` is formally étale at every point of `φ⁻¹(U)` (and
locally of finite type, `Y` locally noetherian). -/
theorem etale_morphismRestrict {X Y : Scheme.{u}} (φ : X ⟶ Y) [IsLocallyNoetherian Y]
    [LocallyOfFiniteType φ] (U : Y.Opens)
    (hét : ∀ y : X, φ y ∈ U → (φ.stalkMap y).hom.FormallyEtale) :
    Etale (φ ∣_ U) := by
  have : LocallyOfFinitePresentation (φ ∣_ U) := inferInstance
  have hQ : RingHom.StableUnderCompositionWithLocalizationAwaySource RingHom.Etale :=
    (RingHom.Etale.stableUnderComposition.stableUnderCompositionWithLocalizationAway
      (fun R S _ _ _ r _ ↦ by
        change (algebraMap R S).Etale
        rw [RingHom.etale_algebraMap]
        exact Algebra.Etale.of_isLocalizationAway r)).left
  rw [HasRingHomProperty.iff_exists_appLE (P := @Etale) hQ]
  intro x
  have hx : ((φ ∣_ U).stalkMap x).hom.FormallyEtale := by
    rw [Pcf.formallyEtale_stalkMap_iff_of_square (φ ∣_ U) (φ ⁻¹ᵁ U).ι U.ι φ
      (morphismRestrict_ι φ U) x (ConcreteCategory.bijective_of_isIso _)
      (ConcreteCategory.bijective_of_isIso _)]
    exact hét _ x.2
  obtain ⟨U', hU', V, hV, hVU, hxV, he⟩ := Pcf.exists_etale_of_formallyEtale_stalk _ x hx
  exact ⟨⟨U', hU'⟩, ⟨V, hV⟩, hxV, hVU, he⟩

end PreimageFields
