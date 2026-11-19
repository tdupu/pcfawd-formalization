/-
Copyright (c) 2026 Taylor Dupuy, Thomas Tucker, Zhuoran Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Taylor Dupuy, Thomas Tucker, Zhuoran Wang
-/
module

public import Pcf.Examples.PaperP.MonodromyLossGlobalSeparablePCF
public import Pcf.Bounding.AllSubvarietyCharZeroSeparable
public import Pcf.Bounding.NormalSchemePCFComparison
public import Pcf.Bounding.NormalDeltaNonEtalePCF

/-!
# A finite étale endomorphism of a normal characteristic-zero variety is PCF

This is the generic implication used in `paper-p.tex`,
`ex:periodic-curve-no-divisor`, line 1136. It does not construct the
multiplication-by-two morphism on an abelian variety or prove that morphism
finite étale; those are separate geometric obligations.
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory TopologicalSpace

namespace Pcf.PaperP

universe u

/-- A finite étale endomorphism has empty weighted critical locus, hence is
normalized PCF in the manuscript's sense. The normality assumption identifies
the normalized dynamics with the actual map. -/
theorem isSeparableNormalizedPCF_of_etale_charZero
    (k : Type u) [Field k] [CharZero k]
    {X : Scheme.{u}} [IsIntegral X] [IsNormalScheme X]
    [IsLocallyNoetherian X] [NoetherianSpace X]
    (s : X ⟶ Spec (.of k)) [LocallyOfFiniteType s]
    (f : X ⟶ X) [IsFinite f] [IsDominant f] [Etale f] :
    IsSeparableNormalizedPCF k s f := by
  have hsep : IsGenericallySeparable f :=
    isGenericallySeparable_of_charZero_field k s f
  rw [normalScheme_isSeparableNormalizedPCF_iff k s f]
  exact ⟨hsep, (isNormalNonEtalePCF_iff_deltaPCF f hsep).mpr
    (Pcf.Examples.PaperP.MonodromyLossGlobal.deltaDynamics_isPCF_of_etale f)⟩

end Pcf.PaperP
