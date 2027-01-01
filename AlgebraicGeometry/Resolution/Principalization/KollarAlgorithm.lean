import Mathlib
import AlgebraicGeometry.Resolution.Blowup.BlowupProperties
import AlgebraicGeometry.Resolution.Blowup.NoetherianBlowup
import AlgebraicGeometry.Resolution.Principalization.DimRecursion
import AlgebraicGeometry.Resolution.Principalization.DivisorReduction.DivisorRedStep
import AlgebraicGeometry.Resolution.Principalization.MarkedOrderReduction.OrderReduction
import AlgebraicGeometry.Resolution.Principalization.OrderReduction.MaxContactBody
import AlgebraicGeometry.Resolution.Principalization.PrincAssembly
import AlgebraicGeometry.Resolution.Principalization.PrincipalizationSpec
import AlgebraicGeometry.Resolution.Principalization.Seq.AmbientTower
import AlgebraicGeometry.Resolution.Principalization.Seq.IsoInvariant

universe u

open CategoryTheory AlgebraicGeometry

noncomputable section

namespace Hironaka

theorem blowupOfNoetherianIsNoetherian : BlowupOfNoetherianIsNoetherian.{u} := by
  repeat intro _
  rename_i h
  exact isNoetherian_of_isBlowup h

def kollarRules (hres : BlowupRestrictsToClosedSubscheme.{u}) : AlgorithmRules.{u} where
  divisorRed := fun T alg j =>
    DivisorRedStep.step hres blowupOfNoetherianIsNoetherian T alg j
  maxOrderRed := fun T rc => orderRedAlg isoInvariance T rc
  orderRed := fun T rc => MaxContactBody.body isoInvariance T rc

def kollarPrincipalizationOf (hres : BlowupRestrictsToClosedSubscheme.{u})
    (hrad : RadicalCenterProp.{u}) : PrincAlg.{u} :=
  (kollarRules hres).principalization hrad

theorem isPrincAlg_kollarPrincipalizationOf (hres : BlowupRestrictsToClosedSubscheme.{u})
    (hB : (kollarRules hres).Correct) (hrad : RadicalCenterProp.{u})
    (hemb : PrincipalizationDef1.{u} (kollarRules hres)) :
    IsPrincAlg (kollarPrincipalizationOf hres hrad) :=
  AlgorithmRules.isPrincAlg_principalization (kollarRules hres) hB hrad hemb

end Hironaka

end
