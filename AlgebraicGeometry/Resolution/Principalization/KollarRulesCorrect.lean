import Mathlib
import AlgebraicGeometry.Resolution.Blowup.BlowupProperties
import AlgebraicGeometry.Resolution.Principalization.DimRecursion
import AlgebraicGeometry.Resolution.Principalization.DivisorReduction.DivisorRedAssembly
import AlgebraicGeometry.Resolution.Principalization.DivisorReduction.DivisorRedCorrect
import AlgebraicGeometry.Resolution.Principalization.KollarAlgorithm
import AlgebraicGeometry.Resolution.Principalization.MarkedOrderReduction.GeomInputs
import AlgebraicGeometry.Resolution.Principalization.MarkedOrderReduction.MarkedOrderEndResults
import AlgebraicGeometry.Resolution.Principalization.MarkedOrderReduction.MaxOrderRedCorrect
import AlgebraicGeometry.Resolution.Principalization.OrderReduction.OrderRedBodyAssembly
import AlgebraicGeometry.Resolution.Principalization.Seq.IsoInvariant
import AlgebraicGeometry.Resolution.Principalization.Seq.MarkedTriple

universe u

open CategoryTheory AlgebraicGeometry

namespace Hironaka

theorem correct_kollarRules_of_inputs
    (hres : BlowupRestrictsToClosedSubscheme.{u})
    (hdiv : DivisorRedStep.DivisorRedInputs hres)
    (hG : GeomInputs.{u}) :
    (kollarRules hres).Correct where
  divisorSpec := isDivisorRedSpec_divisorFamily_kollarRules hres hdiv
  divisorShift := isDivisorShiftSpec_divisorFamily_kollarRules hres hdiv
  maxOrderSpec := fun n A L hspec =>
    MaxOrderRed.isMaxOrderRedSpec_kollarRules hG hres n A L hspec
  orderSpec := OrderRedBody.isOrderRedSpec_kollar_of_inputs hres

theorem correct_kollarRules
    (hres : BlowupRestrictsToClosedSubscheme.{u}) :
    (kollarRules hres).Correct :=
  correct_kollarRules_of_inputs hres
    (divisorRedInputs_kollarRules hres)
    geomInputs_complete.{u}

end Hironaka
