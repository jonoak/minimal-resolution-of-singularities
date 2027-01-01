import Mathlib
import AlgebraicGeometry.Resolution.Blowup.BlowupIsoOffCenter
import AlgebraicGeometry.Resolution.Blowup.BlowupProperties
import AlgebraicGeometry.Resolution.Blowup.Transforms
import AlgebraicGeometry.Resolution.Derivations.IdealSheafOrder
import AlgebraicGeometry.Resolution.Derivations.OrderComap
import AlgebraicGeometry.Resolution.MaximalContact.Tuning
import AlgebraicGeometry.Resolution.Principalization.MarkedOrderReduction.ResidualOrderBound
import AlgebraicGeometry.Resolution.Principalization.Monomial.MonomialKey
import AlgebraicGeometry.Resolution.Principalization.OrderReduction.CoSupportStep
import AlgebraicGeometry.Resolution.Principalization.OrderReduction.MaxContactBody
import AlgebraicGeometry.Resolution.Principalization.Seq.MarkedTriple
import AlgebraicGeometry.Resolution.Statement

universe u

open CategoryTheory AlgebraicGeometry TopologicalSpace

namespace Hironaka

theorem monomial_orderAt_comap_of_notMem_exceptional
    (T : MarkedTriple.{u}) (_hT : T.Valid) (Z : T.scheme.IdealSheafData)
    (X' : Scheme.{u}) (π : X' ⟶ T.scheme) (hπ : IsBlowup π Z)
    (x' : X') (hx' : x' ∉ (exceptionalIdeal π Z).support)
    (A : T.scheme.IdealSheafData) :
    orderAt (A.comap π) x' = orderAt A (π.base x') := by
  have hx : π.base x' ∉ Z.support := by
    intro hc
    apply hx'
    rw [exceptionalIdeal_eq]
    exact Scheme.IdealSheafData.mem_support_comap.mpr hc
  have : IsIso (π.stalkMap x') := isIso_stalkMap_of_isBlowup π Z hπ x' hx
  exact orderAt_comap_of_isIso_stalkMap π A x'

end Hironaka
