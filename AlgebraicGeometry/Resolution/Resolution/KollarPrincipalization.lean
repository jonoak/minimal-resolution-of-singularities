import Mathlib
import AlgebraicGeometry.Resolution.Blowup.BlowupProper
import AlgebraicGeometry.Resolution.Blowup.NoetherianBlowup
import AlgebraicGeometry.Resolution.Charts.BlowupSubscheme
import AlgebraicGeometry.Resolution.Coordinates.AffineSpaceCoordinates
import AlgebraicGeometry.Resolution.Descent.ChartLocality
import AlgebraicGeometry.Resolution.Descent.EmbeddedAlgorithm
import AlgebraicGeometry.Resolution.Descent.GluingExistence
import AlgebraicGeometry.Resolution.Descent.SmoothChartBaseChange
import AlgebraicGeometry.Resolution.Isolation.ChartInputs
import AlgebraicGeometry.Resolution.Isolation.ChartIsolationStep
import AlgebraicGeometry.Resolution.Isolation.Step
import AlgebraicGeometry.Resolution.Isolation.VanishingConcrete
import AlgebraicGeometry.Resolution.Isolation.VanishingInput
import AlgebraicGeometry.Resolution.Principalization.ClosedEmbedding.ClosedEmbeddingCodim
import AlgebraicGeometry.Resolution.Principalization.DimRecursion
import AlgebraicGeometry.Resolution.Principalization.DivisorReduction.DivisorRedCorrect
import AlgebraicGeometry.Resolution.Principalization.KollarAlgorithm
import AlgebraicGeometry.Resolution.Principalization.KollarRulesCorrect
import AlgebraicGeometry.Resolution.Principalization.PrincAssembly
import AlgebraicGeometry.Resolution.Principalization.PrincipalizationSpec
import AlgebraicGeometry.Resolution.Principalization.RadicalCenter
import AlgebraicGeometry.Resolution.Resolution.AffineCase
import AlgebraicGeometry.Resolution.Resolution.AffineEmbedding
import AlgebraicGeometry.Resolution.Resolution.AffineSpaceInputs
import AlgebraicGeometry.Resolution.Resolution.ChartBlowup
import AlgebraicGeometry.Resolution.Resolution.ChartExtract
import AlgebraicGeometry.Resolution.Resolution.Extract
import AlgebraicGeometry.Resolution.Resolution.ExtractBlowup
import AlgebraicGeometry.Resolution.Resolution.StrongResolution

universe u

open CategoryTheory AlgebraicGeometry

noncomputable section

namespace Hironaka

theorem kollarRules_correct :
    (kollarRules blowupRestrictsToClosedSubscheme.{u}).Correct :=
  correct_kollarRules blowupRestrictsToClosedSubscheme

noncomputable abbrev kollarPrincipalization : PrincAlg.{u} :=
  kollarPrincipalizationOf blowupRestrictsToClosedSubscheme radicalCenterProp.{u}

theorem extractionIsolates_of_chartIsolation (A : PrincAlg.{u}) (h : ChartIsolation.{u} A) :
    ExtractionIsolates.{u} A affineEmbedsInAffineSpace
      resolution_lemma35 affineSpaceIsSmooth := by
  intro k _ _ Y pY _ _ _ _ i hi
  exact h k Y pY
    (affineSpaceChart affineEmbedsInAffineSpace resolution_lemma35
      affineSpaceIsSmooth k Y pY) i hi

theorem chartIsolationInputs_kollarPrincipalization :
    Isolation.ChartIsolationInputs Isolation.vanishingRule.{u} kollarPrincipalization.{u} := by
  have h : Isolation.reducedVanishing.{u} = Isolation.vanishingRule.{u} := by
    funext X T
    rw [Isolation.vanishingRule_apply]
    rfl
  have h2 := Isolation.chartIsolationInputs_reducedVanishing kollarPrincipalization.{u}
  rwa [h] at h2

theorem chartIsolation_kollarPrincipalization :
    ChartIsolation.{u} kollarPrincipalization.{u} :=
  Isolation.chartIsolation_kollarPrincipalizationOf Isolation.vanishingGeomInput.{u}
    blowupRestrictsToClosedSubscheme.{u} kollarRules_correct radicalCenterProp.{u}
    chartIsolationInputs_kollarPrincipalization.{u}

theorem chartExtractionWorks_kollarPrincipalization :
    ChartExtractionWorks kollarPrincipalization.{u} :=
  chartExtractionWorks_of_chartIsolation kollarPrincipalization.{u}
    chartIsolation_kollarPrincipalization

theorem extractionWorks_kollarPrincipalization :
    ExtractionWorks kollarPrincipalization.{u} affineEmbedsInAffineSpace
      resolution_lemma35 affineSpaceIsSmooth :=
  extractionWorks_of_extractionIsolates kollarPrincipalization.{u} affineEmbedsInAffineSpace
    resolution_lemma35 affineSpaceIsSmooth
    (extractionIsolates_of_chartIsolation kollarPrincipalization.{u}
      chartIsolation_kollarPrincipalization)
    (extractAmbientNoetherian kollarPrincipalization.{u} affineEmbedsInAffineSpace
      resolution_lemma35 affineSpaceIsSmooth)
    blowupRestrictsToClosedSubscheme

theorem isPrincAlg_kollarPrincipalization : IsPrincAlg kollarPrincipalization.{u} :=
  isPrincAlg_kollarPrincipalizationOf blowupRestrictsToClosedSubscheme kollarRules_correct
    radicalCenterProp
    (closedEmbeddingCompat (kollarRules blowupRestrictsToClosedSubscheme) kollarRules_correct)

noncomputable def kollarAffineRule : AffineRule.{u} :=
  extractedAffineRule kollarPrincipalization.{u} affineEmbedsInAffineSpace
    resolution_lemma35 affineSpaceIsSmooth extractionWorks_kollarPrincipalization

end Hironaka
