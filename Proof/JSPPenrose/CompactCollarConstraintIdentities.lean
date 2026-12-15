import JSPPenrose.ProfileConstraintDensities
import JSPPenrose.ProductCollarConstraintExpressions
import JSPPenrose.ProductCollarTangentialConstraint

/-!
The intrinsic scalar constraints of the actual compact collar. At every
interior point, its energy and full momentum norm are expressed in the
fixed reference surface metric and the prescribed smooth native fields.
-/

set_option backward.isDefEq.respectTransparency false

namespace JSPPenrose.ProductCollar

noncomputable section

open Bundle Filter Manifold Set
open scoped BigOperators ContDiff Manifold Topology

variable {M S : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [IsManifold (𝓡∂ 3) ∞ M] [TopologicalSpace S] [ChartedSpace SurfacePoint S]
  [IsManifold (𝓡 2) ∞ S]
  {left right : ℝ} [Fact (left < right)]

local instance compactCollarConstraintIdentitiesInstance0 : ChartedSpace (EuclideanHalfSpace 3) (S × Set.Icc left right) := compactHalfSpaceAtlas
local instance compactCollarConstraintIdentitiesInstance1 : IsManifold (𝓡∂ 3) ∞ (S × Set.Icc left right) := compactHalfSpace_isManifold

theorem compact_intrinsic_constraint_identities [CompactSpace S]
    (surface : EmbeddedSurface M S) (data : SmoothInitialData M)
    (lapse factor coefficient : S × ℝ → ℝ) (normalCorrection amplitude : ℝ → ℝ)
    (field : SurfaceVectorField S)
    (hlapse : ContMDiff model 𝓘(ℝ, ℝ) ∞ lapse)
    (hfactor : ContMDiff model 𝓘(ℝ, ℝ) ∞ factor)
    (hcoefficient : ContMDiff model 𝓘(ℝ, ℝ) ∞ coefficient)
    (hnormal : ContDiff ℝ ∞ normalCorrection) (hamplitude : ContDiff ℝ ∞ amplitude)
    (hfield : ContMDiff (𝓡 2) (𝓡 2).tangent ∞
      (fun point => TotalSpace.mk' SurfacePoint point (field point)))
    (hpositive : ∀ point, 0 < lapse point)
    (hevolution : ∀ point : S × ℝ,
      deriv (fun time => factor (point.1, time)) point.2 = -lapse point * coefficient point)
    (center : S) {coordinate : SpatialPoint}
    (hcoordinate : BoundaryModel.projection coordinate ∈ (chartAt SurfacePoint center).target)
    (hleft : left < coordinate 0) (hright : coordinate 0 < right) :
    let fullField := fun point : S × ℝ => amplitude point.2 • field point.1
    let hfullField := separatedField_joint_smooth amplitude field hamplitude hfield
    let hnormalField := hnormal.comp_contMDiff (contMDiff_snd :
      ContMDiff model 𝓘(ℝ, ℝ) ∞ (@Prod.snd S ℝ))
    let actual := compactInitialData (left := left) (right := right) surface data lapse factor coefficient
      (fun point => normalCorrection point.2) fullField hlapse hfactor hcoefficient hnormalField hfullField
      (fun point => (hpositive point).ne')
    let chart := interiorChart (left := left) (right := right) center
    let point := coordinatePoint center coordinate
    let normalValue := normalConstraintExpression surface data lapse factor coefficient normalCorrection fullField point
    let nullValue := nullConstraintExpression surface data lapse factor fullField point
    let tangentVector := tangentialConstraintVector surface data lapse coefficient field amplitude point
    actual.intrinsicEnergyDensity (chart.chart.symm coordinate) = nullValue - normalValue ∧
      actual.momentumCovector (chart.chart.symm coordinate)
          (chart.inverseDifferential coordinate (CollarCoordinates.unitNormal (scalarCoordinates center lapse) coordinate)) =
        normalValue ∧
      actual.intrinsicMomentumNormSq (chart.chart.symm coordinate) =
        normalValue ^ 2 + Real.exp (-(2 * factor point)) *
          surface.inducedMetric data point.1 tangentVector tangentVector := by
  let fullField := fun point : S × ℝ => amplitude point.2 • field point.1
  have hfullField : ContMDiff model (𝓡 2).tangent ∞
      (fun point : S × ℝ => TotalSpace.mk' SurfacePoint point.1 (fullField point)) :=
    separatedField_joint_smooth amplitude field hamplitude hfield
  have hnormalField : ContMDiff model 𝓘(ℝ, ℝ) ∞ (fun point : S × ℝ => normalCorrection point.2) :=
    hnormal.comp_contMDiff contMDiff_snd
  let actual := compactInitialData (left := left) (right := right) surface data lapse factor coefficient
    (fun point => normalCorrection point.2) fullField hlapse hfactor hcoefficient hnormalField hfullField
    (fun point => (hpositive point).ne')
  let chart := interiorChart (left := left) (right := right) center
  let point := coordinatePoint center coordinate
  let metric := CollarCoordinates.blockMetric (scalarCoordinates center lapse)
    (leafMetricCoordinates surface data center factor)
  let tensor := CollarCoordinates.collarTensor (scalarCoordinates center lapse) (scalarCoordinates center coefficient)
    (CollarCoordinates.timeFunction normalCorrection) (mixedCoordinates surface data center fullField)
    (leafMetricCoordinates surface data center factor)
  let normalValue := normalConstraintExpression surface data lapse factor coefficient normalCorrection fullField point
  let nullValue := nullConstraintExpression surface data lapse factor fullField point
  let tangentVector := tangentialConstraintVector surface data lapse coefficient field amplitude point
  have hdensities := compact_constraint_densities surface data lapse factor coefficient
    (fun point => normalCorrection point.2) fullField hlapse hfactor hcoefficient hnormalField hfullField
    (fun point => (hpositive point).ne') center hcoordinate hleft hright
  have henergy : actual.intrinsicEnergyDensity (chart.chart.symm coordinate) =
      energyDensity metric tensor coordinate := hdensities.2.1
  have hmomentum (vector : SpatialPoint) :
      actual.momentumCovector (chart.chart.symm coordinate) (chart.inverseDifferential coordinate vector) =
        ∑ index, momentumDensity metric tensor coordinate index * vector index :=
    hdensities.2.2.1 vector
  have hnorm : actual.intrinsicMomentumNormSq (chart.chart.symm coordinate) =
      momentumNormSq metric tensor coordinate := hdensities.2.2.2.1
  have hnormalIdentity : (∑ index, momentumDensity metric tensor coordinate index *
      CollarCoordinates.unitNormal (scalarCoordinates center lapse) coordinate index) = normalValue :=
    coordinate_normalConstraint_eq_expression surface data lapse factor coefficient normalCorrection fullField
      hlapse hfactor hcoefficient hnormal hfullField hpositive hevolution center hcoordinate
  have hnull : energyDensity metric tensor coordinate +
      (∑ index, momentumDensity metric tensor coordinate index *
        CollarCoordinates.unitNormal (scalarCoordinates center lapse) coordinate index) = nullValue :=
    coordinate_nullConstraint_eq_expression surface data lapse factor coefficient normalCorrection fullField
      hlapse hfactor hcoefficient hnormal hfullField hpositive hevolution center hcoordinate
  have htangent (index : Fin 2) : momentumDensity metric tensor coordinate index.succ =
      surface.surfaceVectorCovector data center
        (fun other => tangentialConstraintVector surface data lapse coefficient field amplitude (other, coordinate 0))
        (BoundaryModel.projection coordinate) index :=
    coordinate_tangentialConstraint_eq_covector surface data lapse factor coefficient normalCorrection amplitude field
      hlapse hfactor hcoefficient hnormal hamplitude hfield hpositive hevolution center hcoordinate index
  have hsplit := coordinate_momentumNormSq_eq_split surface data center lapse factor tensor
    (fun other => tangentialConstraintVector surface data lapse coefficient field amplitude (other, coordinate 0))
    hcoordinate (hpositive point).ne' htangent
  refine ⟨?_, ?_, ?_⟩
  · rw [henergy]
    linarith only [hnormalIdentity, hnull]
  · exact (hmomentum _).trans hnormalIdentity
  · rw [hnorm, hsplit, hnormalIdentity]
    rfl

end

end JSPPenrose.ProductCollar
