import JSPPenrose.DriftStateIdentification

/-! Recover each individual principal coefficient by testing the canonical coordinate identity with an affine prescribed field. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000
namespace JSPPenrose.FixedProfileJet.PreparedHolderProblem
open Bundle Set Filter MeasureTheory Manifold Metric OuterAtlas ManifoldMixedGraph IntrinsicH1
open ChartComparison ProfileHomotopy EllipticPdes.Sobolev
open scoped Topology Manifold ContDiff RealInnerProductSpace NNReal ENNReal
variable {M : Type*} [TopologicalSpace M] [T2Space M]
  [ChartedSpace (EuclideanHalfSpace 3) M] [IsManifold (𝓡∂ 3) ∞ M] {data : SmoothInitialData M}
local instance PrincipalStateIdentificationMeas : MeasurableSpace M := borel M
local instance PrincipalStateIdentificationBorel : BorelSpace M := ⟨rfl⟩
variable (A : PreparedHolderProblem data)

open IntrinsicFixedProfileSecondMap

omit [T2Space M] in
theorem affine_prescription_partial (e : SmoothCoordinateChart M) (b : ℝ)
    {x : SpatialPoint} (hx : x ∈ e.chart.target) (j i : SpatialIndex) :
    partialD i ((fun p => b + (e.chart p j - x j)) ∘ e.chart.symm) x =
      if i = j then 1 else 0 := by
  have h : ((fun p => b + (e.chart p j - x j)) ∘ e.chart.symm) =ᶠ[𝓝 x]
      fun y : SpatialPoint => b + (y j - x j) := by
    filter_upwards [e.chart.open_target.mem_nhds hx] with y hy
    rw [Function.comp_apply,e.chart.right_inv hy]
  let L := EuclideanSpace.proj (𝕜 := ℝ) j
  have d : HasFDerivAt (fun y : SpatialPoint => b + (y j - x j)) L x :=
    (L.hasFDerivAt.sub_const (x j)).const_add b
  rw [partialD,h.fderiv_eq,d.fderiv]
  change (EuclideanSpace.single i (1:ℝ) : SpatialPoint) j = _
  simp [EuclideanSpace.single, PiLp.single_apply,eq_comm]

theorem weighted_principal_as_state (e : SmoothCoordinateChart M) (d : SmoothInitialData M)
    (Z F : M → ℝ) (scale : ℝ) (hs : 0 < scale) {x : SpatialPoint} (hx : x ∈ e.chart.target)
    (hF : MDifferentiableAt (𝓡∂ 3) 𝓘(ℝ,ℝ) F (e.chart.symm x)) :
    e.weightedPrincipal d (principalTensor d Z F scale hs)
        (IntrinsicFixedProfileSecondMap.conformalWeight d Z F scale hs) x =
      (secondFluxStateMaps e d scale hs
        (fieldFluxState (F ∘ e.chart.symm) (Z ∘ e.chart.symm) x)).1 := by
  ext j k
  let b := Z (e.chart.symm x)
  let z : M → ℝ := fun p => b + (e.chart p j - x j)
  let f := F ∘ e.chart.symm
  let v := z ∘ e.chart.symm
  let P := secondFluxStateMaps e d scale hs (fieldFluxState f v x)
  have hp (i : SpatialIndex) : partialD i v x = if i = j then 1 else 0 :=
    affine_prescription_partial e b hx j i
  have hz : z (e.chart.symm x) = Z (e.chart.symm x) := by
    simp only [z,b,e.chart.right_inv hx,sub_self,add_zero]
  have c := (canonical_coordinate_flux_eq e d scale 1 hs f v (e.tensorInCoordinates d) x hx k).symm.trans
    (e.canonical_flux_eq_original_weighted_fields d z F scale 1 hs hx hF k)
  have dr := (second_flux_state_matches e d scale 1 hs f v x k).2.symm.trans
    (weighted_drift_as_state e d z F scale 1 hs hx hF k).symm
  rw [dr] at c
  have scalar := add_right_cancel c
  have hscalar : chartScalarFlux e d scale hs v f k x = P.1 j k := by
    rw [chartScalarFlux]
    have hp' (i : SpatialIndex) : partialDerivative i v x = if i = j then 1 else 0 := hp i
    rw [show P.1 j k = _ from (second_flux_state_matches e d scale 1 hs f v x k).1 j]
    simp only [hp',mul_ite,mul_one,mul_zero,Finset.sum_ite_eq',Finset.mem_univ,ite_true]
    ring
  have scalar' : P.1 j k = e.weightedPrincipal d (principalTensor d z F scale hs)
      (IntrinsicFixedProfileSecondMap.conformalWeight d z F scale hs) x j k := by
    rw [← hscalar,scalar]
    change (∑ i, _ * partialD i v x) = _
    simp [hp]
  have s : fieldFluxState f v x = fieldFluxState f (Z ∘ e.chart.symm) x := by
    simp only [fieldFluxState,v,Function.comp_apply,hz]
  dsimp only [P] at scalar'
  rw [s] at scalar'
  rw [scalar']
  simp only [SmoothCoordinateChart.weightedPrincipal,principalTensor,
    IntrinsicFixedProfileSecondMap.conformalWeight,IntrinsicFixedProfileSecondMap.correction,
    IntrinsicFixedProfileSecondMap.denominator,IntrinsicFixedProfileSecondMap.height,hz]

end JSPPenrose.FixedProfileJet.PreparedHolderProblem
