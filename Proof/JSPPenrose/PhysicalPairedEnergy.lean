import JSPPenrose.PhysicalIntrinsicEnds

/-! Exchange of the two coordinate charts makes the metric components, hence their ADM energies, identical on the common end. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
namespace JSPPenrose.FixedProfileJet.ExhaustionData
open MeasureTheory Metric Filter Set
open EllipticPdes.Sobolev EllipticPdes.Regularity JSPPenrose.NonlinearEvans
open scoped Topology ContDiff RealInnerProductSpace ENNReal NNReal Matrix.Norms.Elementwise

open Bundle Manifold CoupledWarp ProfileHomotopy SmoothCoordinateChart
open scoped Manifold

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [IsManifold (𝓡∂ 3) ∞ M] {data : SmoothInitialData M}

open OuterAtlas ManifoldMixedGraph FixedAxisFreezing ChartComparison
variable [T2Space M]
variable (P : ExhaustionData data)

open CompactFlatHessian IntrinsicFixedProfileSecondMap PreparedHolderProblem


variable {J : SheetReflection data} {c b : SmoothCoordinateChart M}

omit [T2Space M] in
theorem tangent_cast_inner {p q : M} (hp : p = q) (v w : SpatialTangent q) :
    data.metric.inner p (tangentSpaceCast (𝓡∂ 3) q p v) (tangentSpaceCast (𝓡∂ 3) q p w) =
      data.metric.inner q v w := by
  subst p
  rfl

omit [T2Space M] in
theorem paired_end_metric (hj : J.Exchanges c b) {x : SpatialPoint} (hx : x ∈ c.chart.target) :
    b.metricInCoordinates data x = c.metricInCoordinates data x := by
  have hg : b.chart.symm =ᶠ[𝓝 x] (J.map ∘ c.chart.symm) := by
    filter_upwards [c.chart.open_target.mem_nhds hx] with y hy
    have hy' := c.chart.map_target hy
    have he := congrArg b.chart.symm (hj.2 _ hy')
    rw [b.chart.left_inv ((hj.1 _).mpr hy'),c.chart.right_inv hy] at he
    exact he.symm
  have hd := (c.inverse_smooth.contMDiffAt (c.chart.open_target.mem_nhds hx)).mdifferentiableAt
    (by simp)
  have hd' := J.smooth.mdifferentiable (by simp) (c.chart.symm x)
  ext i j
  unfold metricInCoordinates inverseDifferential
  rw [hg.mfderiv_eq,mfderiv_comp x hd' hd]
  simp only [ContinuousLinearMap.comp_apply]
  exact (tangent_cast_inner hg.eq_of_nhds _ _).trans (J.metric _ _ _)

omit [T2Space M] in
theorem paired_energy {a E : ℝ} (hj : J.Exchanges c b)
    (ha : 0 < a) (ht : ∀ x : SpatialPoint, a < ‖x‖ → x ∈ c.chart.target)
    (he : Tendsto (admEnergyFlux (c.metricInCoordinates data)) atTop (𝓝 E)) :
    Tendsto (admEnergyFlux (b.metricInCoordinates data)) atTop (𝓝 E) := by
  apply he.congr'
  filter_upwards [eventually_gt_atTop a] with r hr
  exact (admFluxes_eq_on_coordinate_tail (firstTensor:=0) (secondTensor:=0) a
    (fun x hx => (paired_end_metric hj (ht x hx)).symm) (fun _ _ => rfl) (ha.trans hr) hr).1

end JSPPenrose.FixedProfileJet.ExhaustionData
