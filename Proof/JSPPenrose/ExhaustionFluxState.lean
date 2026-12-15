import JSPPenrose.ExhaustionBulkIntegral

/-! A continuous expression for the second flux involving only first derivatives. -/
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


def testFluxState (c : SmoothCoordinateChart M) (k : SpatialIndex)
    (u : SecondFluxState × (SpatialPoint →L[ℝ] ℝ)) : ℝ :=
  let a := secondFluxStateMaps c data P.n P.positive u.1
  (∑ i, a.1 i k * u.2 (spatialDirection i)) + max (1-(0:ℝ)) 0 * a.2 k

omit [T2Space M] in
theorem continuousAt_testFluxState (c : SmoothCoordinateChart M) (k : SpatialIndex)
    (u : SecondFluxState × (SpatialPoint →L[ℝ] ℝ)) (ht : u.1.1 ∈ c.chart.target) :
    ContinuousAt (P.testFluxState c k) u := by
  let q := fun v : SecondFluxState × (SpatialPoint →L[ℝ] ℝ) =>
    secondFluxStateMaps c data P.n P.positive v.1
  have h : ContinuousAt q u := (second_flux_state_smooth c data P.n P.positive u.1 ht).continuousAt.comp
    (continuous_fst.continuousAt (x := u))
  let w := fun i : SpatialIndex => fun v : SecondFluxState × (SpatialPoint →L[ℝ] ℝ) =>
    (q v).1 i k * v.2 (spatialDirection i)
  have a (i : SpatialIndex) : ContinuousAt (w i) u :=
    (continuousAt_pi.mp (continuousAt_pi.mp h.fst i) k).mul
      (continuous_snd.continuousAt.clm_apply continuousAt_const)
  have a' : ContinuousAt (fun v => ∑ i, w i v) u :=
    tendsto_finsetSum Finset.univ (fun i _ => (a i).tendsto)
  exact a'.add (continuousAt_const.mul (continuousAt_pi.mp h.snd k))

def chartFlux (c : SmoothCoordinateChart M) (F Z : M → ℝ) :=
  canonicalCoordinateFlux c data P.n 0 P.positive
    (F ∘ c.chart.symm) (Z ∘ c.chart.symm) (c.tensorInCoordinates data)

omit [T2Space M] in
theorem chartFlux_eq (c : SmoothCoordinateChart M) (F Z : M → ℝ) (k : SpatialIndex)
    {y : SpatialPoint} (hy : y ∈ c.chart.target) :
    P.chartFlux c F Z k y = P.testFluxState c k
      (fieldFluxState (F ∘ c.chart.symm) (Z ∘ c.chart.symm) y,fderiv ℝ (Z ∘ c.chart.symm) y) := by
  let f := F ∘ c.chart.symm
  let z := Z ∘ c.chart.symm
  unfold chartFlux testFluxState
  rw [canonical_coordinate_flux_eq c data P.n 0 P.positive f z (c.tensorInCoordinates data) y hy k]
  obtain ⟨hentry,hd⟩ := second_flux_state_matches c data P.n 0 P.positive f z y k
  symm
  apply congrArg₂ (·+·) _ hd
  unfold chartScalarFlux
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  change (secondFluxStateMaps c data P.n P.positive (fieldFluxState f z y)).1 i k *
    partialDerivative i z y = _
  rw [hentry]
  dsimp only [f,z]
  ring

omit [T2Space M] in
theorem continuous_chartFlux (c : SmoothCoordinateChart M) (F Z : M → ℝ) (k : SpatialIndex)
    {K : Set SpatialPoint} (ht : K ⊆ c.chart.target)
    (hf : ∀ x ∈ K, ContDiffAt ℝ 1 (F ∘ c.chart.symm) x)
    (hz : ∀ x ∈ K, ContDiffAt ℝ 1 (Z ∘ c.chart.symm) x) :
    ContinuousOn (P.chartFlux c F Z k) K := by
  let f := F ∘ c.chart.symm
  let z := Z ∘ c.chart.symm
  let s := fun y => (fieldFluxState f z y,fderiv ℝ z y)
  have h (x) (hx : x ∈ K) : ContinuousAt s x :=
    (continuousAt_id.prodMk ((hz _ hx).continuousAt.prodMk
      ((hf _ hx).continuousAt_fderiv (by simp)))).prodMk ((hz _ hx).continuousAt_fderiv (by simp))
  have a : ContinuousOn (P.testFluxState c k ∘ s) K := fun x hx =>
    ((P.continuousAt_testFluxState c k (s x) (ht hx)).comp (h _ hx)).continuousWithinAt
  exact a.congr fun x hx => P.chartFlux_eq c F Z k (ht hx)

end JSPPenrose.FixedProfileJet.ExhaustionData
