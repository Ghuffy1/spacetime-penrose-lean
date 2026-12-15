import JSPPenrose.ExhaustionProfileGraph
import JSPPenrose.ExhaustionMovingFlux

/-! Restore the capillarity integral and transfer the scalar identity to the actual Sobolev graph. -/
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


omit [T2Space M] in
theorem graph_balance (c : SmoothCoordinateChart M)
    {r : ℝ} (ht : closedBall (0:SpatialPoint) r ⊆ c.chart.target)
    {f z : SpatialPoint → ℝ} (hf : ∀ y ∈ closedBall (0:SpatialPoint) r, ContDiffAt ℝ 1 f y)
    (hz : ∀ y ∈ closedBall (0:SpatialPoint) r, ContDiffAt ℝ 1 z y)
    (balance : ∀ φ : SpatialPoint → ℝ, IsTestFn (ball 0 r) φ →
      (∫ y in ball (0:SpatialPoint) r, inner ℝ (P.flux c f z y) (_root_.gradient φ y)) =
        ∫ y in ball (0:SpatialPoint) r, P.force c f z y * φ y)
    (v : H1amb (ball (0:SpatialPoint) r))
    (hv : (v 0 : SpatialPoint → ℝ) =ᵐ[volume.restrict (ball 0 r)] f)
    (hd : (vectorOfClasses (fun i => v i.succ) : SpatialPoint → SpatialPoint)
      =ᵐ[volume.restrict (ball 0 r)] _root_.gradient f) :
    ∀ φ : SpatialPoint → ℝ, IsTestFn (ball 0 r) φ →
      (∫ y in ball (0:SpatialPoint) r, inner ℝ
        (metricViscousProfileFlux P.n P.positive (frame data c) (density data c) z 0 y
          (vectorOfClasses (fun i => v i.succ) y)) (_root_.gradient φ y)) +
        P.τ * (∫ y in ball (0:SpatialPoint) r, density data c y * v 0 y * φ y) =
        ∫ y in ball (0:SpatialPoint) r, metricProfileSource P.n P.positive
          (frame data c) (density data c) z (forceTensor data c) (_root_.gradient z) y
          (vectorOfClasses (fun i => v i.succ) y) * φ y := by
  intro φ htφ
  let U := ball (0:SpatialPoint) r
  let K := closedBall (0:SpatialPoint) r
  have hc : IsCompact K := isCompact_closedBall _ _
  have val : ContinuousOn f K := fun y hy => (hf y hy).continuousAt.continuousWithinAt
  obtain ⟨hfr,den,hK⟩ := chart_coefficients data c ht
  have src : ContinuousOn (P.load c f z) K := by
    have grad (g : SpatialPoint → ℝ) (hg : ∀ y ∈ K, ContDiffAt ℝ 1 g y) :
        ContinuousOn (_root_.gradient g) K :=
      (InnerProductSpace.toDual ℝ SpatialPoint).symm.continuous.comp_continuousOn
        (fun y hy => ((hg y hy).continuousAt_fderiv one_ne_zero).continuousWithinAt)
    have value : ContinuousOn z K := fun y hy => (hz y hy).continuousAt.continuousWithinAt
    have a := metricProfileSource_continuous P.n P.positive (fun y : K => frame data c y) hfr.domRestrict
      (fun y : K => density data c y) (fun y : K => z y) den.domRestrict value.domRestrict
      (fun y : K => forceTensor data c y) hK.domRestrict
      (fun y : K => _root_.gradient z y) (grad z hz).domRestrict
    apply continuousOn_iff_continuous_domRestrict.mpr
    have h := a.comp (continuous_id.prodMk (grad f hf).domRestrict)
    simpa only [Set.domRestrict,Function.comp_def,load,metricProfileSource,profileTensorSource] using! h
  have hq : IntegrableOn (fun y => P.force c f z y * φ y) U volume :=
    (((src.sub ((continuousOn_const.mul den).mul val)).mul htφ.1.continuous.continuousOn).integrableOn_compact hc).mono_set ball_subset_closedBall
  have ha : IntegrableOn (fun y => density data c y * f y * φ y) U volume :=
    (((den.mul val).mul htφ.1.continuous.continuousOn).integrableOn_compact hc).mono_set
      ball_subset_closedBall
  have hh := balance φ htφ
  refine (congrArg₂ (· + ·) ((integral_congr_ae ?_).trans hh)
    (congrArg (P.τ * ·) (integral_congr_ae (g:=fun y => density data c y * f y * φ y) ?_))).trans ?_
  · filter_upwards [hd] with y hy
    rw [hy]
    rfl
  · filter_upwards [hv] with y hy
    rw [hy]
  rw [← integral_const_mul,← integral_add hq (ha.const_mul _)]
  apply integral_congr_ae
  filter_upwards [hd] with y hy
  rw [hy]
  change P.force c f z y * φ y + P.τ * (density data c y * f y * φ y) = P.load c f z y * φ y
  unfold force
  ring

end JSPPenrose.FixedProfileJet.ExhaustionData
