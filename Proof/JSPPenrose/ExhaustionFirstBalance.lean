import JSPPenrose.ExhaustionMovingFlux
import JSPPenrose.ExhaustionProfileGraph

/-! The first equation holds in weak form on smaller balls of each normal jet chart. -/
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


variable {P}

theorem LocalLimit.first_balance (G : P.LocalLimit) (c : SmoothCoordinateChart M)
    {r R : ℝ} (hr : r < R) (ht : closedBall (0:SpatialPoint) R ⊆ c.chart.target)
    (hf : JetConvergence (fun n => (G.u n).F ∘ c.chart.symm) (G.F ∘ c.chart.symm) R)
    (hz : JetConvergence (fun n => (G.u n).Z ∘ c.chart.symm) (G.Z ∘ c.chart.symm) R) :
    let g := G.F ∘ c.chart.symm
    let w := G.Z ∘ c.chart.symm
    ∀ φ : SpatialPoint → ℝ, IsTestFn (ball 0 r) φ →
      (∫ y in ball (0:SpatialPoint) r, inner ℝ (P.flux c g w y) (_root_.gradient φ y)) =
        ∫ y in ball (0:SpatialPoint) r, P.force c g w y * φ y := by
  intro g w φ test
  let K := closedBall (0:SpatialPoint) r
  let U := ball (0:SpatialPoint) r
  let f := fun n => (G.u n).F ∘ c.chart.symm
  let z := fun n => (G.u n).Z ∘ c.chart.symm
  let a := fun n y => inner ℝ (P.flux c (f n) (z n) y) (_root_.gradient φ y)
  let b := fun n y => P.force c (f n) (z n) y * φ y
  have hk : K ⊆ ball 0 R := closedBall_subset_ball hr
  have sub : K ⊆ c.chart.target := (hk.trans ball_subset_closedBall).trans ht
  have hU : U ⊆ K := ball_subset_closedBall
  have hc : IsCompact K := isCompact_closedBall _ _
  obtain ⟨fl,fo⟩ := P.moving_flux c sub hk hf hz
  have inside := G.inside (hc.image_of_continuousOn (c.chart.continuousOn_symm.mono sub))
  have dφ : Continuous (_root_.gradient φ) :=
    (InnerProductSpace.toDual ℝ SpatialPoint).symm.continuous.comp (test.1.continuous_fderiv (by simp))
  have ev : ∀ᶠ n in atTop, ContinuousOn (a n) U ∧ ContinuousOn (b n) U ∧
      (∫ x in U, a n x) = ∫ x in U, b n x := by
    filter_upwards [inside] with n hn
    obtain ⟨h₁,h₂,eq⟩ := P.flux_balance (G.u n) c isOpen_ball (hU.trans sub)
      (fun _ hy => hn (mem_image_of_mem _ (hU hy)))
    exact ⟨h₁.continuousOn.inner dφ.continuousOn,h₂.mul test.1.continuous.continuousOn,eq φ test⟩
  have m₁ : MovingLimit K a (fun y => inner ℝ (P.flux c g w y) (_root_.gradient φ y)) :=
    fun ψ hψ y hy x hx lim => (fl ψ hψ y hy x hx lim).inner ((dφ.tendsto x).comp lim)
  have m₂ : MovingLimit K b (fun y => P.force c g w y * φ y) :=
    fun ψ hψ y hy x hx lim => (fo ψ hψ y hy x hx lim).mul ((test.1.continuous.tendsto x).comp lim)
  exact tendsto_nhds_unique
    ((m₁.integral hc isOpen_ball.measurableSet hU (ev.mono fun _ h => h.1)).congr'
      (ev.mono fun _ h => h.2.2))
    (m₂.integral hc isOpen_ball.measurableSet hU (ev.mono fun _ h => h.2.1))

end JSPPenrose.FixedProfileJet.ExhaustionData
