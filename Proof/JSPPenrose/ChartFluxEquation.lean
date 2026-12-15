import JSPPenrose.UniformC1GradientHolder
import JSPPenrose.WeakEnergyMorrey

/-! A bounded classical first derivative and the weak divergence equation on an open chart ball. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1300000
namespace JSPPenrose.CompactFlatHessian
open MeasureTheory Metric Filter Set
open EllipticPdes.Sobolev EllipticPdes.Regularity JSPPenrose.NonlinearEvans
open scoped Topology ContDiff RealInnerProductSpace ENNReal NNReal Matrix.Norms.Elementwise

structure ChartFluxEquation (p : SpatialPoint) (R ell mb sp S P : ℝ)
    (u : SpatialPoint → ℝ) (J : SpatialPoint → SpatialPoint → SpatialPoint) where
  graph : H1amb (ball p R)
  sobolev : graph ∈ W12 (ball p R)
  regular : ContDiffOn ℝ 1 u (ball p R)
  value : u =ᵐ[volume.restrict (ball p R)] graph 0
  slope : ∀ x ∈ ball p R, ‖gradient u x‖ ≤ P
  measurable : Measurable (Function.uncurry J)
  coercive : ∀ x ∈ closedBall p R, ∀ v w, ell * ‖v-w‖^2 ≤ inner ℝ (J x v - J x w) (v-w)
  lipschitz : ∀ x ∈ closedBall p R, ∀ v w, ‖J x v - J x w‖ ≤ mb * ‖v-w‖
  spatial : ∀ x ∈ closedBall p R, ∀ y ∈ closedBall p R, ∀ v,
    ‖J x v - J y v‖ ≤ sp * ‖x-y‖ * ‖v‖
  flux : Lp SpatialPoint 2 (volume.restrict (ball p R))
  realizes : flux =ᵐ[volume.restrict (ball p R)] fun x =>
    J x (vectorOfClasses (fun i => graph i.succ) x)
  source : SpatialPoint → ℝ
  measurable_source : Measurable source
  load : ∀ x, |source x| ≤ S
  equation : ∀ test : SpatialPoint → ℝ, IsTestFn (ball p R) test →
    (∫ x in ball p R, inner ℝ (flux x) (gradient test x)) = ∫ x in ball p R, source x * test x

def shiftSlope (u : SpatialPoint → ℝ) (i : SpatialIndex) (t : ℝ) (x : SpatialPoint) :=
  t⁻¹ • (gradient u (x + hshift i t) - gradient u x)

variable {p : SpatialPoint} {R ell mb sp S P : ℝ}
    {u : SpatialPoint → ℝ} {J : SpatialPoint → SpatialPoint → SpatialPoint}

theorem ChartFluxEquation.gradient_ae (E : ChartFluxEquation p R ell mb sp S P u J) :
    vectorOfClasses (fun i => E.graph i.succ) =ᵐ[volume.restrict (ball p R)] gradient u := by
  have partials := ManifoldMixedGraph.coordinate_partials_eq_of_mem_W12 isOpen_ball E.graph E.sobolev
    u E.regular E.value.symm
  filter_upwards [vectorOfClasses_ae (fun i => E.graph i.succ), ae_all_iff.mpr partials]
    with x hv hp
  rw [hv]
  ext i
  exact (hp i).trans (gradient_coordinate_apply u x i).symm

theorem ChartFluxEquation.slope_holder (hr : 0 < R) (hl : 0 < ell) (hm : ell ≤ mb)
    (hs : 0 ≤ sp) (hf : 0 ≤ S) (hg : 0 ≤ P) :
    ∃ a > (0:ℝ), ∃ C ≥ (0:ℝ), ∀ u J, ChartFluxEquation p R ell mb sp S P u J →
      ∀ i : SpatialIndex, ∀ x ∈ ball p (R/4), ∀ y ∈ ball p (R/4),
        |partialD i u y - partialD i u x| ≤ C * dist y x ^ a := by
  obtain ⟨a,ha,C,hC,h⟩ := exists_uniform_C1_gradient_holder p R ell mb sp S P
    hr hl (hl.le.trans hm) hm hs hf hg
  refine ⟨a,ha,C,hC,?_⟩
  intro u J E
  exact h E.graph E.sobolev u E.regular E.value E.slope J E.measurable E.coercive E.lipschitz
    E.spatial E.flux E.realizes E.source E.measurable_source E.load E.equation

end JSPPenrose.CompactFlatHessian
