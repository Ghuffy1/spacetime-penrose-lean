module

public import JSPPenrose.ProfileChartUpperAgreement
public import JSPPenrose.C1HolderDirichletProfileC2

/-! Boundary regularity of the first scalar field with the original within-source term. -/

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2400000

namespace JSPPenrose.ManifoldMixedGraph.IntrinsicH1

noncomputable section

open Filter Manifold MeasureTheory Metric Set
open scoped NNReal BigOperators ContDiff Manifold Topology ENNReal RealInnerProductSpace Matrix.Norms.Elementwise
open EllipticPdes.Sobolev EllipticPdes.Embedding EllipticPdes.Regularity
open NeumannReflection NonlinearEvans CoupledWarp

variable {M : Type*} [TopologicalSpace M] [T2Space M]
  [ChartedSpace (EuclideanHalfSpace 3) M] [IsManifold (𝓡∂ 3) ∞ M]

local instance holderChartC2MeasurableSpace : MeasurableSpace M := borel M
local instance holderChartC2BorelSpace : BorelSpace M := ⟨rfl⟩

theorem exists_holder_chart_boundary_C2
    (data : SmoothInitialData M) {domain : Set M} (hopen : IsOpen domain)
    (hcompact : IsCompact (closure domain))
    (prescribedRegion : Set M) (hprescribedRegion : UniqueMDiffOn (𝓡∂ 3) prescribedRegion)
    (hdomainRegion : closure domain ⊆ prescribedRegion)
    (hdomainInterior : domain ⊆ interior prescribedRegion)
    (chart : SmoothCoordinateChart M)
    (hinterior : ∀ point ∈ chart.chart.source, (𝓡∂ 3).IsInteriorPoint point)
    (radius : ℝ) (hradius : 0 < radius)
    (htarget : closedBall (0 : SpatialPoint) radius ⊆ chart.chart.target)
    (hinside : chart.chart.symm '' openUpperHalfBall (0 : SpatialIndex) 0 radius ⊆ domain)
    (hmixed : ∀ row column, ¬(row = (0 : SpatialIndex) ↔ column = 0) →
      ∀ point ∈ closedBall (0 : SpatialPoint) radius, point (0 : SpatialIndex) = 0 →
        (chart.metricInCoordinates data point)⁻¹ row column = 0)
    (inverse : SpatialPoint → M) (hinverse : Measurable inverse)
    (hinverseEq : EqOn inverse chart.chart.symm (openUpperHalfBall (0 : SpatialIndex) 0 radius))
    (measureBound : ℝ≥0∞) (hmeasureBound : measureBound ≠ ⊤)
    (hdomination : Measure.map inverse (volume.restrict (openUpperHalfBall (0 : SpatialIndex) 0 radius)) ≤
      measureBound • data.volume)
    (localGraph : IntrinsicH1 data domain hcompact →L[ℝ]
      H1amb (openUpperHalfBall (0 : SpatialIndex) 0 radius))
    (hgraph : ∀ function, localGraph function ∈ H01 (openUpperHalfBall (0 : SpatialIndex) 0 radius))
    (hvalue : ∀ function, (localGraph function 0 : SpatialPoint → ℝ)
      =ᵐ[volume.restrict (openUpperHalfBall (0 : SpatialIndex) 0 (radius / 4))]
        (valueMap data hcompact function : M → ℝ) ∘ chart.chart.symm)
    (scale : ℝ) (hscale : 0 < scale) (prescribed : M → ℝ)
    (hprescribed : ContMDiff (𝓡∂ 3) 𝓘(ℝ, ℝ) 1 prescribed)
    (capillarity : ℝ)
    (function : IntrinsicH1 data domain hcompact)
    (hequation : ∀ test : IntrinsicH1 data domain hcompact,
      profileFluxFunctional data hcompact scale hscale prescribed hprescribed.continuous function test +
        capillarity * inner ℝ (valueMap data hcompact function) (valueMap data hcompact test) =
          inner ℝ (profileSourceWithin data hcompact prescribedRegion hprescribedRegion hdomainRegion
            scale hscale prescribed hprescribed.contMDiffOn function)
            (valueMap data hcompact test))
    (heightBound : ℝ) (hheightBound : 0 ≤ heightBound)
    (hheight : ∀ᵐ point ∂data.volume, |valueMap data hcompact function point| ≤ heightBound)
    (slopeBound : ℝ) (hslopeBound : 0 ≤ slopeBound)
    (hgradientBound : ∀ᵐ point ∂volume.restrict (openUpperHalfBall (0 : SpatialIndex) 0 radius),
      ‖vectorOfClasses (fun index => localGraph function index.succ) point‖ ≤ slopeBound)
    (K β : ℝ≥0) (hβ : 0 < β)
    (holder : HolderOnWith K β (gradient (prescribed ∘ chart.chart.symm))
      (closedBall (0 : SpatialPoint) (radius / 4 / 8) ∩ closedUpperHalfSpace (0 : SpatialIndex))) :
    ∃ a > (0 : ℝ), a < radius / 4 / 8 ∧ ∃ scalar : SpatialPoint → ℝ,
      ContDiffOn ℝ 1 scalar (ball (0 : SpatialPoint) a) ∧
      ContDiffOn ℝ 2 scalar (closedBall (0 : SpatialPoint) a ∩ closedUpperHalfSpace (0 : SpatialIndex)) ∧
      scalar =ᵐ[volume.restrict (openUpperHalfBall 0 0 a)] (localGraph function 0 : SpatialPoint → ℝ) := by
  obtain ⟨matrix,density,P,B,witness,pos,agree,force⟩ :=
    exists_chart_zero_witness_with_source data hopen hcompact prescribedRegion hprescribedRegion
      hdomainRegion hdomainInterior chart hinterior radius hradius htarget hinside hmixed inverse
      hinverse hinverseEq measureBound hmeasureBound hdomination localGraph hgraph hvalue scale hscale
      prescribed hprescribed capillarity function hequation heightBound hheightBound hheight slopeBound
      hslopeBound hgradientBound
  let a₀ := radius / 4 / 8
  have ha₀ : a₀ < radius := by dsimp [a₀]; linarith
  obtain ⟨hm,ht,hd,hp,hder,hs⟩ := chart.profile_upper_agreement data prescribed hprescribed radius
    a₀ ha₀ htarget matrix density P agree K β holder
  have mixed (i j : SpatialIndex) (cross : ¬(i = 0 ↔ j = 0))
      (y : SpatialPoint) (hy : y ∈ ball 0 a₀) (face : y 0 = 0) : matrix y i j = 0 := by
    have h : y ∈ closedBall (0 : SpatialPoint) radius :=
      ball_subset_closedBall (ball_subset_ball ha₀.le hy)
    rw [(agree y ⟨h,face.ge⟩).1]
    exact hmixed i j cross y h face
  have source : (witness.upper_forcing : SpatialPoint → ℝ)
      =ᵐ[volume.restrict (openUpperHalfBall 0 0 a₀)]
      upperProfileSource 0 scale hscale matrix (chart.tensorInCoordinates data) density P
        capillarity witness.representative := by
    filter_upwards [force, ae_restrict_mem (isOpen_openUpperHalfBall 0 0 a₀).measurableSet]
      with y hf hy
    exact hf.trans ((hs scale hscale capillarity witness.representative)
      (show y ∈ closedBall (0 : SpatialPoint) a₀ ∩ closedUpperHalfSpace (0 : SpatialIndex)
        from ⟨ball_subset_closedBall hy.1,(show 0 < y 0 from hy.2).le⟩)).symm
  have sub : ball (0 : SpatialPoint) a₀ ∩ closedUpperHalfSpace (0 : SpatialIndex) ⊆
      closedBall 0 a₀ ∩ closedUpperHalfSpace 0 := inter_subset_inter_left _ ball_subset_closedBall
  obtain ⟨a,ha,small,regular⟩ := witness.exists_C2_upper_of_C1_holder_prescribed (by simp)
    (by positivity) (chart.tensorInCoordinates data) capillarity pos mixed
    (fun y hy => hm y (sub hy)) (fun y hy => ht y (sub hy)) (fun y hy => hd y (sub hy))
    (fun y hy => hp y (sub hy)) K β hβ hder source
  exact ⟨a,ha,small,witness.representative,witness.representative_C1.mono (ball_subset_ball small.le),
    regular,ae_restrict_of_ae_restrict_of_subset (inter_subset_inter_left _ (ball_subset_ball small.le))
      witness.representative_upper_value⟩

end
end JSPPenrose.ManifoldMixedGraph.IntrinsicH1
