import JSPPenrose.PreparedDeformation
import JSPPenrose.ExhaustionUniformFlux

/-! The constructed physical solutions have uniformly vanishing negative flux on both ends, with parameters selected in the order of the deformation argument. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
namespace JSPPenrose.FixedProfileJet
open MeasureTheory Metric Filter Set
open EllipticPdes.Sobolev EllipticPdes.Regularity JSPPenrose.NonlinearEvans
open scoped Topology ContDiff RealInnerProductSpace ENNReal NNReal Matrix.Norms.Elementwise

open Bundle Manifold CoupledWarp ProfileHomotopy SmoothCoordinateChart
open scoped Manifold

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [IsManifold (𝓡∂ 3) ∞ M] {data : SmoothInitialData M}

open OuterAtlas ManifoldMixedGraph FixedAxisFreezing ChartComparison
variable [T2Space M]


open ExhaustionData

theorem prepared_flux [ConnectedSpace M] (c b : SmoothCoordinateChart M) (data : SmoothInitialData M)
    (J : SheetReflection data) (hj : J.Exchanges c b)
    (r₁ r₂ rate β : ℝ) (geom : PreparedHeightGeometry data c b r₁ r₂ rate)
    (hβ : 3/4 < β) (hβ₁ : β<1)
    (hmpos : ∀ q, 0<constraintMargin data q)
    (hmend : ∀ e∈({c,b}:Set (SmoothCoordinateChart M)), ∃ L>(0:ℝ), ∃ r : ℝ, ∀ y : SpatialPoint,
      r<‖y‖ → L*‖y‖^(-(4:ℝ))≤constraintMargin data (e.chart.symm y)) :
    let base := max 1 (max r₁ r₂)
    let P₀ := twoEndWeight c b base 4
    ∃ κ : ℝ, ∃ hκ : κ ∈ Ioc (0:ℝ) 1, let ρ := fun q => κ*P₀ q
      (∀ q, 0<ρ q ∧ ρ q≤constraintMargin data q/4) ∧ ∃ C : ℝ, ∃ hC : 0 < C,
      ∀ ε : ℝ, ∀ hε : 0<ε, ∀ δ : ℝ, ∀ hδ : δ ∈ Ioc (0:ℝ) (1/8),
      ∀ η > (0:ℝ), ∀ᶠ n : ℝ in atTop, ∃ hn : 4 ≤ n,
      let τ := Deformation.capillarity ε n
      let P : ExhaustionData data :=
        ⟨c,b,r₁,r₂,rate,geom,β,by linarith only [hβ],κ,hκ.1,n,hn,δ,hδ,τ,
          Deformation.capillarity_pos _ _,ε,hε,C*(1+n)^2,mul_nonneg hC.le (sq_nonneg _),
          floorPenalty,floorPenalty_properties.1.continuous,
          floorPenalty_properties.2.2.1,floorPenalty_properties.2.2.2⟩
      ∃ lower∈Ioo (-ε) 0, ∃ G : P.LocalLimit,
        ControlledDeformation G J lower ∧ G.symmetric J ∧
        (∀ R > base, -η < G.outFlux c R ∧ G.outFlux c R = G.outFlux b R) ∧
        (∀ L : ℝ, Tendsto (G.outFlux c) atTop (𝓝 L) → -η ≤ L) := by
  intro base P₀
  have pos : 0 < β := by linarith only [hβ]
  obtain ⟨κ,hκ,source,C,hC,alln⟩ := prepared_deformation c b data J hj r₁ r₂ rate β
    geom pos hβ₁ hmpos hmend
  refine ⟨κ,hκ,source,C,hC,?_⟩
  intro ε hε δ hδ η hη
  let A : ExhaustionData data :=
    ⟨c,b,r₁,r₂,rate,geom,β,pos,κ,hκ.1,4,le_rfl,δ,hδ,1,one_pos,ε,hε,0,le_rfl,
      floorPenalty,floorPenalty_properties.1.continuous,
      floorPenalty_properties.2.2.1,floorPenalty_properties.2.2.2⟩
  filter_upwards [eventually_ge_atTop (4:ℝ),
    A.uniform_flux_lower hβ floorPenalty_properties.1 hC.le hη] with n hn h
  refine ⟨hn,?_⟩
  intro τ P
  obtain ⟨lower,hl,allτ⟩ := alln n ε hn hε
  obtain ⟨G,ok⟩ := allτ τ (Deformation.capillarity_pos _ _) δ hδ
  have hs : G.symmetric J := ⟨hj,ok.1,ok.2.1⟩
  obtain ⟨low,lim⟩ := h hn G J hs
  exact ⟨lower,hl,G,ok,hs,fun R hR => ⟨low R hR,G.outFlux_equal hs hR⟩,lim⟩

end JSPPenrose.FixedProfileJet
