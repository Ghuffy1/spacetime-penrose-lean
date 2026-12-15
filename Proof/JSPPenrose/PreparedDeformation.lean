import JSPPenrose.ExhaustionCurvatureSign
import JSPPenrose.ExhaustionEndHeightGap
import JSPPenrose.PreparedClassicalDouble

/-! Metric domination, end control and the residual curvature estimate for a prepared reflective double with strict dominant energy. -/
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

omit [T2Space M] in
theorem constraint_margin_continuous (data : SmoothInitialData M) :
    Continuous (constraintMargin data) :=
  data.intrinsicEnergyDensity_smooth.continuous.sub
    (Real.continuous_sqrt.comp data.intrinsicMomentumNormSq_smooth.continuous)

def ControlledDeformation {P : ExhaustionData data} (G : P.LocalLimit)
    (J : SheetReflection data) (lower : ℝ) : Prop :=
  (∀ x, G.F (J.map x) = -G.F x) ∧ (∀ x, G.Z (J.map x) = G.Z x) ∧
  (∀ x, lower ≤ P.height G.F G.Z x) ∧
  (∀ p, 0 < P.ρ p ∧ P.ρ p ≤ constraintMargin data p / 4) ∧
  (∀ e ∈ ({P.c,P.b} : Set (SmoothCoordinateChart M)),
    ∃ A > (0:ℝ), ∃ d > (0:ℝ), ∃ r > (0:ℝ), ∀ y : SpatialPoint, r < ‖y‖ →
      data.tangentNorm (e.chart.symm y) (data.gradient G.F (e.chart.symm y)) ≤
      A * Real.exp (-(d*‖y‖))) ∧
  ∀ e : SmoothCoordinateChart M, ∀ y ∈ e.chart.target,
    let p := e.chart.symm y
    let g := P.physical e G.F G.Z
    ContDiffAt ℝ 2 g y ∧ (g y).PosDef ∧
      (g y - Real.exp (-4*P.ε) • e.metricInCoordinates data y).PosDef ∧
      constraintMargin data p - G.traceCost p - P.ρ p ≤
        Real.exp (4 * P.height G.F G.Z p) * coordinateScalarCurvature g y / 2

theorem controlled_deformation {P : ExhaustionData data} (G : P.LocalLimit)
    (J : SheetReflection data) (lower : ℝ)
    (hp : ContDiff ℝ (⊤:ℕ∞) P.penalty)
    (hρ : ∀ p, 0 < P.ρ p ∧ P.ρ p ≤ constraintMargin data p / 4)
    (o : ∀ x, G.F (J.map x) = -G.F x) (e : ∀ x, G.Z (J.map x) = G.Z x)
    (h : ∀ x, lower ≤ P.height G.F G.Z x)
    (h' : ∀ x, -P.ε < P.height G.F G.Z x) : ControlledDeformation G J lower :=
  ⟨o,e,h,hρ,G.end_slope,fun c _ hy => ⟨G.physical_C2 hp c hy,P.physical_pos c _ _ hy,
    P.physical_dominates c _ _ hy (h' _),G.curvature_lower hp c hy⟩⟩

theorem prepared_deformation [ConnectedSpace M] (c b : SmoothCoordinateChart M) (data : SmoothInitialData M)
    (J : SheetReflection data) (hj : J.Exchanges c b)
    (r₁ r₂ rate β : ℝ) (geom : PreparedHeightGeometry data c b r₁ r₂ rate) (hβ : 0<β) (hβ₁ : β<1)
    (hmpos : ∀ q, 0<constraintMargin data q)
    (hmend : ∀ e∈({c,b}:Set (SmoothCoordinateChart M)), ∃ L>(0:ℝ), ∃ r : ℝ, ∀ y : SpatialPoint,
      r<‖y‖ → L*‖y‖^(-(4:ℝ))≤constraintMargin data (e.chart.symm y)) :
    let base := max 1 (max r₁ r₂)
    let P₀ := twoEndWeight c b base 4
    ∃ κ : ℝ, ∃ hκ : κ ∈ Ioc (0:ℝ) 1, let ρ := fun q => κ*P₀ q
      (∀ q, 0<ρ q ∧ ρ q≤constraintMargin data q/4) ∧ ∃ C : ℝ, ∃ hC : 0 < C,
      ∀ (n ε : ℝ) (hn : 4 ≤ n), ∀ hε : 0<ε,
      ∃ lower∈Ioo (-ε) 0, ∀ τ : ℝ, ∀ hτ : 0<τ,
      ∀ δ : ℝ, ∀ hδ : δ ∈ Ioc (0:ℝ) (1/8),
      let P : ExhaustionData data :=
        ⟨c,b,r₁,r₂,rate,geom,β,hβ,κ,hκ.1,n,hn,δ,hδ,τ,hτ,ε,hε,C*(1+n)^2,
          mul_nonneg hC.le (sq_nonneg _),floorPenalty,floorPenalty_properties.1.continuous,
          floorPenalty_properties.2.2.1,floorPenalty_properties.2.2.2⟩
      ∃ G : P.LocalLimit, ControlledDeformation G J lower := by
  intro base P₀
  obtain ⟨κ,hκ,source,C,hC,alln⟩ := prepared_classical_double c b data J hj r₁ r₂ rate β
    geom hβ hβ₁ (constraintMargin data) (constraint_margin_continuous data) hmpos hmend
  refine ⟨κ,hκ,source,C,hC,?_⟩
  intro n ε hn hε
  obtain ⟨lower,hl,allτ⟩ := alln n ε hn hε
  refine ⟨lower,hl,?_⟩
  intro τ hτ δ hδ P
  obtain ⟨G,_,_,_,_,_,o,e,h,h',_⟩ := allτ τ hτ δ hδ
  exact ⟨G,controlled_deformation G J lower floorPenalty_properties.1 source o e h h'⟩

end JSPPenrose.FixedProfileJet
