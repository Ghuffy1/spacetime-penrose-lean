import JSPPenrose.PreparedStrictLimit
import JSPPenrose.ExhaustionSecondEquation

/-! The two limiting equations, reflection parity, global bounds and strict height margin on a prepared double. -/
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

theorem prepared_double_equations [ConnectedSpace M] (c b : SmoothCoordinateChart M) (data : SmoothInitialData M)
    (J : SheetReflection data) (hj : J.Exchanges c b)
    (r₁ r₂ rate β : ℝ) (geom : PreparedHeightGeometry data c b r₁ r₂ rate) (hβ : 0<β) (hβ₁ : β<1)
    (margin : M → ℝ) (hm : Continuous margin) (hmpos : ∀ q, 0<margin q)
    (hmend : ∀ e∈({c,b}:Set (SmoothCoordinateChart M)), ∃ L>(0:ℝ), ∃ r : ℝ, ∀ y : SpatialPoint,
      r<‖y‖ → L*‖y‖^(-(4:ℝ))≤margin (e.chart.symm y)) :
    let base := max 1 (max r₁ r₂)
    let P₀ := twoEndWeight c b base 4
    ∃ κ : ℝ, ∃ hκ : κ ∈ Ioc (0:ℝ) 1, let ρ := fun q => κ*P₀ q
      (∀ q, 0<ρ q ∧ ρ q≤margin q/4) ∧ ∃ C : ℝ, ∃ hC : 0 < C,
      ∀ (n ε : ℝ) (hn : 4 ≤ n), ∀ hε : 0<ε, ∀ penalty : ℝ → ℝ, ∀ pen : Continuous penalty, penalty 0=1 →
      ∀ range : (∀ t, penalty t∈Icc (0:ℝ) 1), ∀ off : (∀ t, 1≤t → penalty t=0),
      ∃ lower∈Ioo (-ε) 0, ∀ τ : ℝ, ∀ hτ : 0<τ,
      ∀ δ : ℝ, ∀ hδ : δ ∈ Ioc (0:ℝ) (1/8),
      let P : ExhaustionData data :=
        ⟨c,b,r₁,r₂,rate,geom,β,hβ,κ,hκ.1,n,hn,δ,hδ,τ,hτ,ε,hε,C*(1+n)^2,
          mul_nonneg hC.le (sq_nonneg _),penalty,pen,range,off⟩
      ∃ G : P.LocalLimit, ContMDiff (𝓡∂ 3) 𝓘(ℝ,ℝ) 2 G.F ∧
        ContMDiff (𝓡∂ 3) 𝓘(ℝ,ℝ) 1 G.Z ∧
        (∀ x, intrinsicFirstTrace data G.F G.Z 1 P.n P.positive x = P.τ * G.F x) ∧
        InteriorScalarBalance univ data G.F G.Z P.n 0 P.δ P.τ P.ε P.size P.positive
          P.ρ (P.weight 4) (P.weight (2*P.β)) P.penalty ∧
        (∀ x, G.F (J.map x) = -G.F x) ∧
        (∀ x, G.Z (J.map x) = G.Z x) ∧
        (∀ x, lower ≤ P.height G.F G.Z x) ∧ (∀ x, -ε < P.height G.F G.Z x) ∧
        (∃ B > (0:ℝ), ∀ x, |G.F x| ≤ B ∧ |G.Z x| ≤ B ∧
          data.tangentNorm x (data.gradient G.F x) ≤ B) ∧
        (∀ x, Tendsto (fun i => data.gradient (G.u i).F x) atTop (𝓝 (data.gradient G.F x)) ∧
          Tendsto (fun i => data.gradient (G.u i).Z x) atTop (𝓝 (data.gradient G.Z x))) := by
  intro base P₀
  obtain ⟨κ,hκ,source,C,hC,alln⟩ := prepared_strict_limit c b data J hj r₁ r₂ rate β
    geom hβ hβ₁ margin hm hmpos hmend
  refine ⟨κ,hκ,source,C,hC,?_⟩
  intro n ε hn hε penalty hp atZero range off
  obtain ⟨lower,hl,allτ⟩ := alln n ε hn hε penalty hp atZero range off
  refine ⟨lower,hl,?_⟩
  intro τ hτ δ hδ P
  obtain ⟨G,_,reg,parity⟩ := allτ τ hτ δ hδ
  exact ⟨G,G.first_equation.1,reg,G.first_equation.2,G.second_equation,parity⟩

end JSPPenrose.FixedProfileJet
