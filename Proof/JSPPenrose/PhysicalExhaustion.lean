import JSPPenrose.ExhaustionDerivativeBounds

/-! Radius exhaustion by the symmetric solutions of the physical system on the original prepared data. -/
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

theorem prepared_exhaustion [ConnectedSpace M] (c b : SmoothCoordinateChart M) (data : SmoothInitialData M)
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
      P.Available J lower := by
  intro base P₀
  obtain ⟨κ,hκ,source,C,hC,alln⟩ := prepared_symmetric_existence c b data J hj r₁ r₂ rate β
    geom hβ hβ₁ margin hm hmpos hmend
  refine ⟨κ,hκ,source,C,hC,?_⟩
  intro n ε hn hε penalty hp atZero range off
  obtain ⟨lower,hl,allτ⟩ := alln n ε hn hε penalty hp atZero range off
  refine ⟨lower,hl,?_⟩
  intro τ hτ δ hδ P
  obtain ⟨r,_,cuts⟩ := allτ τ hτ
  filter_upwards [eventually_ge_atTop r] with R hR
  obtain ⟨hR',hc,hb,sol⟩ := cuts R hR
  let A : PreparedHolderProblem data :=
    ⟨c,b,r₁,r₂,rate,geom,R,R,hR',hR',hc,hb,n,hn,τ,hτ,β,hβ,δ,ε,κ,C*(1+n)^2,penalty,hp⟩
  obtain ⟨_,_,_,Z,odd,even,_,strict,floor,eq,_⟩ := sol δ hδ
  rw [physical_parameter] at eq
  let u : P.Solution := ⟨R,(A.scalar 0 Z).val,Z.val.val,eq,fun q hq => (strict q hq).le⟩
  exact ⟨u,rfl,odd,even,floor⟩

end JSPPenrose.FixedProfileJet
