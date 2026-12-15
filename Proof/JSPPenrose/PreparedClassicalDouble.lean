import JSPPenrose.ExhaustionClassicalSecond
import JSPPenrose.PreparedDoubleEquations

/-! Classical solutions on a prepared reflective double with an explicit smooth penalty and a radius-independent strict height margin. -/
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

def floorPenalty (x : ℝ) := 1 - Real.smoothTransition x

theorem floorPenalty_properties :
    ContDiff ℝ (⊤:ℕ∞) floorPenalty ∧ floorPenalty 0 = 1 ∧
    (∀ t, floorPenalty t ∈ Icc (0:ℝ) 1) ∧ (∀ t, 1 ≤ t → floorPenalty t = 0) := by
  refine ⟨contDiff_const.sub Real.smoothTransition.contDiff,?_,?_,?_⟩
  · simp only [floorPenalty,Real.smoothTransition.zero_of_nonpos le_rfl,sub_zero]
  · intro t
    exact ⟨sub_nonneg.mpr (Real.smoothTransition.le_one t),
      sub_le_self _ (Real.smoothTransition.nonneg t)⟩
  intro t ht
  simp only [floorPenalty,Real.smoothTransition.one_of_one_le ht,sub_self]

theorem prepared_classical_double [ConnectedSpace M] (c b : SmoothCoordinateChart M) (data : SmoothInitialData M)
    (J : SheetReflection data) (hj : J.Exchanges c b)
    (r₁ r₂ rate β : ℝ) (geom : PreparedHeightGeometry data c b r₁ r₂ rate) (hβ : 0<β) (hβ₁ : β<1)
    (margin : M → ℝ) (hm : Continuous margin) (hmpos : ∀ q, 0<margin q)
    (hmend : ∀ e∈({c,b}:Set (SmoothCoordinateChart M)), ∃ L>(0:ℝ), ∃ r : ℝ, ∀ y : SpatialPoint,
      r<‖y‖ → L*‖y‖^(-(4:ℝ))≤margin (e.chart.symm y)) :
    let base := max 1 (max r₁ r₂)
    let P₀ := twoEndWeight c b base 4
    ∃ κ : ℝ, ∃ hκ : κ ∈ Ioc (0:ℝ) 1, let ρ := fun q => κ*P₀ q
      (∀ q, 0<ρ q ∧ ρ q≤margin q/4) ∧ ∃ C : ℝ, ∃ hC : 0 < C,
      ∀ (n ε : ℝ) (hn : 4 ≤ n), ∀ hε : 0<ε,
      ∃ lower∈Ioo (-ε) 0, ∀ τ : ℝ, ∀ hτ : 0<τ,
      ∀ δ : ℝ, ∀ hδ : δ ∈ Ioc (0:ℝ) (1/8),
      let P : ExhaustionData data :=
        ⟨c,b,r₁,r₂,rate,geom,β,hβ,κ,hκ.1,n,hn,δ,hδ,τ,hτ,ε,hε,C*(1+n)^2,
          mul_nonneg hC.le (sq_nonneg _),floorPenalty,floorPenalty_properties.1.continuous,
          floorPenalty_properties.2.2.1,floorPenalty_properties.2.2.2⟩
      ∃ G : P.LocalLimit, ContMDiff (𝓡∂ 3) 𝓘(ℝ,ℝ) 2 G.F ∧
        ContMDiff (𝓡∂ 3) 𝓘(ℝ,ℝ) 2 G.Z ∧
        (∀ x, intrinsicFirstTrace data G.F G.Z 1 P.n P.positive x = P.τ * G.F x) ∧
        InteriorScalarBalance univ data G.F G.Z P.n 0 P.δ P.τ P.ε P.size P.positive
          P.ρ (P.weight 4) (P.weight (2*P.β)) P.penalty ∧
        (∀ e : SmoothCoordinateChart M, ∀ y ∈ e.chart.target,
          spatialDivergence (fun x k => P.chartFlux e G.F G.Z k x) y = P.chartBulk e G.F G.Z y) ∧
        (∀ x, G.F (J.map x) = -G.F x) ∧
        (∀ x, G.Z (J.map x) = G.Z x) ∧
        (∀ x, lower ≤ P.height G.F G.Z x) ∧ (∀ x, -ε < P.height G.F G.Z x) ∧
        (∃ B > (0:ℝ), ∀ x, |G.F x| ≤ B ∧ |G.Z x| ≤ B ∧
          data.tangentNorm x (data.gradient G.F x) ≤ B) ∧
        (∀ x, Tendsto (fun i => data.gradient (G.u i).F x) atTop (𝓝 (data.gradient G.F x)) ∧
          Tendsto (fun i => data.gradient (G.u i).Z x) atTop (𝓝 (data.gradient G.Z x))) := by
  intro base P₀
  obtain ⟨κ,hκ,source,C,hC,alln⟩ := prepared_double_equations c b data J hj r₁ r₂ rate β
    geom hβ hβ₁ margin hm hmpos hmend
  refine ⟨κ,hκ,source,C,hC,?_⟩
  intro n ε hn hε
  obtain ⟨hp,zero,range,off⟩ := floorPenalty_properties
  obtain ⟨lower,hl,allτ⟩ := alln n ε hn hε floorPenalty hp.continuous zero range off
  refine ⟨lower,hl,?_⟩
  intro τ hτ δ hδ P
  obtain ⟨G,reg,_,fst,snd,parity⟩ := allτ τ hτ δ hδ
  exact ⟨G,reg,G.second_C2 hp,fst,snd,fun e _ hy => G.classical_second hp e hy,parity⟩

end JSPPenrose.FixedProfileJet
