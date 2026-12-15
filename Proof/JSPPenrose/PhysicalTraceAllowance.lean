import JSPPenrose.UniformSignedTrace
import JSPPenrose.PreparedMass

/-! An explicit allowable size of the scaled trace follows from the compact tensor support and strict energy margin. -/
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


open CompactFlatHessian IntrinsicFixedProfileSecondMap


open Exterior
variable {c : SmoothCoordinateChart M} {f : M → ℝ} {y : SpatialPoint}
  {s k : ℝ} {Ω D : Set M} {p : M}

variable {E K : Set M} {φ : SpatialPoint → ℝ}

def TraceAllowance (data : SmoothInitialData M) (a : ℝ) : Prop :=
  0 < a ∧ ∀ p, a * |data.intrinsicTrace data.secondFundamentalForm p| ≤ constraintMargin data p / 4

theorem trace_allowance (h : ∀ p, 0 < constraintMargin data p)
    (hs : ∃ S : Set M, IsCompact S ∧ ∀ p ∉ S, data.secondFundamentalForm p = 0) :
    ∃ a : ℝ, TraceAllowance data a := by
  obtain ⟨C,hC,hb⟩ := global_trace_bound data hs
  obtain ⟨S,hS,hs⟩ := hs
  have he : ∃ d > (0:ℝ), ∀ p ∈ S, d ≤ constraintMargin data p := by
    rcases S.eq_empty_or_nonempty with h'|h'
    · exact ⟨1,one_pos,by simp [h']⟩
    obtain ⟨p,hp,hm⟩ := hS.exists_isMinOn h' (constraint_margin_continuous data).continuousOn
    exact ⟨_,h p,fun _ hq => hm hq⟩
  obtain ⟨d,hd,hmin⟩ := he
  let a := (d/4)/(C+1)
  have ha : 0 < a := by unfold a; positivity
  refine ⟨a,ha,fun p => ?_⟩
  by_cases hp : p ∈ S
  · have h' := mul_le_mul_of_nonneg_left ((hb p).trans (le_add_of_nonneg_right zero_le_one)) ha.le
    refine h'.trans ?_
    rw [show a * (C+1) = d/4 from div_mul_cancel₀ _ (by positivity)]
    exact div_le_div_of_nonneg_right (hmin p hp) (by norm_num)
  · rw [vanishing_trace p (hs p hp),abs_zero,mul_zero]
    exact div_nonneg (h p).le (by norm_num)

variable [T2Space M] {P : ExhaustionData data} {a : ℝ} {J : SheetReflection data}

theorem LocalLimit.cost_of_allowance (G : P.LocalLimit) (ha : TraceAllowance data a)
    (hb : ∀ p, |P.τ * G.F p| < a) (p : M) : G.traceCost p ≤ constraintMargin data p / 4 := by
  rw [traceCost,abs_mul]
  exact (mul_le_mul_of_nonneg_right (hb p).le (abs_nonneg _)).trans (ha.2 p)

theorem LocalLimit.positive_curvature (G : P.LocalLimit)
    {lower : ℝ} (h : ControlledDeformation G J lower)
    (ha : TraceAllowance data a) (hb : ∀ p, |P.τ * G.F p| < a)
    (e : SmoothCoordinateChart M) {y : SpatialPoint} (hy : y ∈ e.chart.target) :
    0 < coordinateScalarCurvature (P.physical e G.F G.Z) y := by
  obtain ⟨hρ,hρ'⟩ := h.2.2.2.1 (e.chart.symm y)
  have hc := G.cost_of_allowance ha hb (e.chart.symm y)
  have hr := (h.2.2.2.2.2 e y hy).2.2.2
  apply pos_of_mul_pos_right _ (Real.exp_pos (4*P.height G.F G.Z (e.chart.symm y))).le
  linarith only [hr,hρ,hρ',hc]

end JSPPenrose.FixedProfileJet.ExhaustionData
