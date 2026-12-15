import JSPPenrose.TraceSlackTranslation
import JSPPenrose.PreparedComparison

/-! Choose the deformation source from the margin remaining after the entire absolute trace cost. Compact tensor support preserves the end order. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
namespace JSPPenrose.FixedProfileJet.ExhaustionData
open Bundle Manifold MeasureTheory Filter Set Metric
open scoped Topology ContDiff Manifold ENNReal NNReal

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

variable {N : Type*} [TopologicalSpace N] [ChartedSpace (EuclideanHalfSpace 3) N]
  [IsManifold (𝓡∂ 3) ∞ N] {base : SmoothInitialData N} {e : SmoothCoordinateChart N}
  {L : Set M} {F A H : Set N}


variable {a : ℝ} {P : ExhaustionData data}
open AsymptoticEnd Bornology RestCorrection
set_option maxHeartbeats 700000

def traceReserve (data : SmoothInitialData M) (a : ℝ) (p : M) :=
  constraintMargin data p - a * |traceValue data p|

def TraceBudget (data : SmoothInitialData M) (a : ℝ) : Prop :=
  0 < a ∧ ∀ p, TraceSlack data a p

theorem TraceBudget.positive (h : TraceBudget data a) (p : M) :
    0 < traceReserve data a p :=
  sub_pos.mpr (h.2 p)

theorem traceReserve_continuous (data : SmoothInitialData M) (a : ℝ) :
    Continuous (traceReserve data a) :=
  (constraint_margin_continuous data).sub (continuous_const.mul (trace_continuous data).abs)

variable [T2Space M]

theorem traceReserve_end (P : ExhaustionData data) (a : ℝ) (e : SmoothCoordinateChart M)
    (he : e ∈ ({P.c,P.b} : Set (SmoothCoordinateChart M)))
    (h : ∃ L > (0:ℝ), ∃ r : ℝ, ∀ y : SpatialPoint,
      r < ‖y‖ → L*‖y‖^(-(4:ℝ)) ≤ constraintMargin data (e.chart.symm y)) :
    ∃ L > (0:ℝ), ∃ r : ℝ, ∀ y : SpatialPoint,
      r < ‖y‖ → L*‖y‖^(-(4:ℝ)) ≤ traceReserve data a (e.chart.symm y) := by
  obtain ⟨L,hL,r,hr⟩ := h
  obtain ⟨K,hk,supp⟩ := P.geom.tensor_support
  obtain ⟨S,hs,out⟩ := mem_cocompact.mp (P.beyond_compact e he hk)
  obtain ⟨R,_,bound⟩ := hs.isBounded.exists_pos_norm_le
  refine ⟨L,hL,max R r,?_⟩
  intro y hy
  obtain ⟨hR,hr'⟩ := max_lt_iff.mp hy
  have he₀ : e.chart.symm y ∉ K := out (show y ∉ S from fun h => (bound y h).not_gt hR)
  have ht : traceValue data (e.chart.symm y) = 0 := vanishing_trace _ (supp _ he₀)
  rw [traceReserve,ht,abs_zero,mul_zero,sub_zero]
  exact hr y hr'

theorem LocalLimit.positive_of_reserve (G : P.LocalLimit)
    (hp : ContDiff ℝ (⊤:ℕ∞) P.penalty)
    (hb : ∀ p, |P.τ * G.F p| < a)
    (hρ : ∀ p, 0 < P.ρ p ∧ P.ρ p ≤ traceReserve data a p / 4)
    (e : SmoothCoordinateChart M) {y : SpatialPoint} (hy : y ∈ e.chart.target) :
    0 < coordinateScalarCurvature (P.physical e G.F G.Z) y := by
  let p := e.chart.symm y
  have hc : G.traceCost p ≤ a * |traceValue data p| := by
    rw [traceCost,abs_mul]
    exact mul_le_mul_of_nonneg_right (hb p).le (abs_nonneg _)
  obtain ⟨hr,hr'⟩ := hρ p
  unfold traceReserve at hr'
  have hcurv := G.curvature_lower hp e hy
  apply pos_of_mul_pos_right _ (Real.exp_pos (4*P.height G.F G.Z p)).le
  dsimp only [p] at hc hr hr' ⊢
  linarith only [hr,hr',hcurv,hc]

end JSPPenrose.FixedProfileJet.ExhaustionData
