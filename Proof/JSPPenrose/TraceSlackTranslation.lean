import JSPPenrose.SearchCompactTrace

/-! Under the inverse trace translation the linear energy term absorbs the large negative signed trace. Only the small difference of parameters pays the two-sided cost. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
namespace JSPPenrose.FixedProfileJet.ExhaustionData
open Bundle Manifold MeasureTheory Filter Set Metric
open scoped Topology ContDiff Manifold ENNReal NNReal


open AsymptoticEnd Bornology Exterior
open scoped RealInnerProductSpace Matrix.Norms.Elementwise

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
    [IsManifold (𝓡∂ 3) ∞ M] {data : SmoothInitialData M}
    {e : AsymptoticEnd M}

variable {f : M → ℝ} {p : M} {s k : ℝ}

variable {S : Type*} [TopologicalSpace S]
    {c : OpenPartialHomeomorph (ℝ × S) M} {r t : ℝ}
    {σ : HorizonSign} {B : ConnectedComponents (BoundaryPoint M) → HorizonSign}
    {A H : Set M} {μ : ℝ}

variable [ChartedSpace SurfacePoint S] [IsManifold (𝓡 2) ∞ S]
  {Y : EmbeddedSurface M S} {N : Y.UnitNormalField (data.traceShift σ k)}

open CoupledWarp ProfileHomotopy SmoothCoordinateChart
open OuterAtlas ManifoldMixedGraph FixedAxisFreezing ChartComparison
open CompactFlatHessian IntrinsicFixedProfileSecondMap
open EmbeddedSurface RestCorrection
variable {X : Y.UnitNormalField data} {D η ζ α : ℝ}
  {e₀ : SmoothCoordinateChart M} {φ : SpatialPoint → ℝ} {y : SpatialPoint}
set_option maxHeartbeats 500000

def TraceSlack (data : SmoothInitialData M) (a : ℝ) (p : M) : Prop :=
  a * |traceValue data p| < constraintMargin data p

theorem TraceSlack.margin {a : ℝ} (h : TraceSlack data a p) (ha : 0 ≤ a) :
    0 < constraintMargin data p :=
  (mul_nonneg ha (abs_nonneg _)).trans_lt h

theorem TraceSlack.transfer {F : SmoothInitialData M} {a : ℝ}
    (h : TraceSlack data a p) (he : SameNear F data p) : TraceSlack F a p := by
  unfold TraceSlack
  rw [margin_congr he,show traceValue F p = traceValue data p from he.trace]
  exact h

theorem signed_cost_bound {x y a β L : ℝ} (hy : |y| ≤ 3*β/2) (hx : x ≤ L) (hL : 0 ≤ L)
    (hβ : 0 ≤ β) (hba : β ≤ a) (ha : a ≤ 1) :
    a*|x-y| + β*x ≤ (a-β)*|x| + 2*a*(L+1) := by
  have hab : |x| + x ≤ 2*L := by
    rcases le_total x 0 with h|h
    · rw [abs_of_nonpos h]
      linarith
    rw [abs_of_nonneg h]
    linarith
  have h₁ := mul_le_mul_of_nonneg_left ((abs_sub x y).trans (add_le_add le_rfl hy))
    (hβ.trans hba)
  have h₂ := (mul_le_mul_of_nonneg_left hab hβ).trans
    (mul_le_mul_of_nonneg_right hba (by linarith : 0 ≤ 2*L))
  have h₃ := mul_le_mul_of_nonneg_left (hba.trans ha) (hβ.trans hba)
  linarith only [h₁,h₂,h₃,hβ,hba]

theorem translateData.slack {a β L m : ℝ} (σ : HorizonSign)
    (hL : 0 ≤ L) (hβ : 0 ≤ β) (hba : β ≤ a) (ha : a ≤ 1)
    (hm : 0 < m) (hsmall : a*(L+1) ≤ m/64)
    (hbase : (m/2)/4 ≤ constraintMargin data p)
    (hslack : (a-β) * |traceValue data p| ≤ constraintMargin data p / 4)
    (htr : σ.factor * traceValue data p ≤ L) :
    a * |traceValue (translateData data σ β) p| + m/32 ≤
      constraintMargin (translateData data σ β) p := by
  have ht (x : ℝ) : |σ.factor * x| = |x| := by
    cases σ <;> simp [HorizonSign.factor]
  have h := signed_cost_bound (y:=3*β/2) (abs_of_nonneg (by positivity : 0 ≤ 3*β/2)).le
    htr hL hβ hba ha
  rw [ht] at h
  rw [translateData.margin,← ht (traceValue (translateData data σ β) p),translateData.trace]
  rw [show σ.factor * (traceValue data p - 3*(σ.factor*β)/2) =
    σ.factor * traceValue data p - 3*β/2 by cases σ <;> simp only [HorizonSign.factor] <;> ring]
  linarith only [h,hsmall,hbase,hslack,hm,sq_nonneg β]

end JSPPenrose.FixedProfileJet.ExhaustionData
