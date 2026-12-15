import JSPPenrose.BrayHalfEndBlend

/-! Interpolating a positive metric with the Euclidean form in a remote chart collar. -/
noncomputable section
namespace JSPPenrose.FixedProfileJet.ExhaustionData.BrayFold
open MeasureTheory Filter Set Metric Function
open scoped Topology ENNReal NNReal RealInnerProductSpace
set_option maxHeartbeats 1300000
set_option synthInstance.maxHeartbeats 60000
set_option backward.isDefEq.respectTransparency false
open Bundle Manifold TopologicalSpace
open scoped ContDiff Manifold Matrix.Norms.Elementwise
open OuterAtlas SheetDouble
open JSPPenrose.BrayHalf JSPPenrose.BrayHalf.Diffuse JSPPenrose.BrayHalf.Diffuse.Capacity
open JSPPenrose.BrayHalf.Transport

variable {M : Type*} [TopologicalSpace M]
  [ChartedSpace (EuclideanHalfSpace 3) M] [IsManifold (𝓡∂ 3) ∞ M]
  {data : SmoothInitialData M} {U V W O K L : Set M} {p : M}
  {s t : Bool} {f g : M → ℝ}

local instance BrayHalfEndMetricMeas : MeasurableSpace M := borel M
local instance BrayHalfEndMetricBorel : BorelSpace M := ⟨rfl⟩

local notation "I₃" => (𝓡∂ 3)
open JSPPenrose.BrayHalf.Rectangle
variable {a b r R T : ℝ} {c d : SmoothCoordinateChart M}
open FixedProfileJet.Exterior
local notation "E₃" => 𝓘(ℝ, SpatialPoint)
variable {x y z : SpatialPoint} {i j k : Fin 3}

open JSPPenrose.BrayHalf.Shell
variable {F G : SpatialPoint → ℝ} {m C ε t ρ E q u l : ℝ} {D : SmoothInitialData M}

namespace Interpolation
open CoordinateInitialData


theorem symm (D : SmoothInitialData M) (c : SmoothCoordinateChart M) (R : ℝ)
    (p : M) (v w : SpatialTangent p) :
    interpolated D c R p v w = interpolated D c R p w v := by
  have hv : form c (fun _ => 1) p v w = form c (fun _ => 1) p w v :=
    matrixForm_symmetric (1:CovariantTensor) Matrix.isSymm_one
      (mfderiv I₃ E₃ c.chart p v) (mfderiv I₃ E₃ c.chart p w)
  simp only [interpolated,add_apply,smul_apply,
    D.metric.symm p v w,hv]

theorem positive (D : SmoothInitialData M) (c : SmoothCoordinateChart M) (R : ℝ)
    (p : M) (v : SpatialTangent p) (hv : v ≠ 0) :
    0 < interpolated D c R p v v := by
  change 0 < weight c R p * D.metric.inner p v v +
    (1-weight c R p) * form c (fun _ => 1) p v v
  by_cases hw : weight c R p = 1
  · rw [hw,sub_self,one_mul,zero_mul,add_zero]
    exact D.metric.pos p v hv
  have hs : p ∈ c.chart.source := by
    by_contra hn
    exact hw (by simp [weight,extendEnd,hn])
  have hm := weight_bounded c R p
  exact add_pos_of_nonneg_of_pos (mul_nonneg hm.1 (D.metric_nonneg _ _))
    (mul_pos (sub_pos.mpr (hm.2.lt_of_ne hw))
      (form_pos c _ (fun _ _ => Matrix.PosDef.one) hs v hv))

def metric (D : SmoothInitialData M) (he : Tail U c a) (ha : a ≤ R/2) :
    ContMDiffRiemannianMetric I₃ ∞ SpatialPoint (SpatialTangent : M → Type _) where
  inner := interpolated D c R
  symm := symm D c R
  pos := positive D c R
  isVonNBounded p := by
    let : RiemannianBundle (SpatialTangent : M → Type _) := ⟨D.metric.toRiemannianMetric⟩
    exact positiveForm_isVonNBounded _ (positive D c R p)
  contMDiff := smooth D he ha

def flatEnd (D : SmoothInitialData M) (he : Tail U c a) (ha : a ≤ R/2) :
    SmoothInitialData M :=
  { D with metric := metric D he ha }

theorem end_coordinates (D : SmoothInitialData M) (he : Tail U c a) (ha : a ≤ R/2)
    (hx : x ∈ c.chart.target) :
    c.metricInCoordinates (flatEnd D he ha) x = bend (c.metricInCoordinates D) R x := by
  have hw : weight c R (c.chart.symm x) = zoom blend R x := by
    rw [weight,(extendEnd_source c 1 (zoom blend R) (c.chart.map_target hx)).eq_of_nhds,
      Function.comp_apply,c.chart.right_inv hx]
  ext i j
  change interpolated D c R (c.chart.symm x)
    (c.inverseDifferential x (spatialDirection i))
    (c.inverseDifferential x (spatialDirection j)) = _
  simp only [interpolated,hw,add_apply,smul_apply,
    form_inverseDifferential c _ hx,matrixForm_direction,Shell.bend,
    Matrix.add_apply,Matrix.smul_apply,Matrix.sub_apply,smul_eq_mul,
    SmoothCoordinateChart.metricInCoordinates]
  ring

theorem axis_flat (D : SmoothInitialData M) (he : Tail U c a) (ha : a ≤ R/2)
    (hz : ∀ p, D.secondFundamentalForm p = 0) : Axis.Flat (flatEnd D he ha) c R := by
  have hR : 0 < R := by linarith only [he.positive,ha]
  refine ⟨fun x hx => ?_,fun p _ => hz p⟩
  rw [end_coordinates D he ha (he.target _ (by linarith))]
  exact bend_outer _ hR (by linarith)

end Interpolation
end JSPPenrose.FixedProfileJet.ExhaustionData.BrayFold
