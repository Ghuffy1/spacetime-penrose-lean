import JSPPenrose.AMOuterFoldNormal

/-! The sign change in the first coordinate acts isometrically on each frozen coefficient matrix. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 500000
namespace JSPPenrose.FixedProfileJet.ExhaustionData
open Bundle Manifold MeasureTheory Filter Set Metric
open scoped Topology ContDiff Manifold ENNReal NNReal

namespace AMOuter.FoldBox

universe u v
variable {M : Type u} [TopologicalSpace M] [T2Space M]
    [ChartedSpace (EuclideanHalfSpace 3) M] [IsManifold (𝓡∂ 3) ∞ M]
    {S : Type v} [TopologicalSpace S] [ChartedSpace SurfacePoint S] [IsManifold (𝓡 2) ∞ S]
    {C : OpenPartialHomeomorph (ℝ × S) M} {g : M → ℝ} {D : SmoothInitialData M}
    {f : ℝ → ℝ} {r a s t : ℝ} {p : M} {b z : S} {x y w : SpatialPoint}

open NormalCollarChart
open scoped RealInnerProductSpace Matrix.Norms.Elementwise
local notation "I₃" => (𝓡∂ 3)
local notation "I₂" => (𝓡 2)
local notation "I₁" => 𝓘(ℝ,ℝ)
local notation "P₃" => ModelWithCorners.prod 𝓘(ℝ,ℝ) (𝓡 2)
local notation "E₃" => 𝓘(ℝ,SpatialPoint)
local notation "V" => SpatialPoint
local notation "e₀" => spatialDirection 0

open Robinson.SmoothFlow

def reflectTime (s : ℝ) : ℝ := -s

def reversal : V →L[ℝ] V := ContinuousLinearMap.id ℝ V -
    (2:ℝ) • (EuclideanSpace.proj (𝕜:=ℝ) (0:SpatialIndex)).smulRight e₀

theorem reversal_apply (v : V) : reversal v = v - (2 * v 0) • e₀ := by
  simp only [reversal,ContinuousLinearMap.sub_apply,ContinuousLinearMap.id_apply,
    ContinuousLinearMap.smul_apply,ContinuousLinearMap.smulRight_apply,smul_smul]
  rfl

theorem retime_reflect : retime reflectTime = reversal := by
  ext x : 1
  rw [reversal_apply,retime,setTime,shift,reflectTime,show -x 0-x 0 = -(2*x 0) by ring,
    neg_smul,sub_eq_add_neg]

theorem reflect_diff (x : V) : fderiv ℝ (retime reflectTime) x = reversal := by
  rw [retime_reflect]
  exact reversal.hasFDerivAt.fderiv

theorem reflect_smooth : ContDiff ℝ ∞ (retime reflectTime) := by
  rw [retime_reflect]
  exact reversal.contDiff

theorem reflect_even (h : f (-(x 0)) = f (x 0)) :
    retime f (retime reflectTime x) = retime f x := by
  rw [retime,retime_zero,reflectTime,h]
  exact twice_time _ _ _

theorem reflect_mem (h : s ∈ Ioo (-r) r) : reflectTime s ∈ Ioo (-r) r :=
  ⟨neg_lt_neg h.2,by change -s < r; linarith only [h.1]⟩

variable (B : FoldBox D g r C)
include B

theorem target_reflect (b : S) (hx : x ∈ (B.localChart b).chart.target) :
    retime reflectTime x ∈ (B.localChart b).chart.target :=
  B.target_setTime b hx (reflect_mem (B.chart_range b hx))

theorem reversal_inner (hg : ContMDiff I₃ I₁ ∞ g) (b : S)
    (hx : x ∈ (B.localChart b).chart.target) (v w : V) :
    form (B.localChart b) D x (reversal v) (reversal w) = form (B.localChart b) D x v w := by
  have he : form (B.localChart b) D x v e₀ = form (B.localChart b) D x e₀ v := by
    rw [form_at,form_at,D.metric.symm]
  simp only [reversal_apply,map_sub,ContinuousLinearMap.sub_apply,map_smul,smul_eq_mul,
    ContinuousLinearMap.smul_apply,he,B.normal_inner hg b hx,
    show e₀ 0 = 1 by simp [spatialDirection]]
  ring

end AMOuter.FoldBox
end JSPPenrose.FixedProfileJet.ExhaustionData
