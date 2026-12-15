import JSPPenrose.AMOuterFoldChart

/-! Fixed-time translations in the collar have identity coordinate differential. -/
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

def move (C : OpenPartialHomeomorph (ℝ × S) M) (f : ℝ → ℝ) (p : M) :=
  C (f (C.symm p).1,(C.symm p).2)

def slide (C : OpenPartialHomeomorph (ℝ × S) M) (a : ℝ) := move C (fun s => s+a)

theorem deriv_shift (a : ℝ) (x : V) :
    fderiv ℝ (shift a) x = ContinuousLinearMap.id ℝ V :=
  ((hasFDerivAt_id x).add_const (a • e₀)).fderiv

theorem smooth_shift (a : ℝ) : ContDiff ℝ ∞ (shift a) := contDiff_id.add contDiff_const

theorem smooth_retime (hf : ContDiff ℝ ∞ f) : ContDiff ℝ ∞ (retime f) := by
  have hh : ContDiff ℝ ∞ (fun x : V => x 0) := (EuclideanSpace.proj (𝕜:=ℝ) (0 : SpatialIndex)).contDiff
  exact contDiff_id.add (((hf.comp hh).sub hh).smul contDiff_const)

variable (B : FoldBox D g r C)
include B

theorem move_eq (b : S) (hp : p ∈ (B.localChart b).chart.source) (f : ℝ → ℝ) :
    move C f =ᶠ[𝓝 p] step (B.localChart b) (retime f) := by
  filter_upwards [(B.localChart b).chart.open_source.eventually_mem hp] with q hq
  change move C f q = (B.localChart b).chart.symm (setTime (f ((B.localChart b).chart q 0))
    ((B.localChart b).chart q))
  rw [B.inverse_setTime b ((B.localChart b).chart.map_source hq),B.chart_value b hq,
    B.time_eq hq.1]
  have he : C.symm q ∈ (productChart b).source := hq.2
  change move C f q = C (f (C.symm q).1,((productChart b).symm (productChart b (C.symm q))).2)
  rw [(productChart b).left_inv he]
  rfl

theorem slide_eq (b : S) (hp : p ∈ (B.localChart b).chart.source) (a : ℝ) :
    slide C a =ᶠ[𝓝 p] step (B.localChart b) (shift a) := by
  have he := B.move_eq b hp (fun t => t+a)
  rwa [show retime (fun t => t+a) = shift a from funext (plus_shift a)] at he

theorem slide_target (b : S) (hp : p ∈ (B.localChart b).chart.source)
    (ht : g p + a ∈ Ioo (-r) r) :
    shift a ((B.localChart b).chart p) ∈ (B.localChart b).chart.target := by
  rw [← plus_shift]
  exact B.target_setTime b ((B.localChart b).chart.map_source hp)
    (by rw [B.chart_value b hp]; exact ht)

theorem slide_zero (hp : p ∈ C.target) : slide C 0 p = p := by
  simp only [slide,move,add_zero,Prod.mk.eta,C.right_inv hp]

end AMOuter.FoldBox
end JSPPenrose.FixedProfileJet.ExhaustionData
