import JSPPenrose.CutEscapeLevel

/-! Truncating a competitor gains a positive amount on a strictly mean-convex end. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
namespace JSPPenrose.FixedProfileJet.ExhaustionData
open Bundle Manifold MeasureTheory Filter Set Metric
open scoped Topology ContDiff Manifold ENNReal NNReal

namespace Robinson.Cuts
open AMOuter.Minimum
open scoped RealInnerProductSpace
variable {X : Type*} [TopologicalSpace X] [T2Space X]
    [ChartedSpace (EuclideanHalfSpace 3) X] [IsManifold (𝓡∂ 3) ∞ X]
    {d D : SmoothInitialData X} {E K : Set X} {f g u v : X → ℝ} {x : X} {t a b ε : ℝ}
attribute [local instance] AMOuter.Minimum.minMeasurable AMOuter.Minimum.minBorel
local notation "C∞" => ContMDiff (𝓡∂ 3) 𝓘(ℝ, ℝ) ∞
local notation "∂₃" => mvfderiv (I := 𝓡∂ 3)

variable {η : X → ℝ} {e : AsymptoticEnd X}
open scoped Classical
namespace Escape
open SmoothInitialData

namespace Barrier
variable (h : Barrier d g)
include h

lemma nonnegative (x : X) : 0 ≤ gain d g x := by
  by_cases hx : x ∈ tsupport (rise g)
  · rw [h.gain_eq hx]
    exact mul_nonneg ((unit h.smooth).2 x).1 (h.mean x hx).le
  have hzero : rise g =ᶠ[𝓝 x] fun _ => 0 := by
    filter_upwards [(isClosed_tsupport (rise g)).isOpen_compl.mem_nhds hx] with y hy
    exact of_not_not fun hn => hy (subset_closure hn)
  have hw : w d g =ᶠ[𝓝 x] fun _ => 0 := hzero.mono fun y hy => by
    simp [w,Joint.weight,show rise g y = 0 from hy]
  rw [gain,scalarGreenIntegrand,mvfderiv_eq_of_eventuallyEq hw,mvfderiv_const,
    hw.eq_of_nhds,show speed d (rise g) x = 0 from BrayHalf.Diffuse.speed_zero d hzero]
  simp

omit h in
lemma truncated (hf : Admissible f) (hg : Barrier d g) :
    Admissible (splice (rise g) (fun _ => 0) f) := by
  have he := unit hg.smooth
  have hv : SmoothUnit (fun _ : X => 0) := ⟨contMDiff_const,fun _ => ⟨le_rfl,zero_le_one⟩⟩
  refine ⟨⟨(he.1.mul hv.1).add ((contMDiff_const.sub he.1).mul hf.unit.1),
    fun y => convex (he.2 y) (hv.2 y) (hf.unit.2 y)⟩,?_,?_⟩
  · have hs : splice (rise g) (fun _ => 0) f = fun x => (1 - rise g x) * f x := by
      ext x
      simp [splice]
    rw [hs]
    exact hf.compact.mul_left
  intro x hx
  have hn : x ∉ tsupport (rise g) := fun hy =>
    ((𝓡∂ 3).isInteriorPoint_iff_not_isBoundaryPoint _).mp (hg.away hy) hx
  filter_upwards [hf.face x hx,(isClosed_tsupport (rise g)).isOpen_compl.mem_nhds hn] with y hy hy'
  have hh : rise g y = 0 := of_not_not fun h' => hy' (subset_closure h')
  simp [splice,hh,hy]

lemma compare (hf : Admissible f) (x : X) :
    speed d (splice (rise g) (fun _ => 0) f) x + f x * gain d g x ≤
      speed d f x + d.scalarGreenIntegrand g (fun z => f z * w d g z) x := by
  have hv : SmoothUnit (fun _ : X => 0) := ⟨contMDiff_const,fun _ => ⟨le_rfl,zero_le_one⟩⟩
  have hb := blend_bound d (unit h.smooth) hv hf.unit x
  rw [show speed d (fun _ => 0) x = 0 from BrayHalf.Diffuse.speed_zero d (EventuallyEq.rfl : (fun _ : X => (0:ℝ)) =ᶠ[𝓝 x] _),
    zero_sub,abs_neg,abs_of_nonneg (hf.unit.2 x).1] at hb
  have ha : 0 ≤ w d g x :=
    div_nonneg ((unit h.smooth).2 x).1 (d.tangentNorm_nonneg _ _)
  have hn : - (speed d f x * speed d g x) ≤ ∂₃ f x (d.gradient g x) := by
    have hh := d.norm_derivative_le_gradientNorm_mul f x (d.gradient g x)
    rw [Real.norm_eq_abs] at hh
    exact (abs_le.mp hh).1
  have hp := mul_le_mul_of_nonneg_left hn ha
  rw [mul_neg,mul_comm (speed d f x),← mul_assoc,h.product] at hp
  rw [gain,product_green d h.w_smooth hf.unit.1]
  linarith only [hb,hp]

end Barrier
end Escape
end Robinson.Cuts

end JSPPenrose.FixedProfileJet.ExhaustionData
