import JSPPenrose.AMOuterWallSeparate
import JSPPenrose.GlobalPhysicalDefiningFunction
import JSPPenrose.BendCutoff

/-! Smooth phase truncation with trace cost supported in a shrinking physical collar. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 450000
namespace JSPPenrose.FixedProfileJet.ExhaustionData
open Bundle Manifold MeasureTheory Filter Set Metric
open scoped Topology ContDiff Manifold ENNReal NNReal


open Exterior
open scoped RealInnerProductSpace Matrix.Norms.Elementwise
namespace AMOuter
open SupportGap

namespace Minimum
variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
    [IsManifold (𝓡∂ 3) ∞ M] [T2Space M]
    {D : SmoothInitialData M} {c : SmoothCoordinateChart M} {E T S K : Set M} {p : M}
    {u v f g F a b η ψ : M → ℝ} {α β ν m δ ε L C B : ℝ}
attribute [local instance] minMeasurable minBorel
local notation "C∞" => ContMDiff (𝓡∂ 3) 𝓘(ℝ,ℝ) ∞
open JSPPenrose.AMOuter SmoothInitialData

namespace Wall
open Robinson.Cuts
local notation "V" => SpatialPoint
local notation "dV" => (volume : Measure SpatialPoint)
variable {z : BoundaryPoint M} {x y : SpatialPoint} {R r t s : ℝ} {U W : Set SpatialPoint}
    {A : ℝ} {χ : SpatialPoint → ℝ} {G : ℕ → M → ℝ} {κ : ℕ → ℝ}

structure Height (z : BoundaryPoint M) (u : M → ℝ) : Prop where
  smooth : C∞ u
  vanish : ∀ p ∈ (𝓡∂ 3).boundary M, u p = 0
  pos : ∀ p ∈ (𝓡∂ 3).interior M, 0 < u p
  controls : ∀ᶠ p in 𝓝 z.val, BoundaryPoint.height z p ≤ u p

theorem height_exists (D : SmoothInitialData M) (e : AsymptoticEnd M) (z : BoundaryPoint M) :
    ∃ u : M → ℝ, Height z u := by
  obtain ⟨f,hf,hn,hz,hp,_⟩ := D.exists_positive_physical_defining_function e
  obtain ⟨g,hg,hh⟩ := Hopf.choose_height D z
  refine ⟨fun y => f y + g y,hf.add hg.smooth,?_,?_,?_⟩
  · intro y hy
    rw [(hz y).mpr hy,hg.vanish ⟨y,hy⟩,add_zero]
  · exact fun y hy => add_pos_of_pos_of_nonneg (hp y hy) (hg.nonneg y)
  exact hh.mono fun y hy => hy.trans (le_add_of_nonneg_left (hn y))

def rise (t x : ℝ) := Real.smoothTransition (x / t - 1)
def fade (u : M → ℝ) (t : ℝ) : M → ℝ := rise t ∘ u

theorem rise_smooth (t : ℝ) : ContDiff ℝ ∞ (rise t) :=
  Real.smoothTransition.contDiff.comp ((contDiff_id.div_const t).sub contDiff_const)

theorem Height.unit (h : Height z u) (t : ℝ) : SmoothUnit (fade u t) :=
  ⟨(rise_smooth t).contMDiff.comp h.smooth,fun _ =>
    ⟨Real.smoothTransition.nonneg _,Real.smoothTransition.le_one _⟩⟩

theorem Height.face (h : Height z u) (ht : 0 < t) (p : M) (hp : p ∈ (𝓡∂ 3).boundary M) :
    fade u t =ᶠ[𝓝 p] fun _ => 0 := by
  filter_upwards [h.smooth.continuous.continuousAt.eventually_lt_const
    ((h.vanish _ hp).trans_lt ht)] with y hy
  exact Real.smoothTransition.zero_of_nonpos (sub_nonpos.mpr ((div_le_one ht).mpr hy.le))

theorem fade_one (ht : 0 < t) (hp : 2*t ≤ u p) : fade u t p = 1 := by
  apply Real.smoothTransition.one_of_one_le
  rw [le_sub_iff_add_le,le_div_iff₀ ht]
  simpa only [one_add_one_eq_two] using hp

theorem Height.off (h : Height z u) (D : SmoothInitialData M) (ht : 0 < t)
    (hp : 2*t < u p) : speed D (fade u t) p = 0 :=
  speed_zero D ((h.smooth.continuous.continuousAt.eventually_const_lt hp).mono
    fun _ hy => fade_one ht hy.le)

theorem rise_slope (ht : 0 < t) (hb : ∀ s, |deriv Real.smoothTransition s| ≤ B)
    (s : ℝ) : |deriv (rise t) s| ≤ B/t := by
  have hh : HasDerivAt (fun x : ℝ => x/t-1) (1/t) s :=
    ((hasDerivAt_id' s).div_const t).sub_const 1
  have hd := ((show ContDiff ℝ ∞ Real.smoothTransition from
    Real.smoothTransition.contDiff).differentiable (by simp) (s/t-1)).hasDerivAt
  rw [show deriv (rise t) s = deriv Real.smoothTransition (s/t-1)*(1/t)
    from (hd.comp s hh).deriv,abs_mul,abs_of_pos (one_div_pos.mpr ht),
    ← mul_div_assoc,mul_one]
  exact div_le_div_of_nonneg_right (hb _) ht.le

theorem Height.bound (h : Height z u) (D : SmoothInitialData M) (hk : IsCompact K) :
    ∃ C > (0:ℝ), ∀ p ∈ K, ∀ t > (0:ℝ), speed D (fade u t) p ≤ C/t := by
  obtain ⟨B,hB,hb⟩ := RestCorrection.transition_bound
  obtain ⟨L,hl⟩ := hk.exists_bound_of_continuousOn (speed_cont D h.smooth).continuousOn
  refine ⟨B*(|L|+1),by positivity,?_⟩
  intro y hy t ht
  rw [fade,speed_scalar D (rise_smooth t) h.smooth,← div_mul_eq_mul_div]
  apply mul_le_mul (rise_slope ht hb _) _ (speed_nonneg D _ _) (by positivity)
  exact (le_abs_self _).trans ((show |speed D u y| ≤ L from hl y hy).trans ((le_abs_self L).trans (le_add_of_nonneg_right one_pos.le)))

end Wall

end Minimum
end AMOuter
end JSPPenrose.FixedProfileJet.ExhaustionData
