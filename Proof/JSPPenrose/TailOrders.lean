import JSPPenrose.SphereFluxLimits

/-! Power estimates at spatial infinity and over coordinate spheres. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 360000
namespace JSPPenrose.RestCorrection
open MeasureTheory Filter Set Metric Asymptotics
open scoped RealInnerProductSpace Matrix.Norms.Elementwise
open scoped Topology ContDiff ENNReal NNReal

local notation "E" => SpatialPoint
local notation "I" => SpatialIndex
local notation "∂ₑ" => partialDerivative


variable {a s : ℝ} {f g : E → ℝ}

def radialRate (a : ℝ) (x : E) := ‖x‖ ^ (-a)

theorem TailOrder.to_order (h : TailOrder a f) :
    f =O[cocompact E] radialRate a := by
  obtain ⟨C,_,r,_,hr⟩ := h
  apply IsBigO.of_bound C
  filter_upwards [tendsto_norm_cocompact_atTop.eventually_gt_atTop r] with x hx
  rw [radialRate,Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg x) (-a))]
  exact hr x hx

theorem TailOrder.of_order (h : f =O[cocompact E] radialRate a) :
    TailOrder a f := by
  obtain ⟨C,hc,hb⟩ := h.exists_nonneg
  obtain ⟨K,hK,hf⟩ := mem_cocompact.mp hb.bound
  obtain ⟨r,_,hr⟩ := hK.isBounded.exists_pos_norm_le
  refine ⟨C,hc,max 1 r,le_max_left _ _,?_⟩
  intro x hx
  have hp := hf (show x ∈ Kᶜ from fun h => (hr x h).not_gt ((le_max_right _ _).trans_lt hx))
  change ‖f x‖ ≤ C * ‖radialRate a x‖ at hp
  rwa [radialRate,Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg x) (-a))] at hp

theorem TailOrder.sum {J : Type*} {u : Finset J} {v : J → E → ℝ}
    (h : ∀ i, TailOrder a (v i)) : TailOrder a (fun x => ∑ i ∈ u, v i x) :=
  of_order (order_sum fun i => (h i).to_order)

theorem TailOrder.sub (h : TailOrder a f) (k : TailOrder a g) :
    TailOrder a (fun x => f x - g x) :=
  of_order (h.to_order.sub k.to_order)

theorem TailOrder.agree (h : TailOrder a f) (e : ∀ x, f x = g x) :
    TailOrder a g :=
  of_order (h.to_order.congr e (fun _ => rfl))

theorem TailOrder.scale (h : TailOrder a f) (c : ℝ) :
    TailOrder a (fun x => c * f x) := of_order (h.to_order.const_mul_left c)

theorem TailOrder.radial (h : TailOrder a f) (i : I) :
    TailOrder a (fun x => f x * (x i / ‖x‖)) := by
  apply of_order
  apply order_mul_bounded h.to_order
  apply IsBigO.of_bound 1
  filter_upwards [tendsto_norm_cocompact_atTop.eventually_gt_atTop (0:ℝ)] with x hx
  simpa using norm_radialCoordinate_le hx i

end JSPPenrose.RestCorrection
