import JSPPenrose.SegmentRemainder

/-! The residual carries the complete affine moments of the source and depends only on them. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 300000
namespace JSPPenrose.RestCorrection.Source
open MeasureTheory Filter Set Metric
open scoped RealInnerProductSpace
open scoped Topology ContDiff ENNReal NNReal

local notation "E" => SpatialPoint
local notation "I" => SpatialIndex
local notation "∂ₑ" => partialDerivative

variable (f g : Source)

theorem coord_integrable (i : I) : Integrable (fun x => x i * f x) :=
  f.test_integrable (smooth_component i).continuous

theorem flux_integral (i : I) :
    (∫ x, f.flux g i x) = f.total * g.moment i - f.moment i * g.total := by
  have a : f.flux g i = fun x => f.total * (x i * g x) - f.moment i * g x := by
    funext x
    unfold flux
    ring
  rw [a,integral_sub ((g.coord_integrable i).const_mul _) (g.integrable.const_mul _),
    integral_const_mul,integral_const_mul]
  rfl

theorem flux_first_integral (i j : I) :
    (∫ x, x i * ∂ₑ j (f.flux g j) x) = if j = i then -(∫ x, f.flux g j x) else 0 := by
  rw [compact_ibp (smooth_component i) (f.flux_smooth g j) (f.flux_compact g j) j]
  by_cases h : j = i <;> simp [partial_coord,h]

theorem remainder_moment (h : g.total = 1) (i : I) :
    (f.remainder g).moment i = f.moment i := by
  have hi (j : I) : Integrable (fun x => x i * ∂ₑ j (f.flux g j) x) := by
    let a : Source := ⟨_,smooth_partial (f.flux_smooth g j) j,
      (f.flux_compact g j).fderiv_apply ℝ (spatialDirection j)⟩
    exact a.coord_integrable i
  have he : (fun x => x i * f.remainder g x) =
      fun x => f.total * (x i * g x) + ∑ j, x i * ∂ₑ j (f.flux g j) x := by
    funext x
    simp only [remainder,remainderField,← Finset.mul_sum]
    ring
  unfold moment
  rw [he, integral_add ((g.coord_integrable i).const_mul _)
    (integrable_finsetSum _ fun j _ => hi j),
    integral_finsetSum _ fun j _ => hi j,integral_const_mul]
  simp_rw [flux_first_integral]
  rw [Finset.sum_ite_eq' _ i,ite_eq_left (Finset.mem_univ _),flux_integral,h]
  unfold moment
  ring

theorem remainder_eq_of_moments {f₁ f₂ : Source} (hm : f₁.total = f₂.total)
    (hv : ∀ i, f₁.moment i = f₂.moment i) :
    (f₁.remainder g).fn = (f₂.remainder g).fn := by
  funext x
  have he (i : I) : f₁.flux g i = f₂.flux g i := by
    funext z
    simp only [flux,hm,hv]
  simp only [remainder,remainderField,he,hm]

theorem remainder_zero (hm : f.total = 0) (hv : ∀ i, f.moment i = 0) :
    (f.remainder g).fn = fun _ => 0 := by
  funext x
  have he (i : I) : f.flux g i = fun _ => 0 := by
    funext z
    simp [flux,hm,hv]
  simp [remainder,remainderField,he,hm]

end JSPPenrose.RestCorrection.Source
