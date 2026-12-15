import JSPPenrose.ExteriorScalarSecond
import JSPPenrose.ExteriorHeightCorrection

/-! Sharp second-order inverse-radius decay for the height and second field. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000
namespace JSPPenrose.FixedProfileJet.Exterior
open Set Filter Metric Matrix Elliptic CoupledWarp AsymptoticEnd
open scoped Topology ContDiff RealInnerProductSpace Matrix.Norms.Elementwise

open EllipticPdes.Sobolev CompactFlatHessian

open Bornology

theorem partial_sub_far {f g : SpatialPoint → ℝ}
    (hf : ∀ᶠ x in cocompact SpatialPoint, DifferentiableAt ℝ f x)
    (hg : ∀ᶠ x in cocompact SpatialPoint, DifferentiableAt ℝ g x) (i : SpatialIndex) :
    partialD i (fun x => f x - g x) =ᶠ[cocompact SpatialPoint]
      (fun x => partialD i f x - partialD i g x) := by
  filter_upwards [hf,hg] with x hx hy
  unfold partialD
  rw [fderiv_fun_sub hx hy]
  rfl

theorem partial_sub_twice {f g : SpatialPoint → ℝ}
    (hf : ∀ᶠ x in cocompact SpatialPoint, ContDiffAt ℝ 2 f x)
    (hg : ∀ᶠ x in cocompact SpatialPoint, ContDiffAt ℝ 2 g x) (i j : SpatialIndex) :
    partialD i (partialD j (fun x => f x - g x)) =ᶠ[cocompact SpatialPoint]
      (fun x => partialD i (partialD j f) x - partialD i (partialD j g) x) := by
  have hi {u : SpatialPoint → ℝ} (h : ∀ᶠ x in cocompact SpatialPoint, ContDiffAt ℝ 2 u x) :
      ∀ᶠ x in cocompact SpatialPoint, DifferentiableAt ℝ (partialD j u) x :=
    h.mono fun _ hx => ((hx.fderiv_right (m:=1) (by norm_num)).clm_apply
      contDiffAt_const).differentiableAt one_ne_zero
  refine EventuallyEq.trans ?_ (partial_sub_far (hi hf) (hi hg) i)
  have he := partial_sub_far (hf.mono fun _ h => h.differentiableAt (by norm_num))
    (hg.mono fun _ h => h.differentiableAt (by norm_num)) j
  filter_upwards [far_nhds he] with x hx
  change partialD j (fun y => f y - g y) =ᶠ[𝓝 x]
    (fun y => partialD j f y - partialD j g y) at hx
  exact congrArg (fun L : SpatialPoint →L[ℝ] ℝ => L (spatialDirection i)) hx.fderiv_eq

theorem sharp_transfer {f g : SpatialPoint → ℝ} {B : ℝ} {n : ℕ}
    (hs : EndSmall n (fun x => f x - g x)) (hb : ∀ᶠ x in cocompact SpatialPoint, |g x| ≤ B/‖x‖^n) :
    ∀ᶠ x in cocompact SpatialPoint, |f x| ≤ (1+B)/‖x‖^n := by
  filter_upwards [small_bound hs,hb] with y hy hv
  rw [Real.norm_eq_abs,radial,Real.rpow_neg (norm_nonneg _),Real.rpow_natCast,← one_div] at hy
  rw [add_div]
  have hh := abs_add_le (f y - g y) (g y)
  rw [sub_add_cancel] at hh
  exact hh.trans (add_le_add hy hv)

theorem second_transfer {t z : SpatialPoint → ℝ} {A B C : ℝ}
    (ha : 0 < A) (hb : 0 < B) (hc : 0 < C)
    (ht : ∀ᶠ x in cocompact SpatialPoint, ContDiffAt ℝ 2 t x)
    (hz : ∀ᶠ x in cocompact SpatialPoint, ContDiffAt ℝ 2 z x)
    (hv : ∀ᶠ x in cocompact SpatialPoint, |t x| ≤ A * radial 1 x)
    (hd : ∀ᶠ x in cocompact SpatialPoint, ∀ i, |partialD i z x| ≤ B/‖x‖^2)
    (he : ∀ᶠ x in cocompact SpatialPoint, ∀ i j, |partialD i (partialD j z) x| ≤ C/‖x‖^3)
    (h₁ : ∀ i, EndSmall 2 (partialD i (fun x => t x - z x)))
    (h₂ : ∀ i j, EndSmall 3 (partialD i (partialD j (fun x => t x - z x)))) :
    DerivativeDecay 2 1 t := by
  have h₃ (i) := (h₁ i).congr (partial_sub_far (ht.mono fun _ h => h.differentiableAt (by norm_num))
    (hz.mono fun _ h => h.differentiableAt (by norm_num)) i)
  have h₄ (i j) := (h₂ i j).congr (partial_sub_twice ht hz i j)
  apply scalar_second ha (add_pos zero_lt_one hb) (add_pos zero_lt_one hc)
  refine ht.and (hv.and (Eventually.and ?_ ?_))
  · exact eventually_all.mpr fun i => sharp_transfer (n:=2)
      (by simpa using h₃ i) (hd.mono fun _ hx => hx i)
  exact eventually_all.mpr fun i => eventually_all.mpr fun j =>
    sharp_transfer (n:=3) (by simpa using h₄ i j) (he.mono fun _ hx => hx i j)

end JSPPenrose.FixedProfileJet.Exterior
