import JSPPenrose.ExteriorSlowComponents

/-! Build a normalized first jet from ordinary derivative bounds, including the zero and subradial spatial scales. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000
namespace JSPPenrose.FixedProfileJet.Exterior
open Set Filter Metric Matrix Elliptic CoupledWarp AsymptoticEnd
open scoped Topology ContDiff RealInnerProductSpace Matrix.Norms.Elementwise

open EllipticPdes.Sobolev CompactFlatHessian Bornology

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  {d : SpatialPoint → ℝ} {p q : ℝ}
variable {f : SpatialPoint → E} {g : SpatialPoint → F}
  {a : E} {b : F}

theorem EndSmall.instant (h : EndSmall p f)
    (hd : ∀ᶠ x in cocompact SpatialPoint, DifferentiableAt ℝ f x) :
    SlowRate (fun _ => 0) p f := by
  refine SlowRate.of_slope h hd (fun i => ?_)
  simp [EndSmall]

theorem EndSmall.under_radius (h : EndSmall (p+1) f)
    (hd : ∀ᶠ x in cocompact SpatialPoint, |d x| ≤ ‖x‖) :
    EndSmall p (fun x => d x • f x) := by
  apply small_iff.mpr
  refine squeeze_zero' (Eventually.of_forall fun _ =>
    mul_nonneg (Real.rpow_nonneg (norm_nonneg _) _) (norm_nonneg _)) ?_ (small_iff.mp h)
  filter_upwards [hd,tendsto_norm_cocompact_atTop.eventually_gt_atTop 0] with x hx hx₀
  rw [norm_smul,Real.norm_eq_abs,Real.rpow_add hx₀,Real.rpow_one,mul_assoc]
  gcongr

theorem SlowRate.radial (h : EndSmall p f)
    (hd : ∀ᶠ x in cocompact SpatialPoint, |d x| ≤ ‖x‖)
    (hf : ∀ᶠ x in cocompact SpatialPoint, DifferentiableAt ℝ f x)
    (hv : ∀ i, EndSmall (p+1) (fun x => fderiv ℝ f x (spatialDirection i))) :
    SlowRate d p f :=
  SlowRate.of_slope h hf (fun i => (hv i).under_radius hd)

theorem SlowJet.radial (h : Tendsto f (cocompact SpatialPoint) (𝓝 a))
    (hd : ∀ᶠ x in cocompact SpatialPoint, |d x| ≤ ‖x‖)
    (hf : ∀ᶠ x in cocompact SpatialPoint, DifferentiableAt ℝ f x)
    (hv : ∀ i, EndSmall 1 (fun x => fderiv ℝ f x (spatialDirection i))) :
    SlowJet d (fun _ => f) a := by
  refine ⟨h,hf,fun i => ?_⟩
  have h₁ := hv i
  rw [← zero_add (1:ℝ)] at h₁
  simpa only [EndSmall,Real.rpow_zero,one_smul] using h₁.under_radius hd

theorem EndSmall.axis (i : SpatialIndex)
    (h : EndSmall p (fderiv ℝ f)) :
    EndSmall p (fun x => fderiv ℝ f x (spatialDirection i)) :=
  h.mono (Eventually.of_forall fun x => (fderiv ℝ f x).unit_le_opNorm _ (unit_direction i).le)

end JSPPenrose.FixedProfileJet.Exterior
