import JSPPenrose.AMOuterPinPanel

/-! Directional mean-value formula for the affine sections of inverse graph patches. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000
namespace JSPPenrose.AMOuter.Curvature

open Filter Set Metric Higher
open scoped Topology ContDiff
namespace Pinning

open Sheets
variable {p z q v : SpatialPoint} {e : I} {s t R : ℝ} {g a : Field}

theorem flat_line (e : I) (q z v : SpatialPoint) (u : ℝ) :
    flat e (q + u • v - z) = flat e (q-z) + u • flat e v := by
  ext i
  by_cases h : i = e <;> simp [flat_apply,h] <;> ring

def rate (e : I) (s : ℝ) (g : Field) (v w : SpatialPoint) :=
  v e - s * fderiv ℝ g w (flat e v)

theorem section_rate (e : I) (s : ℝ)
    (h : DifferentiableAt ℝ g (flat e (q + t • v - z))) :
    HasDerivAt (fun u : ℝ => sectionHeight e s z g (q + u • v))
      (rate e s g v (flat e (q + t • v - z))) t := by
  rw [flat_line] at h
  have hh := h.hasFDerivAt.comp_hasDerivAt t (hasDerivAt_add_smul (flat e (q-z)) (flat e v) t)
  have h₁ : HasDerivAt (fun u : ℝ => q e + u * v e - z e) (v e) t := by
    simpa using (((hasDerivAt_id' t).mul_const (v e)).const_add (q e)).sub_const (z e)
  simp only [rate,sectionHeight,flat_line,PiLp.sub_apply,PiLp.add_apply,PiLp.smul_apply,smul_eq_mul]
  exact h₁.sub (hh.const_mul s)

theorem rate_center (e : I) (s : ℝ) (h : Germ g 0) (v p : SpatialPoint) :
    rate e s g v 0 = fderiv ℝ (sectionHeight e s p g) p v := by
  have hh := section_rate (q:=p) (v:=v) (z:=p) (t:=0) (g:=g) e s
    (by simp only [zero_smul,add_zero,sub_self,flat_zero]; exact h.diff)
  have he := (section_smooth e s p h).diff.hasFDerivAt
  have h₁ : HasFDerivAt (sectionHeight e s p g) (fderiv ℝ (sectionHeight e s p g) p)
      (p + (0:ℝ) • v) := by simpa only [zero_smul,add_zero]
  have h₂ := h₁.comp_hasDerivAt 0 (hasDerivAt_add_smul p v 0)
  simpa only [zero_smul,add_zero,sub_self,flat_zero] using hh.unique h₂

theorem section_mvt (e : I) (s : ℝ) (ht : 0 < t)
    (hg : ∀ w ∈ ball 0 R, Germ g w)
    (hb : ∀ u ∈ Icc 0 t, flat e (q + u • v - z) ∈ ball 0 R) :
    ∃ u ∈ Ioo 0 t, rate e s g v (flat e (q + u • v - z)) =
      (sectionHeight e s z g (q + t • v) - sectionHeight e s z g q) / t := by
  let F := fun u : ℝ => sectionHeight e s z g (q + u • v)
  let G := fun u : ℝ => rate e s g v (flat e (q + u • v - z))
  have hd (u) (hu : u ∈ Icc 0 t) : HasDerivAt F (G u) u :=
    section_rate e s (hg _ (hb u hu)).diff
  have hc : ContinuousOn F (Icc 0 t) :=
    fun u hu => (hd u hu).continuousAt.continuousWithinAt
  obtain ⟨u,hu,he⟩ := exists_hasDerivAt_eq_slope F G ht hc
    (fun w hw => hd w (Ioo_subset_Icc_self hw))
  exact ⟨u,hu,by simpa only [F,G,zero_smul,add_zero,sub_zero] using he⟩

end Pinning

end JSPPenrose.AMOuter.Curvature
