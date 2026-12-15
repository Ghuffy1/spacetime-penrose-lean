import JSPPenrose.AMOuterPlates

/-! Slicing a transverse graph by the original horizontal plane. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000
namespace JSPPenrose.AMOuter.Curvature

open Filter Set Metric
open scoped Topology ContDiff
namespace Sheets

variable {E : Set SpatialPoint} {B : ℕ → Set SpatialPoint} {p z : SpatialPoint}
    {A C : Seq} {a b c : Field} {x y : ℕ → SpatialPoint}
    {i j u v : ℕ → ℕ} {e l : I} {r R ρ s α δ : ℝ}
    {d : SpatialPoint →L[ℝ] ℝ}

variable {g : Field} {q w : SpatialPoint}

def flat (e : I) (z : SpatialPoint) := z - z e • spatialDirection e

theorem direction_entry (e i : I) : spatialDirection e i = eye i e := by
  simp [spatialDirection,EuclideanSpace.single,PiLp.single_apply,eye,eq_comm]

theorem flat_apply (e : I) (z : SpatialPoint) (i : I) :
    flat e z i = if i = e then 0 else z i := by
  by_cases h : i = e <;> simp [flat,direction_entry,h,eye]

theorem flat_zero (e : I) : flat e 0 = 0 := by simp [flat]

theorem flat_sub (e : I) (z w : SpatialPoint) : flat e (z-w) = flat e z - flat e w := by
  ext i
  by_cases h : i = e <;> simp [flat_apply,h]

theorem flat_norm (e : I) (z : SpatialPoint) : ‖flat e z‖ ≤ ‖z‖ := by
  apply le_of_sq_le_sq _ (norm_nonneg _)
  rw [EuclideanSpace.norm_sq_eq,EuclideanSpace.norm_sq_eq]
  exact Finset.sum_le_sum fun i _ => by
    by_cases h : i = e <;> simp [flat_apply,h,sq_nonneg]

theorem flat_dist (e : I) (z w : SpatialPoint) : dist (flat e z) (flat e w) ≤ dist z w := by
  rw [dist_eq_norm,dist_eq_norm,← flat_sub]
  exact flat_norm e _

theorem flat_smooth (e : I) : ContDiff ℝ ∞ (flat e) :=
  contDiff_id.sub ((EuclideanSpace.proj (𝕜:=ℝ) e).contDiff.smul contDiff_const)

def sectionHeight (e : I) (s : ℝ) (p : SpatialPoint) (g : Field) : Field :=
  fun z => (z-p) e - s * g (flat e (z-p))

theorem section_centre (e : I) (s : ℝ) (p : SpatialPoint) (h : g 0 = 0) :
    sectionHeight e s p g p = 0 := by simp [sectionHeight,flat_zero,h]

theorem section_line (p : SpatialPoint) (h : g 0 = 0) (e : I) (s t : ℝ) :
    sectionHeight e s p g (p + t • spatialDirection e) = t := by
  have he : flat e (t • spatialDirection e) = 0 := by
    ext i
    by_cases hi : i = e <;> simp [flat_apply,direction_entry,eye,hi]
  simp [sectionHeight,he,direction_entry,eye,h]

theorem section_smooth (e : I) (s : ℝ) (p : SpatialPoint) (h : Germ g 0) :
    Germ (sectionHeight e s p g) p := by
  have hv : ContDiff ℝ ∞ (fun z => (z-p) e) :=
    (EuclideanSpace.proj (𝕜:=ℝ) e).contDiff.comp (contDiff_id.sub contDiff_const)
  have hw : ContDiff ℝ ∞ (fun z => flat e (z-p)) :=
    (flat_smooth e).comp (contDiff_id.sub contDiff_const)
  have hn : Tendsto (fun z => flat e (z-p)) (𝓝 p) (𝓝 0) := by
    simpa only [sub_self,flat_zero] using hw.continuous.tendsto p
  filter_upwards [hn.eventually h] with z hz
  exact hv.contDiffAt.sub (contDiffAt_const.mul (hz.comp z hw.contDiffAt))

theorem section_pd (e : I) (s : ℝ) (p : SpatialPoint) (h : Germ g 0) (h0 : g 0 = 0) :
    pd e (sectionHeight e s p g) p = 1 := by
  have hd : DifferentiableAt ℝ (sectionHeight e s p g)
      (p + (0:ℝ) • spatialDirection e) := by simpa using (section_smooth e s p h).diff
  have hh := HasDerivAt.comp_line hd
  simp only [section_line p h0,zero_smul,add_zero] at hh
  exact hh.unique (hasDerivAt_id _)

theorem section_project (e : I) (s : ℝ) (x z : SpatialPoint) (g : Field) :
    project e (sectionHeight e s x g) z =
      x + flat e (z-x) + (s * g (flat e (z-x))) • spatialDirection e := by
  rw [project,sectionHeight,sub_smul]
  unfold flat
  abel

end Sheets

end JSPPenrose.AMOuter.Curvature
