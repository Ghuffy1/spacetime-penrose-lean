import JSPPenrose.BrayHalfSardFlat

/-! Scalar Morse–Sard by dimension descent on regular hypersurfaces. -/
noncomputable section
namespace JSPPenrose.BrayHalf
open MeasureTheory Filter Set Metric
open scoped Topology ENNReal NNReal RealInnerProductSpace
set_option maxHeartbeats 800000
open scoped ContDiff
open Function Module
namespace Sard

def CriticalNull (n : ℕ) : Prop :=
  ∀ (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E],
  finrank ℝ E ≤ n → ∀ {s U : Set E} {f : E → ℝ}, IsOpen U → s ⊆ U →
  ContDiffOn ℝ ∞ f U → (∀ y ∈ s, fderiv ℝ f y = 0) → volume (f '' s) = 0

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {s U V : Set E} {f g : E → ℝ}

theorem flatten {x : E} (hv : IsOpen V) (hx : x ∈ V) (hg : ContDiffOn ℝ ∞ g V)
    (hn : fderiv ℝ g x ≠ 0) :
    ∃ H : Submodule ℝ E, finrank ℝ H < finrank ℝ E ∧
      ∃ e : OpenPartialHomeomorph E E, x ∈ e.source ∧ e.source ⊆ V ∧
        ContDiffOn ℝ ∞ e.symm e.target ∧ ∀ z, g z = 0 → e z ∈ H := by
  let D := fderiv ℝ g x
  have hne : ∃ v, D v ≠ 0 := by
    by_contra! h
    exact hn (ContinuousLinearMap.ext h)
  obtain ⟨w,hw⟩ := hne
  let v := (D w)⁻¹ • w
  have hv' : D v = 1 := by rw [show v = _ from rfl,map_smul,smul_eq_mul,inv_mul_cancel₀ hw]
  let H := LinearMap.ker D.toLinearMap
  have hH : H ≠ ⊤ := by
    intro h
    have hm : v ∈ H := h.symm ▸ Submodule.mem_top
    exact one_ne_zero (hv'.symm.trans (show D v = 0 from hm))
  refine ⟨H,Submodule.finrank_lt hH,?_⟩
  let F := fun z => z + (g z - D z) • v
  have hF : ContDiffOn ℝ ∞ F V :=
    contDiffOn_id.add ((hg.sub D.contDiff.contDiffOn).smul contDiffOn_const)
  have hd : HasFDerivAt g D x :=
    (((hg _ hx).contDiffAt (hv.mem_nhds hx)).differentiableAt (by simp)).hasFDerivAt
  have hdF : HasFDerivAt F (ContinuousLinearEquiv.refl ℝ E : E →L[ℝ] E) x := by
    convert (hasFDerivAt_id (𝕜 := ℝ) x).add ((hd.sub D.hasFDerivAt).smul_const v) using 1
    · rfl
    · ext z
      simp
  let := FiniteDimensional.completeSpace ℝ E
  obtain ⟨e,he,hu,heq,_,hh⟩ := exists_smooth_local_inverse hv hF hx
    (ContinuousLinearEquiv.refl ℝ E) hdF
  refine ⟨e,he,hu,hh,fun z hz => ?_⟩
  change D (e z) = 0
  rw [heq]
  simp [F,hz,hv']

theorem regular_stratum {n : ℕ} (ih : CriticalNull n) (hd : finrank ℝ E ≤ n+1)
    (hu : IsOpen U) (hs : s ⊆ U) (hf : ContDiffOn ℝ ∞ f U)
    (hz : ∀ y ∈ s, fderiv ℝ f y = 0) :
    volume (f '' (s \ thin s)) = 0 := by
  let := FiniteDimensional.proper ℝ E
  apply null_image_of_local (HereditarilyLindelofSpace.isLindelof _)
  intro x hx
  have hnot := hx.2
  rw [thin,mem_ofPred_eq,not_and] at hnot
  replace hnot := hnot hx.1
  push Not at hnot
  obtain ⟨g,V,hv,hxv,hg,he,hn⟩ := hnot
  obtain ⟨H,hH,e,hex,hes,hei,heH⟩ :=
    flatten (hu.inter hv) (show x ∈ U ∩ V from ⟨hs hx.1,hxv⟩)
      (hg.mono inter_subset_right) hn
  let T := H.subtypeL ⁻¹' e.target
  let j := e.symm ∘ H.subtypeL
  have ht : IsOpen T := e.open_target.preimage H.subtypeL.continuous
  have hj : ContDiffOn ℝ ∞ j T :=
    hei.comp H.subtypeL.contDiff.contDiffOn (fun _ h => h)
  have hu' : MapsTo j T U := fun _ h => (hes (e.map_target h)).1
  let W := T ∩ j ⁻¹' s
  have hk : ∀ y ∈ W, fderiv ℝ (f ∘ j) y = 0 := by
    intro y hy
    have h₁ := ((hj _ hy.1).contDiffAt (ht.mem_nhds hy.1)).differentiableAt (by simp)
    have h₂ := ((hf _ (hu' hy.1)).contDiffAt (hu.mem_nhds (hu' hy.1))).differentiableAt
      (by simp)
    rw [fderiv_comp y h₂ h₁,hz _ hy.2,ContinuousLinearMap.zero_comp]
  have hnull := ih H (by omega) ht inter_subset_left (hf.comp hj hu') hk
  refine ⟨e.source,e.open_source.mem_nhds hex,measure_mono_null ?_ hnull⟩
  rintro _ ⟨z,⟨hzs,hze⟩,rfl⟩
  let y : H := ⟨e z,heH z (he z hzs.1)⟩
  have hy : j y = z := e.left_inv hze
  exact ⟨y,⟨e.map_source hze,show j y ∈ s by rw [hy]; exact hzs.1⟩,congrArg f hy⟩

theorem critical_null (n : ℕ) : CriticalNull n := by
  induction n with
  | zero =>
    intro E _ _ _ hd s U f hu hs hf hz
    exact flat_null hd hu hs hf hz
  | succ n ih =>
    intro E _ _ _ hd s U f hu hs hf hz
    have hfinal := flat_null hd hu hs hf hz
    have descend (m : ℕ) :
        volume (f '' ((thin^[m]) s)) = 0 → volume (f '' s) = 0 := by
      induction m with
      | zero => exact fun h => h
      | succ m hm =>
        intro h
        apply hm
        let t := (thin^[m]) s
        have ht : t ⊆ s := thin_sub _
        have hbad := regular_stratum ih hd hu (ht.trans hs) hf (fun y hy => hz y (ht hy))
        rw [iterate_succ_apply'] at h
        apply measure_mono_null _ (measure_union_null hbad h)
        rintro _ ⟨x,hx,rfl⟩
        by_cases hy : x ∈ thin t
        · exact Or.inr ⟨x,hy,rfl⟩
        exact Or.inl ⟨x,⟨hx,hy⟩,rfl⟩
    exact descend (n+1) hfinal

theorem critical_values (hu : IsOpen U) (hf : ContDiffOn ℝ ∞ f U) :
    volume (f '' {x ∈ U | fderiv ℝ f x = 0}) = 0 :=
  critical_null _ E le_rfl hu (fun _ hx => hx.1) hf fun _ hx => hx.2

end Sard
end JSPPenrose.BrayHalf

