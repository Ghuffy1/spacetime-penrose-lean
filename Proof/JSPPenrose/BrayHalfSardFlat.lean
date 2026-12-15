import JSPPenrose.LocalSmoothInverse
import Mathlib.Topology.MetricSpace.HausdorffDimension
import Mathlib.Analysis.Normed.Module.HahnBanach
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! The flat stratum of the scalar Morse–Sard theorem. Repeatedly discard points
that lie on a smooth hypersurface containing the stratum. Each step gains one
order in the local estimate for the variation of a critical function. -/
noncomputable section
namespace JSPPenrose.BrayHalf
open MeasureTheory Filter Set Metric
open scoped Topology ENNReal NNReal RealInnerProductSpace
set_option maxHeartbeats 800000
open scoped ContDiff
open Function Module
namespace Sard

theorem null_image_of_local {X : Type*} [TopologicalSpace X] {s : Set X} {f : X → ℝ}
    (hs : IsLindelof s)
    (h : ∀ x ∈ s, ∃ U ∈ 𝓝 x, volume (f '' (s ∩ U)) = 0) : volume (f '' s) = 0 := by
  choose U hU hv using h
  obtain ⟨t,ht,hc⟩ := hs.elim_nhds_subcover' U hU
  apply measure_mono_null (t := ⋃ p ∈ t, f '' (s ∩ U p.val p.property)) _ (by
    exact (measure_biUnion_null_iff ht).mpr fun p _ => hv _ _)
  rintro _ ⟨x,hx,rfl⟩
  obtain ⟨p,hp,hxp⟩ := mem_iUnion₂.mp (hc hx)
  exact mem_iUnion₂.mpr ⟨p,hp,x,⟨hx,hxp⟩,rfl⟩

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {s U : Set E}

def thin (s : Set E) : Set E :=
  {x ∈ s | ∀ (g : E → ℝ) (V : Set E), IsOpen V → x ∈ V → ContDiffOn ℝ ∞ g V →
    (∀ y ∈ s, g y = 0) → fderiv ℝ g x = 0}

theorem thin_sub (n : ℕ) : (thin^[n]) s ⊆ s := by
  induction n with
  | zero => exact Subset.rfl
  | succ n ih =>
    rw [iterate_succ_apply']
    exact fun _ h => ih h.1

variable {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] {f : E → F}

theorem thin_zero {x : E} (hx : x ∈ thin s) (hu : IsOpen U) (hs : s ⊆ U)
    (hf : ContDiffOn ℝ ∞ f U) (hz : ∀ y ∈ s, f y = 0) :
    fderiv ℝ f x = 0 := by
  ext v
  obtain ⟨g,_,hg⟩ := exists_dual_vector'' ℝ (fderiv ℝ f x v)
  have hg' := hx.2 (g ∘ f) U hu (hs hx.1) (g.contDiff.comp_contDiffOn hf)
    (fun y hy => by rw [comp_apply,hz y hy,map_zero])
  have hd := ((hf _ (hs hx.1)).contDiffAt (hu.mem_nhds (hs hx.1))).differentiableAt (by simp)
  rw [fderiv_comp x g.differentiableAt hd,g.fderiv] at hg'
  have hk := congrArg (fun l : E →L[ℝ] ℝ => l v) hg'
  change g (fderiv ℝ f x v) = 0 at hk
  rw [hg] at hk
  exact norm_eq_zero.mp hk

theorem flat_estimate (n : ℕ) (hu : IsOpen U) (hs : s ⊆ U)
    (hf : ContDiffOn ℝ ∞ f U) (hz : ∀ y ∈ s, fderiv ℝ f y = 0)
    {x : E} (hx : x ∈ U) :
    ∃ C : ℝ≥0, ∃ r > (0:ℝ), ∀ y ∈ ball x r, ∀ z ∈ ball x r,
      z ∈ (thin^[n]) s → ‖f y - f z‖ ≤ C * ‖y-z‖^(n+1) := by
  induction n generalizing s F with
  | zero =>
    have ha : ContDiffAt ℝ 1 f x := ((hf _ hx).contDiffAt (hu.mem_nhds hx)).of_le (by simp)
    obtain ⟨C,V,hv,hl⟩ := ha.exists_lipschitzOnWith
    obtain ⟨r,hr,hb⟩ := Metric.mem_nhds_iff.mp hv
    refine ⟨C,r,hr,?_⟩
    intro y hy z hz _
    simpa only [zero_add,pow_one,dist_eq_norm] using hl.dist_le_mul _ (hb hy) _ (hb hz)
  | succ n ih =>
    have hd : ContDiffOn ℝ ∞ (fderiv ℝ f) U := hf.fderiv_of_isOpen hu (by simp)
    obtain ⟨C,r,hr,hc⟩ := ih (s := thin s) (fun _ h => hs h.1) hd
      (fun _ h => thin_zero h hu hs hd hz)
    obtain ⟨t,ht,htU⟩ := Metric.mem_nhds_iff.mp (hu.mem_nhds hx)
    refine ⟨C,min r t,lt_min hr ht,?_⟩
    intro y hy z hz' hzs
    have hr' := ball_subset_ball (x := x) (min_le_left r t)
    have hu' := (ball_subset_ball (x := x) (min_le_right r t)).trans htU
    let V := ball x (min r t) ∩ closedBall z ‖y-z‖
    have hv : Convex ℝ V := (convex_ball _ _).inter (convex_closedBall _ _)
    have h₁ : z ∈ V := ⟨hz',mem_closedBall_self (norm_nonneg _)⟩
    have h₂ : y ∈ V := ⟨hy,by rw [mem_closedBall,dist_eq_norm]⟩
    have hm : ∀ w ∈ V, ‖fderiv ℝ f w‖ ≤ C * ‖y-z‖^(n+1) := by
      intro w hw
      have hb := hc w (hr' hw.1) z (hr' hz') (by rwa [iterate_succ_apply] at hzs)
      rw [hz z (thin_sub _ hzs),sub_zero] at hb
      have hh := mem_closedBall.mp hw.2
      rw [dist_eq_norm] at hh
      exact hb.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hh _)
        C.coe_nonneg)
    have hdiff : ∀ w ∈ V, DifferentiableAt ℝ f w := fun w hw =>
      ((hf w (hu' hw.1)).contDiffAt (hu.mem_nhds (hu' hw.1))).differentiableAt (by simp)
    rw [pow_succ,← mul_assoc]
    exact hv.norm_image_sub_le_of_norm_fderiv_le hdiff hm h₁ h₂

variable [FiniteDimensional ℝ E]

theorem holder_null {f : E → ℝ} {C : ℝ≥0} {m : ℕ} (hd : finrank ℝ E < m)
    (h : ∀ x ∈ s, ∀ y ∈ s, ‖f x - f y‖ ≤ C * ‖x-y‖^m) : volume (f '' s) = 0 := by
  let : MeasurableSpace E := borel E
  let : BorelSpace E := ⟨rfl⟩
  have hh : HolderOnWith C m f s := by
    intro x hx y hy
    rw [edist_nndist,edist_nndist,NNReal.coe_natCast,ENNReal.rpow_natCast,
      ← ENNReal.coe_pow,← ENNReal.coe_mul,ENNReal.coe_le_coe,← NNReal.coe_le_coe,
      NNReal.coe_mul,NNReal.coe_pow,← dist_nndist,← dist_nndist,dist_eq_norm,dist_eq_norm]
    exact h x hx y hy
  have hpos : 0 < (m : ℝ≥0) := by exact_mod_cast (Nat.zero_le _).trans_lt hd
  have h₁ := hh.hausdorffMeasure_image_le hpos (show 0 ≤ (1:ℝ) from zero_le_one)
  rw [hausdorffMeasure_real,mul_one,NNReal.coe_natCast,
    Real.hausdorffMeasure_of_finrank_lt (E := E) (by exact_mod_cast hd),
    FunLike.coe_zero,Pi.zero_apply,mul_zero] at h₁
  exact nonpos_iff_eq_zero.mp h₁

theorem flat_null {f : E → ℝ} {n : ℕ} (hd : finrank ℝ E ≤ n) (hu : IsOpen U)
    (hs : s ⊆ U) (hf : ContDiffOn ℝ ∞ f U) (hz : ∀ y ∈ s, fderiv ℝ f y = 0) :
    volume (f '' ((thin^[n]) s)) = 0 := by
  let := FiniteDimensional.proper ℝ E
  apply null_image_of_local (HereditarilyLindelofSpace.isLindelof _)
  intro x hx
  obtain ⟨C,r,hr,hc⟩ := flat_estimate n hu hs hf hz (hs (thin_sub _ hx))
  exact ⟨ball x r,ball_mem_nhds _ hr,holder_null (C := C) (Nat.lt_succ_of_le hd)
    (fun y hy z hz' => hc y hy.2 z hz'.2 hz'.1)⟩

end Sard
end JSPPenrose.BrayHalf

