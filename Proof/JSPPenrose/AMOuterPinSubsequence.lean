import JSPPenrose.AMOuterPinPanel
import JSPPenrose.AMOuterTangency

/-! Subsequences of panels and the common tangent forced by disjoint paired levels. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000
namespace JSPPenrose.AMOuter.Curvature

open Filter Set Metric Higher
open scoped Topology ContDiff
namespace Pinning

open Sheets
variable {p z : SpatialPoint} {x y : ℕ → SpatialPoint}
    {e l : I} {r R s : ℝ} {a b : Field} {A C : Seq}
    {B D : ℕ → Set SpatialPoint} {i j φ : ℕ → ℕ}

theorem restrict_uniform {X : Type*} {Y : Type*} [MetricSpace Y] {F : ℕ → X → Y}
    {f : X → Y} {U : Set X} (h : TendstoUniformlyOn F f atTop U)
    (hφ : Tendsto φ atTop atTop) : TendstoUniformlyOn (F ∘ φ) f atTop U :=
  Metric.tendstoUniformlyOn_iff.mpr fun ε hε =>
    hφ.eventually (Metric.tendstoUniformlyOn_iff.mp h ε hε)

theorem Panel.subseq (h : Panel p B i e r A a) (hφ : Tendsto φ atTop atTop) :
    Panel p B (i ∘ φ) e r (A ∘ φ) a := by
  refine ⟨⟨h.pos,h.zero,h.smooth,h.direction,hφ.eventually h.regular,hφ.eventually h.image,
    restrict_uniform h.limit hφ⟩,fun n => h.affine _,h.vertical,hφ.eventually h.lip,?_⟩
  obtain ⟨s,t,x,G,g,hs,ht,hx,hg,hG,hM,rfl,rfl⟩ := h.charts
  exact ⟨s,t,x ∘ φ,G ∘ φ,g,hs,ht,hx.comp hφ,hg,fun n => hG _,restrict_uniform hM hφ,rfl,rfl⟩

theorem Panel.zero_in (h : Panel p B i e r A a) :
    ∀ᶠ n in atTop, ∀ z ∈ closedBall p r, A n z = 0 → z ∈ B (i n) := by
  filter_upwards [h.image] with n hn z hz he
  simpa only [project_of_zero e he] using hn z hz

theorem Panel.scaled_caps (h : Panel p B i e r A a)
    {d : SpatialPoint →L[ℝ] ℝ} {δ : ℝ} (hd : HasFDerivAt (fun z => s * a z) d p)
    (hs : s ≠ 0) (hδ : 0 < δ) :
    ∃ R > 0, ∀ ρ, 0 < ρ → ρ ≤ R → ∀ᶠ n in atTop,
      Cap p univ d δ ρ (fun z => s * A n z) ∧
      ∀ z ∈ closedBall p (2*ρ), s * A n z = 0 → z ∈ B (i n) := by
  obtain ⟨R,hR,hc⟩ := h.toPlate.caps (E:=univ) (by simp) hd hs hδ
  have hr := h.pos
  refine ⟨min R (r/2),by positivity,?_⟩
  intro ρ hρ hρ'
  have ht : 2*ρ ≤ r := by linarith only [(le_min_iff.mp hρ').2]
  filter_upwards [hc ρ hρ (le_min_iff.mp hρ').1,h.zero_in] with n hn hx
  exact ⟨hn,fun z hz he => hx z (closedBall_subset_closedBall ht hz)
    ((mul_eq_zero.mp he).resolve_left hs)⟩

theorem Panel.paired_sign (h : Panel p B i e r A a) (k : Panel p D j l R C b)
    (hd : ∀ᶠ n in atTop, Disjoint (B (i n)) (D (j n)))
    (hy : Tendsto y atTop (𝓝 p)) (h0 : ∀ᶠ n in atTop, C n (y n) = 0)
    (hs : ∀ᶠ n in atTop, 0 < s * A n (y n)) :
    IsLocalMin (fun z => s * a (project l b z)) p := by
  obtain ⟨ρ,hρ,hR,hc⟩ := k.toPlate.control h.pos
  have ht := closedBall_subset_closedBall (x:=p) hR
  have he := project_of_zero l k.zero
  have hct : ContinuousAt (project l b) p :=
    continuousAt_id.sub (k.smooth.smooth.continuousAt.smul continuousAt_const)
  filter_upwards [closedBall_mem_nhds p hρ,hct.eventually (show ∀ᶠ z in 𝓝 (project l b p),
    Germ a z from he.symm ▸ h.smooth.near)] with z hz hg
  rw [he,h.zero,mul_zero]
  have hp := project_tendsto l (k.limit.tendsto_at (ht hz))
  have hav : Tendsto (fun n => A n (project l (C n) z)) atTop (𝓝 (a (project l b z))) := by
    have hv : Tendsto (fun n => a (project l (C n) z)) atTop (𝓝 (a (project l b z))) :=
      hg.smooth.continuousAt.tendsto.comp hp
    apply Metric.tendsto_nhds.mpr
    intro ε hε
    filter_upwards [hc,Metric.tendstoUniformlyOn_iff.mp h.limit (ε/2) (half_pos hε),
      Metric.tendsto_nhds.mp hv (ε/2) (half_pos hε)] with n hn hlim hcl
    refine (dist_triangle _ (a (project l (C n) z)) _).trans_lt ?_
    rw [dist_comm (A n _)]
    linarith only [hlim _ (hn hz),hcl]
  apply ge_of_tendsto ((tendsto_const_nhds (x:=s)).mul hav)
  filter_upwards [hc,k.image,k.regular,h.regular,h.zero_in,h0,hs,hd,
    hy.eventually (closedBall_mem_nhds p hρ)] with n hm hi hcont hr hn hzero hpos hd' hmem
  have hu := project_cont l (hcont.mono ht)
  by_contra! hneg
  have hv : 0 ∈ (fun t => s * A n (project l (C n) t)) '' closedBall p ρ := by
    apply (convex_closedBall p ρ).isPreconnected.intermediate_value hz hmem
      (continuousOn_const.mul (hr.comp hu hm))
    exact ⟨hneg.le,by simpa only [project_of_zero l hzero,Function.comp_apply,Pi.mul_apply] using hpos.le⟩
  obtain ⟨t,ht',hzt⟩ := hv
  exact Set.disjoint_left.mp hd' (hn _ (hm ht') ((mul_eq_zero.mp hzt).resolve_left
    (left_ne_zero_of_mul hpos.ne'))) (hi _ (ht ht'))

end Pinning

end JSPPenrose.AMOuter.Curvature
