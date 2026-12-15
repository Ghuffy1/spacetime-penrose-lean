import JSPPenrose.AMOuterMinSection

/-! The panels recover first derivatives along secants even on individually shrinking scales. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000
namespace JSPPenrose.AMOuter.Curvature

open Filter Set Metric Higher
open scoped Topology ContDiff
namespace Pinning

open Sheets
variable {p v : SpatialPoint} {q x : ℕ → SpatialPoint}
    {e : I} {r s R : ℝ} {g a : Field} {G A : Seq} {t u : ℕ → ℝ}
    {B : ℕ → Set SpatialPoint} {i : ℕ → ℕ}

theorem shifted_tendsto (hq : Tendsto q atTop (𝓝 p)) (ht : Lim t 0) (v : SpatialPoint) :
    Tendsto (fun n => q n + t n • v) atTop (𝓝 p) := by
  have h := hq.add (ht.smul (tendsto_const_nhds (x:=v)))
  rwa [zero_smul,add_zero] at h

theorem flat_tendsto (hq : Tendsto q atTop (𝓝 p)) (hx : Tendsto x atTop (𝓝 p))
    (ht : Lim t 0) (hu : ∀ᶠ n in atTop, u n ∈ Icc 0 (t n)) (e : I) (v : SpatialPoint) :
    Tendsto (fun n => flat e (q n + u n • v - x n)) atTop (𝓝 0) := by
  have hu' : Lim u 0 := tendsto_of_tendsto_of_tendsto_of_le_of_le'
    tendsto_const_nhds ht (hu.mono fun n h => h.1) (hu.mono fun n h => h.2)
  have h := ((flat_smooth e).continuous.tendsto _).comp ((shifted_tendsto hq hu' v).sub hx)
  rwa [sub_self,flat_zero] at h

theorem flat_small (hq : Tendsto q atTop (𝓝 p)) (hx : Tendsto x atTop (𝓝 p))
    (ht : Lim t 0) (hR : 0 < R) (e : I) (v : SpatialPoint) :
    ∀ᶠ n in atTop, ∀ u ∈ Icc 0 (t n), flat e (q n + u • v - x n) ∈ ball 0 R := by
  by_contra! hh
  obtain ⟨j,hj,h⟩ := extraction_of_frequently_atTop hh
  choose u hu hb using h
  have hj' := hj.tendsto_atTop
  have ht' := flat_tendsto (hq.comp hj') (hx.comp hj') (ht.comp hj')
    (u:=u) (Eventually.of_forall hu) e v
  obtain ⟨n,hn⟩ := (ht'.eventually (ball_mem_nhds _ hR)).exists
  exact hb n hn

theorem Panel.secant (Q : Panel p B i e r A a) (hq : Tendsto q atTop (𝓝 p))
    (ht : Lim t 0) (hp : ∀ n, 0 < t n) (v : SpatialPoint) :
    Lim (fun n => (A n (q n + t n • v) - A n (q n)) / t n) (fderiv ℝ a p v) := by
  obtain ⟨s,R,x,G,g,hs,hR,hx,hg,hG,hM,rfl,rfl⟩ := Q.charts
  let P := fun n u => u ∈ Ioo 0 (t n) ∧
    rate e s (G n) v (flat e (q n + u • v - x n)) =
      (sectionHeight e s (x n) (G n) (q n + t n • v) - sectionHeight e s (x n) (G n) (q n)) / t n
  have h (n) : ∃ u, (∀ a ∈ Icc 0 (t n), flat e (q n + a • v - x n) ∈ ball 0 R) → P n u := by
    by_cases ha : ∀ a ∈ Icc 0 (t n), flat e (q n + a • v - x n) ∈ ball 0 R
    · obtain ⟨u,hu,he⟩ := section_mvt e s (hp n) (hG n) ha
      exact ⟨u,fun _ => ⟨hu,he⟩⟩
    exact ⟨0,fun h => (ha h).elim⟩
  choose u hu using h
  have hv := (flat_small hq hx ht hR e v).mono hu
  have hw := flat_tendsto hq hx ht (u:=u) (hv.mono fun _ h => Ioo_subset_Icc_self h.1) e v
  have hc := (hg.smooth.fderiv_right (m:=∞) (by simp)).continuousAt
  have hd := hM.tendsto_comp hc.continuousWithinAt
    (hw.mono_right (by rw [nhdsWithin_eq_nhds.mpr (ball_mem_nhds _ hR)]))
  rw [← rate_center e s hg]
  have he := (show Continuous (fun d : SpatialPoint →L[ℝ] ℝ => d (flat e v)) by fun_prop).tendsto _ |>.comp hd
  exact ((tendsto_const_nhds (x:=v e)).sub ((tendsto_const_nhds (x:=s)).mul he)).congr'
    (hv.mono fun _ h => h.2)

end Pinning

end JSPPenrose.AMOuter.Curvature
