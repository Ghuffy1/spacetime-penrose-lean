import JSPPenrose.AMOuterWords

/-! Uniform smallness of finitely many coefficient jets by scalar multiplication. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000
namespace JSPPenrose.AMOuter.Curvature

open Filter Set Metric
open scoped Topology ContDiff
namespace Higher

variable {p : SpatialPoint} {f : Field} {S : Set SpatialPoint} {ε : ℝ}

theorem part_scale (w : List I) (a : ℝ) (hf : Germ f p) :
    part w (fun z => a*f z) p = a*part w f p := by
  induction w generalizing f with
  | nil => rfl
  | cons i w ih =>
    have h : pd i (fun z => a*f z) =ᶠ[𝓝 p] fun z => a*pd i f z := by
      filter_upwards [hf.near] with z hz
      rw [pd_mul (germ_const z a) hz,pd_const,zero_mul,zero_add]
    exact ((part_congr w h).self_of_nhds).trans (ih (hf.pdiff i))

theorem finite_damping {ι : Type*} [Fintype ι] (P : ι → ℝ → Prop)
    (h : ∀ i, ∃ d > (0:ℝ), ∀ δ ∈ Icc (0:ℝ) d, P i δ) :
    ∃ d > (0:ℝ), ∀ δ ∈ Icc (0:ℝ) d, ∀ i, P i δ := by
  classical
  choose d hd H using h
  let F := insert (1:ℝ) (Finset.univ.image d)
  have hn : F.Nonempty := ⟨1,Finset.mem_insert_self _ _⟩
  refine ⟨F.min' hn,?_,fun δ hδ i => H i δ ⟨hδ.1,hδ.2.trans <|
    Finset.min'_le _ _ (Finset.mem_insert_of_mem (Finset.mem_image_of_mem d
      (Finset.mem_univ i)))⟩⟩
  rcases Finset.mem_insert.mp (F.min'_mem hn) with e|e
  · rw [e]
    exact one_pos
  obtain ⟨i,_,e⟩ := Finset.mem_image.mp e
  rw [← e]
  exact hd i

theorem germ_damping (hS : IsCompact S) (hf : ∀ z ∈ S, Germ f z)
    (hε : 0 < ε) :
    ∃ d > (0:ℝ), ∀ δ ∈ Icc (0:ℝ) d, ∀ z ∈ S, |δ*f z| ≤ ε := by
  obtain ⟨C,hC⟩ := hS.exists_bound_of_continuousOn
    (show ContinuousOn f S from fun z hz => (hf z hz).smooth.continuousAt.continuousWithinAt)
  have hp : 0 < |C|+1 := by positivity
  refine ⟨ε / (|C|+1),by positivity,?_⟩
  intro δ hδ z hz
  rw [abs_mul,abs_of_nonneg hδ.1]
  have hh : |f z| ≤ C := by simpa only [Real.norm_eq_abs] using hC z hz
  exact (mul_le_mul_of_nonneg_left (hh.trans ((le_abs_self C).trans
    (le_add_of_nonneg_right zero_le_one))) hδ.1).trans ((le_div_iff₀ hp).mp hδ.2)

theorem jet_damping (hS : IsCompact S) (hf : ∀ z ∈ S, Germ f z)
    (hε : 0 < ε) (n : ℕ) :
    ∃ d > (0:ℝ), ∀ δ ∈ Icc (0:ℝ) d, ∀ w : List I, w.length ≤ n →
      ∀ z ∈ S, |δ*part w f z| ≤ ε := by
  induction n generalizing f with
  | zero =>
    obtain ⟨d,hd,h⟩ := germ_damping hS hf hε
    refine ⟨d,hd,?_⟩
    intro δ hδ w hw
    have hw' := List.length_eq_zero_iff.mp (Nat.eq_zero_of_le_zero hw)
    rw [hw',part_nil]
    exact h δ hδ
  | succ n ih =>
    obtain ⟨d,hd,h⟩ := germ_damping hS hf hε
    obtain ⟨d',hd',h'⟩ := finite_damping
      (fun i δ => ∀ w : List I, w.length ≤ n → ∀ z ∈ S, |δ*part w (pd i f) z| ≤ ε)
        (fun i => ih (fun z hz => (hf z hz).pdiff i))
    refine ⟨min d d',by positivity,?_⟩
    intro δ hδ w hw
    cases w with
    | nil => exact h δ ⟨hδ.1,hδ.2.trans (min_le_left _ _)⟩
    | cons i w =>
      exact h' δ ⟨hδ.1,hδ.2.trans (min_le_right _ _)⟩ i w (Nat.le_of_succ_le_succ hw)

end Higher

end JSPPenrose.AMOuter.Curvature
