import JSPPenrose.AMOuterAxis
import JSPPenrose.AMOuterSliceLimit
import JSPPenrose.AMOuterBranchCompact

/-! Smooth local sheets from transverse inverse graphs at an arbitrary sequence of boundary points. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000
namespace JSPPenrose.AMOuter.Curvature

open Filter Set Metric
open scoped Topology ContDiff
namespace Sheets

open Inverse Higher
variable {E : Set SpatialPoint} {B : ℕ → Set SpatialPoint} {p z : SpatialPoint}
    {A C : Seq} {a b c : Field} {x y : ℕ → SpatialPoint}
    {i j u v : ℕ → ℕ} {e l : I} {r R ρ s α δ : ℝ}
    {d : SpatialPoint →L[ℝ] ℝ}

variable {F G : Seq} {g f : Field} {D : Background} {ν t : ℕ → ℝ} {J : Axis} {K : ℝ}

theorem rotate_denom (J : Axis) (v : V₁) :
    Inverse.denom (rotate J) v = sign J.2 * v J.1 := by
  rw [Inverse.denom,rotate,d₁_smul_left,pair_eye,add_zero]

theorem axis_site (J : Axis) (p : SpatialPoint) (g : Field) (h : z J.1 = 0) :
    site p (rotate J) g z = p + z + (sign J.2 * g z) • spatialDirection J.1 := by
  have ht (k : I) : line (fun i => rows J.1 i k) z = z k := by
    simp only [line,rows_swap]
    by_cases he : k = J.1
    · subst k; simp [h]
    · simp [he,eye]
  ext k
  change p k + 1 * (line (fun i => rows J.1 i k) z + (sign J.2 * eye J.1 k) * g z) =
    p k + z k + sign J.2 * g z * spatialDirection J.1 k
  rw [ht,direction_entry,show eye J.1 k = eye k J.1 by simp [eye,eq_comm]]; ring

theorem axis_value (h : Graph (rotate J) f p (ball 0 r) g)
    (hz : z ∈ ball 0 r) (he : z J.1 = 0) :
    f (site p (rotate J) g z) = f p := by
  have hv := (at_of_open h isOpen_ball hz).graph.eqn.self_of_nhds
  change f (site p (rotate J) g z) = f p - 1 * (line (eye J.1) z + 0 * g z) at hv
  simpa [line,eye,he] using hv

theorem capture_axis (h : Higher.Sequence D (rotate J) p x F ν t R K)
    (hx : Tendsto x atTop (𝓝 p))
    (hb : ∀ n, ∀ z ∈ ball (x n) R, F n z = F n (x n) → z ∈ B (i n)) :
    ∃ u : ℕ → ℕ, StrictMono u ∧ ∃ e r A a, Plate p B (i ∘ u) e r A a ∧
      ∀ᶠ n in atTop, A n (x (u n)) = 0 := by
  obtain ⟨r,hr⟩ := radius_exists (h.window 0).positive (h.window 0).constant
  choose G h0 hg using fun n => (h.window n).inverse hr
  have ha := half_pos hr.pos
  have har := half_lt_self hr.pos
  obtain ⟨u,hu,g,hs,hz,ht,_⟩ := h.limit hr hg h0 ha har
  refine ⟨u,hu,J.1,r/2/4,_,_,section_plate (i:=i ∘ u) J.1 (sign_abs J.2) ha
    (hx.comp hu.tendsto_atTop) hz (hs _ (mem_ball_self ha))
    (fun n z h' => (hg (u n) _ (ball_subset_ball har.le h')).1)
    (fun n z h' => (at_of_open (hg (u n)) isOpen_ball (ball_subset_ball har.le h')).derivative)
    ht ?_,Eventually.of_forall fun _ => section_centre _ _ _ (h0 _)⟩
  intro n z h' he
  have hzr : z ∈ ball 0 r := ball_subset_ball har.le h'
  rw [← axis_site J _ _ he]
  exact hb _ _ (branch_bounds (h.window _) hr (hg (u n)) (h0 _) hzr).1 (axis_value (hg _) hzr he)

end Sheets

end JSPPenrose.AMOuter.Curvature
