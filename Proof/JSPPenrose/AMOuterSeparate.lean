import JSPPenrose.AMOuterCaps

/-! Separation of two plate families even when their graph directions differ. -/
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

theorem direction_unit (e : I) : ‖spatialDirection e‖ = 1 := by
  simp [spatialDirection]

theorem project_displacement (e : I) (a : Field) (z : SpatialPoint) :
    dist (project e a z) z = |a z| := by
  rw [dist_eq_norm,project,sub_right_comm,sub_self,zero_sub,norm_neg,
    norm_smul,direction_unit,mul_one,Real.norm_eq_abs]

theorem Plate.control (h : Plate p B i e r A a) (hR : 0 < R) :
    ∃ ρ > 0, ρ ≤ r ∧ ∀ᶠ n in atTop,
      MapsTo (project e (A n)) (closedBall p ρ) (closedBall p R) := by
  have hh := h.smooth.smooth.continuousAt.abs.tendsto
  rw [h.zero,abs_zero] at hh
  obtain ⟨ρ,hρ,ht⟩ := Metric.nhds_basis_closedBall.mem_iff.mp
    (hh.eventually (ge_mem_nhds (show 0 < R/4 by positivity)))
  have hr := h.pos
  let b := min r (min ρ (R/2))
  have hb : 0 < b := by unfold b; positivity
  have hrb : b ≤ r := min_le_left _ _
  refine ⟨b,hb,hrb,?_⟩
  filter_upwards [Metric.tendstoUniformlyOn_iff.mp h.limit (R/4) (by positivity)]
    with n hn z hz
  have hl : |a z| ≤ R/4 := ht
    (closedBall_subset_closedBall ((min_le_right _ _).trans (min_le_left _ _)) hz)
  have hw := hn z (closedBall_subset_closedBall hrb hz)
  have hp := (dist_triangle (A n z) (a z) 0)
  rw [dist_zero_right,dist_zero_right,Real.norm_eq_abs,Real.norm_eq_abs,dist_comm (A n z)] at hp
  have ha : dist z p ≤ R/2 := (mem_closedBall.mp hz).trans
    ((min_le_right _ _).trans (min_le_right _ _))
  rw [mem_closedBall]
  refine (dist_triangle _ z _).trans ?_
  rw [project_displacement]
  linarith only [hl,hw,hp,ha]

theorem Plate.never (h : Plate p B i e r A a)
    (hd : ∀ n m, Disjoint (B (i n)) (B (j m))) :
    ∀ᶠ n in atTop, ∀ m, ∀ z ∈ closedBall p r, z ∈ B (j m) → A n z ≠ 0 := by
  filter_upwards [h.image] with n hn m z hz he h₀
  exact Set.disjoint_left.mp (hd n m)
    (show z ∈ B (i n) by simpa only [project_of_zero e h₀] using hn z hz) he

theorem Plate.separate (h : Plate p B i e r A a) (k : Plate p B j l R C c)
    (hd : ∀ n m, Disjoint (B (i n)) (B (j m)))
    (hy : Tendsto y atTop (𝓝 p)) (h0 : ∀ᶠ m in atTop, C m (y m) = 0)
    (hs : ∀ᶠ m in atTop, 0 < s * a (y m)) :
    ∃ ρ > 0, ρ ≤ R ∧ ∀ᶠ m in atTop, ∀ z ∈ closedBall p ρ,
      0 ≤ s * a (project l (C m) z) := by
  obtain ⟨ρ,hρ,hR,hc⟩ := k.control h.pos
  have ht := closedBall_subset_closedBall (x:=p) hR
  refine ⟨ρ,hρ,hR,?_⟩
  filter_upwards [hc,k.image,k.regular,h0,hs,hy.eventually (closedBall_mem_nhds p hρ)]
    with m hm hi hcont hz hpos hmem
  have hp : y m ∈ closedBall p r := by
    simpa only [project_of_zero l hz] using hm hmem
  have hu := project_cont l (hcont.mono ht)
  have ha := ((tendsto_const_nhds (x:=s)).mul (h.limit.tendsto_at hp)).eventually
    (lt_mem_nhds hpos)
  have hs0 := left_ne_zero_of_mul hpos.ne'
  intro z h'
  apply ge_of_tendsto ((tendsto_const_nhds (x:=s)).mul (h.limit.tendsto_at (hm h')))
  filter_upwards [h.never hd,h.regular,ha] with n hn hr hnn
  by_contra! hneg
  have hv : 0 ∈ (fun t => s * A n (project l (C m) t)) '' closedBall p ρ := by
    apply (convex_closedBall p ρ).isPreconnected.intermediate_value h' hmem
      (continuousOn_const.mul (hr.comp hu hm))
    exact ⟨hneg.le,by simpa only [project_of_zero l hz,Function.comp_apply,Pi.mul_apply] using hnn.le⟩
  obtain ⟨t,ht',he⟩ := hv
  exact hn m _ (hm ht') (hi _ (ht ht')) ((mul_eq_zero.mp he).resolve_left hs0)

end Sheets

end JSPPenrose.AMOuter.Curvature
