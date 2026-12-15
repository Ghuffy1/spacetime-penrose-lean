import JSPPenrose.EndProfile

/-! Uniform bounds on the unit sphere and a gain of one power for a vanishing profile. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 360000
namespace JSPPenrose.RestCorrection
open MeasureTheory Filter Set Metric Asymptotics
open scoped RealInnerProductSpace Matrix.Norms.Elementwise
open scoped Topology ContDiff ENNReal NNReal

local notation "E" => SpatialPoint
local notation "I" => SpatialIndex
local notation "∂ₑ" => partialDerivative


variable {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
variable {f : E → Y} {P : ℝ → E → Y} {d : ℕ}

def ProfileBound (P : ℝ → E → Y) (k : ℕ) : Prop :=
  ∃ C > (0:ℝ), ∀ᶠ t : ℝ in 𝓝 0, ∀ x : E, ‖x‖ = 1 → ‖P t x‖ ≤ C * ‖t‖ ^ k

omit [NormedSpace ℝ Y] in
theorem sphere_slice_bound {F : ℝ × E → Y}
    (h : ∀ x : E, x ≠ 0 → ContinuousAt F (0,x)) :
    ∃ C > (0:ℝ), ∀ x : E, ‖x‖ = 1 → ‖F (0,x)‖ < C := by
  let K := ({(0:ℝ)} : Set ℝ) ×ˢ sphere (0:E) 1
  have hc : IsCompact K := isCompact_singleton.prod (isCompact_sphere _ _)
  have hf : ContinuousOn F K := by
    rintro ⟨t,x⟩ ⟨ht,hx⟩
    have hn : ‖x‖ = 1 := by simpa [mem_sphere] using hx
    have he : t = 0 := ht
    subst t
    exact (h _ (norm_ne_zero_iff.mp (by rw [hn]; norm_num))).continuousWithinAt
  obtain ⟨C,hC⟩ := hc.exists_bound_of_continuousOn hf
  refine ⟨max 0 C + 1,by positivity,fun x hx => ?_⟩
  exact (hC (0,x) ⟨rfl,by simpa [mem_sphere] using hx⟩).trans_lt
    ((le_max_right _ _).trans_lt (lt_add_one _))

theorem SmoothProfile.bounded (h : SmoothProfile P) : ProfileBound P 0 := by
  obtain ⟨C,hC,hb⟩ := sphere_slice_bound (F := Function.uncurry P)
    (fun _ hx => (h _ hx).continuousAt)
  refine ⟨C,hC,?_⟩
  suffices ∀ᶠ t : ℝ in 𝓝 0, ∀ x ∈ sphere (0:E) 1, ‖P t x‖ < C by
    filter_upwards [this] with t ht
    intro x hx
    simpa using (ht x (by simpa [mem_sphere] using hx)).le
  apply (isCompact_sphere _ _).eventually_forall_of_forall_eventually
  intro x hx
  have hn : ‖x‖ = 1 := by simpa [mem_sphere] using hx
  exact (h x (norm_ne_zero_iff.mp (by rw [hn]; norm_num))).continuousAt.norm.eventually
    (gt_mem_nhds (hb x hn))

theorem SmoothProfile.gain (h : SmoothProfile P) (hz : ∀ x : E, x ≠ 0 → P 0 x = 0) :
    ProfileBound P 1 := by
  obtain ⟨C,hC,hb⟩ := sphere_slice_bound (F := fderiv ℝ (Function.uncurry P))
    (fun _ hx => ((h _ hx).fderiv_right (m := 0) (by simp)).continuousAt)
  refine ⟨C,hC,?_⟩
  have he : ∀ᶠ t : ℝ in 𝓝 0, ∀ x ∈ sphere (0:E) 1, ‖P t x‖ ≤ C * ‖t‖ := by
    apply (isCompact_sphere _ _).eventually_forall_of_forall_eventually
    intro x hx
    have hn : ‖x‖ = 1 := by simpa [mem_sphere] using hx
    have hne := norm_ne_zero_iff.mp (show ‖x‖ ≠ 0 by rw [hn]; norm_num)
    obtain ⟨V,hV,hL⟩ := ((h _ hne).of_le (by simp : (1:ℕ∞ω) ≤ (∞:ℕ∞ω))).exists_lipschitzOnWith_of_nnNorm_lt
      ⟨C,hC.le⟩ (by exact_mod_cast hb x hn)
    have ht : Tendsto (fun z : ℝ × E => ((0:ℝ),z.2)) (𝓝 (0,x)) (𝓝 (0,x)) :=
      tendsto_const_nhds.prodMk_nhds continuous_snd.continuousAt
    filter_upwards [hV,ht.eventually hV,
      continuous_snd.continuousAt.eventually (isOpen_compl_singleton.mem_nhds hne)]
      with z h₁ h₂ h₃
    have hv := hL.dist_le_mul z h₁ (0,z.2) h₂
    simpa [Function.uncurry,hz z.2 h₃,Prod.dist_eq] using! hv
  filter_upwards [he] with t ht
  exact fun x hx => by simpa using ht x (by simpa [mem_sphere] using hx)

end JSPPenrose.RestCorrection
