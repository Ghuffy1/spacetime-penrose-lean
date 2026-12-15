import JSPPenrose.AMOuterScaling

/-! Uniform compactness of the rescaled jet and frame entries. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000
namespace JSPPenrose.AMOuter.Curvature

open Filter Set
open scoped Topology ContDiff

theorem norm_one_of_sq {a : ℝ} (ha : a * a ≤ 1) : ‖a‖ ≤ 1 := by
  rw [Real.norm_eq_abs,abs_le]; constructor <;> nlinarith

theorem norm_one₁ {x : V₁} (hx : d₁ x x ≤ 1) : ‖x‖ ≤ 1 := by
  refine (pi_norm_le_iff_of_nonneg zero_le_one).mpr fun i => norm_one_of_sq ?_
  exact (Finset.single_le_sum (f:=fun j => x j * x j)
    (fun _ _ => mul_self_nonneg _) (Finset.mem_univ i)).trans hx

theorem norm_one₂ {M : V₂} (hM : d₂ M M ≤ 1) : ‖M‖ ≤ 1 := by
  refine (pi_norm_le_iff_of_nonneg zero_le_one).mpr fun i => norm_one₁ ?_
  exact (Finset.single_le_sum (f:=fun j => d₁ (M j) (M j))
    (fun _ _ => d₁_nonneg _) (Finset.mem_univ i)).trans hM

theorem norm_one₃ {T : V₃} (hT : d₃ T T ≤ 1) : ‖T‖ ≤ 1 := by
  refine (pi_norm_le_iff_of_nonneg zero_le_one).mpr fun i => norm_one₂ ?_
  exact (Finset.single_le_sum (f:=fun j => d₂ (T j) (T j))
    (fun _ _ => d₂_nonneg _) (Finset.mem_univ i)).trans hT

theorem norm_basis (L : Plane) : ‖L.U‖ ≤ 1 := by
  refine (pi_norm_le_iff_of_nonneg zero_le_one).mpr fun i => norm_one₁ ?_
  have h := L.basis i i
  simp only [eye,if_true] at h
  linarith only [h,mul_self_nonneg (L.v i)]

abbrev Payload := (V₂ × V₃) × (V₁ × V₂) × (V₂ × V₁) × (V₁ × ℝ) × ℝ

def sample (L : Plane) (g : Field) (b : ℝ) : Payload :=
  ((hess g 0,third g),(localY L g,hess (logNum L g) 0),(L.U,L.n),(L.v,L.a),b)

theorem size_unit {L : Plane} {g : Field} (h : intensity L g = 1) : localSize L g ≤ 1 := by
  nlinarith only [h,intensity_bound L g]

theorem sample_bound {L : Plane} {g : Field} {b : ℝ} (h : intensity L g = 1)
    (hb : 0 ≤ b) (hu : b ≤ 1) : ‖sample L g b‖ ≤ 1 := by
  have hs := size_unit h
  have hz := d₂_nonneg (hess g 0)
  have hy := d₁_nonneg (localY L g)
  have hc := d₂_nonneg (hess (logNum L g) 0)
  have ht := d₃_nonneg (third g)
  simp only [sample,Prod.norm_def,max_le_iff]
  refine ⟨⟨norm_one₂ ?_,norm_one₃ ?_⟩,⟨norm_one₁ ?_,norm_one₂ ?_⟩,
    ⟨norm_basis _,norm_one₁ ?_⟩,⟨norm_one₁ ?_,norm_one_of_sq ?_⟩,?_⟩
  · unfold localSize localCurv localGrad at hs; linarith only [hs,hy]
  · unfold intensity at h; linarith only [h,hc,sq_nonneg (localSize L g)]
  · unfold localSize localCurv localGrad at hs; linarith only [hs,hz]
  · unfold intensity at h; linarith only [h,ht,sq_nonneg (localSize L g)]
  · linarith only [L.unit,sq_nonneg L.a]
  · linarith only [L.vert,sq_nonneg L.a]
  · linarith only [L.unit,d₁_nonneg L.n]
  · simpa [Real.norm_eq_abs,abs_of_nonneg hb] using hu

theorem sample_exists {L : ℕ → Plane} {g : Seq} {b : ℕ → ℝ}
    (h : ∀ n, intensity (L n) (g n) = 1)
    (hb : ∀ n, 0 ≤ b n) (hu : ∀ n, b n ≤ 1) :
    ∃ P : Payload, ∃ σ : ℕ → ℕ, StrictMono σ ∧
      Tendsto (fun n => sample (L (σ n)) (g (σ n)) (b (σ n))) atTop (𝓝 P) := by
  have he : ∀ n, sample (L n) (g n) (b n) ∈ Metric.closedBall (0 : Payload) 1 :=
    fun n => by rw [Metric.mem_closedBall,dist_zero_right]; exact sample_bound (h n) (hb n) (hu n)
  obtain ⟨P,_,σ,hσ,hl⟩ := (isCompact_closedBall (0 : Payload) 1).tendsto_subseq he
  exact ⟨P,σ,hσ,hl⟩

end JSPPenrose.AMOuter.Curvature
