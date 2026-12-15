import JSPPenrose.AMOuterTableEnergy

/-! Uniform ellipticity of the rotated equation near an orthonormal chart centre. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000
namespace JSPPenrose.AMOuter.Curvature

open Filter Set Metric
open scoped Topology ContDiff
namespace Higher

open scoped RealInnerProductSpace

theorem diag_norm (x : SpatialPoint) :
    d₁ (fun i => x i) (fun i => x i) = ‖x‖^2 := by
  rw [EuclideanSpace.norm_sq_eq]
  simp only [d₁,Real.norm_eq_abs,sq_abs,← sq]

theorem diag_vec (v : V₁) : d₁ v v = ‖vec v‖^2 := diag_norm (vec v)

theorem norm_zero {v : V₁} (h : d₁ v v = 0) : v = 0 := by
  rw [diag_vec,sq_eq_zero_iff,norm_eq_zero] at h
  exact funext fun i => congrArg (fun z : SpatialPoint => z i) h

theorem test_one {A : V₂} {c : ℝ} (h : ∀ v, d₁ v v = 1 → c ≤ bil A v v) :
    coercive A c := by
  intro v
  rcases (d₁_nonneg v).eq_or_lt with he|he
  · rw [norm_zero he.symm]; simp [bil,d₁]
  let a := (Real.sqrt (d₁ v v))⁻¹
  have hp : 0 < a := by unfold a; positivity
  have hq : d₁ (a • v) (a • v) = 1 := by
    rw [d₁_smul_left,d₁_smul_right,← mul_assoc,← sq,show a = (Real.sqrt (d₁ v v))⁻¹ from rfl,
      inv_pow,Real.sq_sqrt he.le,inv_mul_cancel₀ he.ne']
  have hi := h _ hq
  rw [bil_smul_left,bil_smul_right] at hi
  rw [d₁_smul_left,d₁_smul_right] at hq
  exact le_of_mul_le_mul_left (by
    linarith only [hi,congrArg (fun z : ℝ => c * z) hq]) (by positivity : 0 < a^2)

theorem coercive_near {A : V₂} {c d : ℝ} (h : coercive A d) (hd : c < d) :
    ∀ᶠ B in 𝓝 A, coercive B c := by
  have hh : ∀ᶠ B in 𝓝 A, ∀ v ∈ sphere (0 : SpatialPoint) 1,
      c < bil B (fun i => v i) (fun i => v i) := by
    apply (isCompact_sphere (0 : SpatialPoint) 1).eventually_forall_of_forall_eventually
    intro v hv
    rw [mem_sphere,dist_zero_right] at hv
    have hc : Continuous (fun t : V₂ × SpatialPoint =>
        bil t.1 (fun i => t.2 i) (fun i => t.2 i)) := by
      simp only [bil_sum]; fun_prop
    have hx := h (fun i => v i)
    rw [diag_norm,hv,one_pow,mul_one] at hx
    exact (hc.tendsto (A,v)).eventually (lt_mem_nhds (hd.trans_le hx))
  filter_upwards [hh] with B hB
  apply test_one
  intro v hv
  exact (hB (vec v) (by
    rw [mem_sphere,dist_zero_right,← Real.sqrt_sq (norm_nonneg _),← diag_vec,hv,Real.sqrt_one])).le

theorem tangent_eye (L : Plane) (X : V₁) :
    tangentInv L X eye = graphInv eye X := by
  ext i j
  have hz (x y : V₁) : bil 0 x y = 0 := by simp [bil,mv,d₁]
  simp [graphInv,tangentInv,ambientLength,ambientMixed,hz,Wsq,bil_eye,mv_eye,ot]

theorem tangent_eye_coercive (L : Plane) (X : V₁) (hX : d₁ X X ≤ 16) :
    coercive (tangentInv L X eye) (1/17) := by
  rw [tangent_eye]
  intro v
  rw [bil_graphInv,Wsq,bil_eye,bil_eye,bil_eye,← sq]
  have hp := add_pos_of_pos_of_nonneg zero_lt_one (d₁_nonneg X)
  rw [← div_eq_inv_mul,le_sub_comm,div_le_iff₀ hp]
  linarith only [d₁_cs v X,mul_le_mul_of_nonneg_left hX (d₁_nonneg v)]

theorem tangent_near (L : Plane) : ∀ᶠ G in 𝓝 eye, ∀ X, d₁ X X ≤ 16 →
    1/2 ≤ ambientLength L X G ∧ coercive (tangentInv L X G) (1/32) := by
  let X (z : V₂ × SpatialPoint) := fun i => z.2 i
  let ℓ (z : V₂ × SpatialPoint) := ambientLength L (X z) z.1
  have hℓ : Continuous ℓ := by
    simp only [ℓ,ambientLength,X,bil_sum,d₁,conormal,Pi.sub_apply]
    fun_prop
  have hh : ∀ᶠ G in 𝓝 eye, ∀ p ∈ closedBall (0 : SpatialPoint) 4,
      1/2 ≤ ℓ (G,p) ∧ coercive (tangentInv L (X (G,p)) G) (1/32) := by
    apply (isCompact_closedBall (0 : SpatialPoint) 4).eventually_forall_of_forall_eventually
    intro p hp
    have hv : d₁ (X (eye,p)) (X (eye,p)) ≤ 16 := by
      rw [mem_closedBall,dist_zero_right] at hp
      rw [show X (eye,p) = fun i => p i by rfl,diag_norm]
      nlinarith [norm_nonneg p]
    have hl : 1/2 < ℓ (eye,p) := by
      have hz (x y : V₁) : bil 0 x y = 0 := by simp [bil,mv,d₁]
      simp only [ℓ,ambientLength,sub_self,hz,add_zero]
      linarith [d₁_nonneg (X (eye,p))]
    have hi := hℓ.continuousAt.inv₀ (show ℓ (eye,p) ≠ 0 by linarith)
    have ht : ContinuousAt (fun z => tangentInv L (X z) z.1) (eye,p) := by
      apply continuousAt_pi.mpr
      intro i; apply continuousAt_pi.mpr; intro j
      change ContinuousAt (fun z => eye i j + bil (z.1 - eye) (L.U i) (L.U j) -
        (ℓ z)⁻¹ * (ambientMixed L (X z) z.1 i * ambientMixed L (X z) z.1 j)) _
      have ha : Continuous (fun z : V₂ × SpatialPoint =>
          eye i j + bil (z.1 - eye) (L.U i) (L.U j)) := by
        simp only [bil_sum,Pi.sub_apply]; fun_prop
      have hm (a : I) : Continuous (fun z : V₂ × SpatialPoint =>
          ambientMixed L (X z) z.1 a) := by
        simp only [ambientMixed,X,bil_sum,Pi.sub_apply,conormal]
        fun_prop
      exact ha.continuousAt.sub (hi.mul ((hm i).continuousAt.mul (hm j).continuousAt))
    exact ((hℓ.tendsto _).eventually (le_mem_nhds hl)).and (ht.eventually
      (coercive_near (tangent_eye_coercive L _ hv) (show (1:ℝ)/32 < 1/17 by norm_num)))
  filter_upwards [hh] with G hG v hv
  apply hG (vec v)
  rw [mem_closedBall,dist_zero_right]
  rw [diag_vec] at hv
  nlinarith

end Higher

end JSPPenrose.AMOuter.Curvature
