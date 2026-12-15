module
public import JSPPenrose.QuadraticRadiusHessian
public import JSPPenrose.CompactNondivergenceCalculus
public import JSPPenrose.EllipticMaximum

/-! A quantitative barrier at a constant Dirichlet face in unit coordinates. -/
@[expose] public section
noncomputable section
namespace JSPPenrose.FlatDirichlet
open Filter Metric Set CompactFlatHessian
open scoped Topology ContDiff RealInnerProductSpace
open EllipticPdes.Sobolev EllipticPdes.Regularity

private def normal : SpatialPoint →L[ℝ] ℝ :=
  PiLp.proj (𝕜 := ℝ) 2 (fun _ : SpatialIndex => ℝ) 0

private def faceBarrier (K M : ℝ) (x : SpatialPoint) : ℝ :=
  K * normal x - K * (normal x)^2 + (2*M) * quadraticRadius x

private theorem faceBarrier_smooth (K M : ℝ) : ContDiff ℝ ∞ (faceBarrier K M) :=
  ((contDiff_const.mul normal.contDiff).sub
    (contDiff_const.mul (normal.contDiff.pow 2))).add
      (contDiff_const.mul quadraticRadius_contDiff)

private theorem faceBarrier_first (K M : ℝ) (x : SpatialPoint) (j : SpatialIndex) :
    partialDerivative j (faceBarrier K M) x =
      K * normal (spatialDirection j) -
        (2*K*normal (spatialDirection j)) * normal x + (2*M) * x j := by
  have h := (((normal.hasFDerivAt.const_mul K).sub
    ((normal.hasFDerivAt.mul normal.hasFDerivAt).const_mul K)).add
      ((hasFDerivAt_quadraticRadius x).const_mul (2*M)))
  have hf : faceBarrier K M = fun y => K * normal y - K * (normal y * normal y) +
      (2*M) * quadraticRadius y := by funext; simp only [faceBarrier,pow_two]
  have hd := h.fderiv
  change fderiv ℝ (fun y => K * normal y - K * (normal y * normal y) +
      (2*M) * quadraticRadius y) x = _ at hd
  rw [partialDerivative,hf,hd]
  simp only [add_apply,sub_apply,smul_apply,smul_eq_mul]
  have hquad := quadraticRadius_partial j x
  rw [partialDerivative,(hasFDerivAt_quadraticRadius x).fderiv] at hquad
  rw [hquad]
  ring

private theorem faceBarrier_second (K M : ℝ) (x : SpatialPoint) (i j : SpatialIndex) :
    partialDerivative i (partialDerivative j (faceBarrier K M)) x =
      -(2*K) * (if i = 0 ∧ j = 0 then 1 else 0) +
        (2*M) * (1 : CovariantTensor) i j := by
  let c := (PiLp.proj (𝕜 := ℝ) 2 (fun _ : SpatialIndex => ℝ) j)
  have hh := ((hasFDerivAt_const (K * normal (spatialDirection j)) x).sub
    (normal.hasFDerivAt.const_mul (2*K*normal (spatialDirection j)))).add
      (c.hasFDerivAt.const_mul (2*M))
  rw [show partialDerivative j (faceBarrier K M) = _ from funext (fun x => faceBarrier_first K M x j)]
  change fderiv ℝ (fun y => K * normal (spatialDirection j) -
    2*K*normal (spatialDirection j)*normal y + 2*M*c y) x (spatialDirection i) = _
  have hd := hh.fderiv
  change fderiv ℝ (fun y => K * normal (spatialDirection j) -
    2*K*normal (spatialDirection j)*normal y + 2*M*c y) x = _ at hd
  rw [hd]
  clear hd hh
  by_cases hi : i = 0 <;> by_cases hj : j = 0 <;> by_cases hij : i=j <;>
    simp_all [c,normal,spatialDirection,Matrix.one_apply,eq_comm]

private theorem principal_faceBarrier (A : TensorField) (K M : ℝ) (x : SpatialPoint) :
    principalValue A (faceBarrier K M) x = 2*K*A x 0 0 - 2*M*(∑ i, A x i i) := by
  simp only [principalValue,partialD_eq_partialDerivative,faceBarrier_second]
  simp [Fin.sum_univ_three,Matrix.one_apply]
  ring

private theorem principal_eq_operator (A : TensorField) {f : SpatialPoint → ℝ}
    {x : SpatialPoint} (hf : ContDiffAt ℝ 2 f x) :
    principalValue A f x = Elliptic.nondivOperator (fun x => Elliptic.matrixCLM (A x))
      (fun _ => 0) (fun _ => 0) f x := by
  rw [principalValue_eq_negative_trace hf,Elliptic.nondivOperator]
  simp

/-- A half-ball estimate with explicit dependence on the ellipticity and source.
The face value is zero after subtracting its constant Dirichlet datum. -/
theorem halfball_value_barrier (A : TensorField) (f : SpatialPoint → ℝ)
    {M S lower upper : ℝ} (hM : 0 ≤ M) (hS : 0 ≤ S) (hlower : 0 < lower)
    (hupper : 0 ≤ upper)
    (hf : ContDiffOn ℝ 2 f (ball 0 1 ∩ {x | 0 < x 0}))
    (hc : ContinuousOn f (closedBall 0 1 ∩ {x | 0 ≤ x 0}))
    (hvalue : ∀ x ∈ closedBall (0:SpatialPoint) 1 ∩ {y | 0 ≤ y 0}, |f x| ≤ M)
    (hface : ∀ x ∈ closedBall (0:SpatialPoint) 1, x 0 = 0 → f x = 0)
    (hA : ∀ x ∈ ball (0:SpatialPoint) 1 ∩ {y | 0 < y 0},
      (Elliptic.matrixCLM (A x) : SpatialPoint →ₗ[ℝ] SpatialPoint).IsSymmetric ∧
      (∀ v, 0 ≤ ⟪Elliptic.matrixCLM (A x) v,v⟫) ∧ lower ≤ A x 0 0 ∧
      (∑ i, A x i i) ≤ upper ∧ |principalValue A f x| ≤ S) :
    let K := (S + 2*M*upper + 1)/(2*lower)
    ∀ x ∈ closedBall (0:SpatialPoint) 1 ∩ {y | 0 ≤ y 0},
      |f x| ≤ K*x 0*(1-x 0) + M*‖x‖^2 := by
  intro K
  let O := ball (0:SpatialPoint) 1 ∩ {y | 0 < y 0}
  let D := closedBall (0:SpatialPoint) 1 ∩ {y | 0 ≤ y 0}
  have hO : IsOpen O := isOpen_ball.inter (isOpen_lt continuous_const normal.continuous)
  have hOD : O ⊆ D := by
    intro x hx
    exact ⟨ball_subset_closedBall hx.1,(show 0 < x 0 from hx.2).le⟩
  have hD : IsCompact D := (isCompact_closedBall (0:SpatialPoint) 1).inter_right (isClosed_le continuous_const normal.continuous)
  have hb : ContDiff ℝ 2 (faceBarrier K M) := (faceBarrier_smooth K M).of_le (by norm_num)
  have hK : 0 ≤ K := by dsimp only [K]; positivity
  have hbval (x : SpatialPoint) : faceBarrier K M x = K*x 0*(1-x 0)+M*‖x‖^2 := by
    change K*x 0-K*(x 0)^2+2*M*((1/2)*‖x‖^2) = _
    ring
  have edge (x : SpatialPoint) (hx : x ∈ D) (ho : x ∉ O) : |f x| ≤ faceBarrier K M x := by
    have hn : ‖x‖ ≤ 1 := by simpa only [mem_closedBall,dist_zero_right] using hx.1
    have ht : x 0 ≤ 1 := (le_abs_self _).trans ((PiLp.norm_apply_le x 0).trans hn)
    rw [hbval]
    by_cases h : x 0 = 0
    · rw [hface x hx.1 h,h,abs_zero]
      positivity
    have hx0 : 0 < x 0 := lt_of_le_of_ne hx.2 (Ne.symm h)
    have hxnorm : ‖x‖ = 1 := hn.antisymm (le_of_not_gt fun hc => ho ⟨by simpa using hc,hx0⟩)
    rw [hxnorm,one_pow,mul_one]
    exact (hvalue x hx).trans (le_add_of_nonneg_left (mul_nonneg (mul_nonneg hK hx.2) (sub_nonneg.mpr ht)))
  have upperControl (g : SpatialPoint → ℝ) (hg : ContDiffOn ℝ 2 g O)
      (hgc : ContinuousOn g D)
      (hs : ∀ x ∈ O, principalValue A g x ≤ S)
      (he : ∀ x ∈ D, x ∉ O → g x ≤ faceBarrier K M x) :
      ∀ x ∈ D, g x ≤ faceBarrier K M x := by
    obtain ⟨z,hz,hmax⟩ := hD.exists_isMaxOn (show D.Nonempty from
      ⟨0,mem_closedBall_self (by norm_num),by simp⟩) (hgc.sub hb.continuous.continuousOn)
    intro x hx
    have hle := hmax hx
    change g x - faceBarrier K M x ≤ g z - faceBarrier K M z at hle
    by_cases hzO : z ∈ O
    · exfalso
      have hgAt := hg.contDiffAt (hO.mem_nhds hzO)
      have hbAt := hb.contDiffAt (x := z)
      have hlocal : IsLocalMax (fun y => g y-faceBarrier K M y) z :=
        hmax.isLocalMax (mem_of_superset (hO.mem_nhds hzO) hOD)
      obtain ⟨hsymm,hpsd,hn,ht,_⟩ := hA z hzO
      have hop := Elliptic.le_nondivOperator_of_isLocalMax (b := fun _ => 0) (c := fun _ => 0)
        (A := fun y => Elliptic.matrixCLM (A y)) hsymm hpsd (hgAt.sub hbAt) hlocal
      rw [Elliptic.nondivOperator_sub _ _ _ hgAt hbAt,← principal_eq_operator A hgAt,
        ← principal_eq_operator A hbAt,principal_faceBarrier] at hop
      have hk : 2*K*lower = S+2*M*upper+1 := by dsimp only [K]; field_simp
      nlinarith only [hop,hs z hzO,hk,mul_nonneg (mul_nonneg (by norm_num : (0:ℝ) ≤ 2) hK)
        (sub_nonneg.mpr hn),mul_nonneg (mul_nonneg (by norm_num : (0:ℝ) ≤ 2) hM) (sub_nonneg.mpr ht)]
    · linarith [he z hz hzO]
  have hup := upperControl f hf hc (fun x hx => (le_abs_self _).trans (hA x hx).2.2.2.2)
    (fun x hx ho => (le_abs_self _).trans (edge x hx ho))
  have hd := upperControl (fun x => -f x) hf.neg hc.neg (fun x hx => by
    have hfAt := hf.contDiffAt (hO.mem_nhds hx)
    rw [principal_eq_operator A hfAt.neg,Elliptic.nondivOperator_neg _ _ _ hfAt,← principal_eq_operator A hfAt]
    exact (neg_le_abs _).trans (hA x hx).2.2.2.2)
    (fun x hx ho => (neg_le_abs _).trans (edge x hx ho))
  intro x hx
  rw [← hbval]
  exact abs_le.mpr ⟨by linarith [hd x hx],hup x hx⟩
/-- Differentiating both sides of the same one-sided comparison controls the full
derivative and forces it to vanish along every tangent vector to the face. -/
theorem halfball_derivative_of_value_barrier (f : SpatialPoint → ℝ) (K M : ℝ)
    (hf : DifferentiableAt ℝ f 0) (hzero : f 0 = 0) (hK : 0 ≤ K)
    (hbarrier : ∀ x ∈ closedBall (0:SpatialPoint) 1 ∩ {y | 0 ≤ y 0},
      |f x| ≤ K*x 0*(1-x 0) + M*‖x‖^2) :
    (∀ v : SpatialPoint, |fderiv ℝ f 0 v| ≤ K*|v 0|) ∧ ‖fderiv ℝ f 0‖ ≤ K := by
  let D := closedBall (0:SpatialPoint) 1 ∩ {y | 0 ≤ y 0}
  have htangent (v : SpatialPoint) (hv : 0 ≤ v 0) : v ∈ posTangentConeAt D 0 := by
    apply mem_posTangentConeAt_of_frequently_mem
    apply Filter.Eventually.frequently
    have ht : Tendsto (fun t : ℝ => t • v) (𝓝[>] 0) (𝓝 0) := by
      have hc : ContinuousAt (fun t : ℝ => t • v) 0 :=
        (continuous_id.smul (continuous_const (y := v))).continuousAt
      simpa only [zero_smul] using hc.tendsto.mono_left (nhdsWithin_le_nhds (s := Set.Ioi 0))
    filter_upwards [ht (isOpen_ball.mem_nhds (mem_ball_self (by norm_num : (0:ℝ)<1))),
      self_mem_nhdsWithin] with t hball hpos
    rw [zero_add]
    refine ⟨ball_subset_closedBall hball,?_⟩
    exact mul_nonneg (show 0<t from hpos).le hv
  have hb0 : faceBarrier K M 0 = 0 := by simp [faceBarrier,quadraticRadius]
  have hb' : HasFDerivAt (faceBarrier K M) (K • normal) 0 := by
    have h := (((normal.hasFDerivAt (x := 0)).const_mul K).sub
      ((normal.hasFDerivAt.mul normal.hasFDerivAt).const_mul K)).add
        ((hasFDerivAt_quadraticRadius 0).const_mul (2*M))
    convert h using 1
    · funext x
      simp [faceBarrier,pow_two]
    · simp
  have compare (g : SpatialPoint → ℝ) (hg : DifferentiableAt ℝ g 0) (hg0 : g 0=0)
      (hgB : ∀ x ∈ D, g x ≤ faceBarrier K M x) (v : SpatialPoint) (hv : 0 ≤ v 0) :
      fderiv ℝ g 0 v ≤ K*v 0 := by
    have hm : IsMaxOn (fun x => g x - faceBarrier K M x) D 0 := by
      intro x hx
      change g x-faceBarrier K M x ≤ g 0-faceBarrier K M 0
      linarith [hgB x hx,hg0,hb0]
    have h := hm.isLocalMaxOn.hasFDerivWithinAt_nonpos
      (hg.hasFDerivAt.sub hb').hasFDerivWithinAt (htangent v hv)
    change fderiv ℝ g 0 v - K*v 0 ≤ 0 at h
    linarith
  have hbval (x : SpatialPoint) : K*x 0*(1-x 0)+M*‖x‖^2 = faceBarrier K M x := by
    change _ = K*x 0-K*(x 0)^2+2*M*((1/2)*‖x‖^2)
    ring
  have hd (v : SpatialPoint) (hv : 0 ≤ v 0) : |fderiv ℝ f 0 v| ≤ K*|v 0| := by
    rw [abs_of_nonneg hv]
    have hi := compare f hf hzero (fun x hx => (le_abs_self _).trans
      ((hbarrier x hx).trans_eq (hbval x))) v hv
    have lo := compare (fun x => -f x) hf.neg (by simp [hzero]) (fun x hx =>
      (neg_le_abs _).trans ((hbarrier x hx).trans_eq (hbval x))) v hv
    change (fderiv ℝ (-f) 0) v ≤ K*v 0 at lo
    rw [hf.hasFDerivAt.neg.fderiv] at lo
    exact abs_le.mpr ⟨by simpa only [neg_apply,neg_le] using lo,hi⟩
  have hall (v : SpatialPoint) : |fderiv ℝ f 0 v| ≤ K*|v 0| := by
    rcases le_total 0 (v 0) with h|h
    · exact hd v h
    · simpa using hd (-v) (show 0 ≤ -(v 0) by linarith)
  refine ⟨hall,(fderiv ℝ f 0).opNorm_le_bound hK (fun v => ?_)⟩
  exact (hall v).trans (mul_le_mul_of_nonneg_left (PiLp.norm_apply_le v 0) hK)

end JSPPenrose.FlatDirichlet
#print axioms JSPPenrose.FlatDirichlet.halfball_value_barrier
#print axioms JSPPenrose.FlatDirichlet.halfball_derivative_of_value_barrier
