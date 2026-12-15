module
public import DirichletFaceBarrier
public import JSPPenrose.EllipticStrongMaximum

/-! Propagation from a positive interior ball to a linear lower bound at a flat face. -/
@[expose] public section
noncomputable section
namespace JSPPenrose.FlatDirichlet
open Filter Metric Set Elliptic
open scoped Topology RealInnerProductSpace ContDiff

/-- A quantitative annular comparison. Its strength includes a nonzero,
uniformly bounded source, with no continuity modulus on the coefficients. -/
theorem interior_ball_lower_barrier
    (A : SpatialPoint → SpatialPoint →L[ℝ] SpatialPoint) (u : SpatialPoint → ℝ)
    (z : SpatialPoint) {R a θ T b : ℝ} (hR : 0 < R) (ha : 0 < a)
    (hθ : 0 < θ) (hT : 0 ≤ T) (hb : 0 < b)
    (hA : IsUniformlyElliptic A (ball z R) θ)
    (htr : ∀ x ∈ ball z R, LinearMap.trace ℝ SpatialPoint (A x : SpatialPoint →ₗ[ℝ] SpatialPoint) ≤ T)
    (hu : ContDiffOn ℝ 2 u (ball z R))
    (hc : ContinuousOn u (closedBall z R))
    (hnonneg : ∀ x ∈ closedBall z R, 0 ≤ u x)
    (hcore : ∀ x ∈ closedBall z R ∩ closedBall z a, b ≤ u x) :
    let L := (T+1)/(θ*a^2)
    let ε := b*L*Real.exp (-L*R^2)
    (∀ x ∈ ball z R, |nondivOperator A (fun _ => 0) (fun _ => 0) u x| ≤ ε) →
    ∀ x ∈ closedBall z R, b*barrier L R z x ≤ u x := by
  intro L ε hsource
  have hL : 0<L := by dsimp [L]; positivity
  have hid : L*(θ*a^2) = T+1 := div_mul_cancel₀ _ (by positivity)
  have hbar (y : SpatialPoint) : barrier L R z y ≤ 1 := by
    have he : Real.exp (-L*‖y-z‖^2) ≤ 1 := Real.exp_le_one_iff.mpr
      (mul_nonpos_of_nonpos_of_nonneg (by linarith) (sq_nonneg _))
    dsimp only [barrier,barrierExp]
    linarith [Real.exp_pos (-L*R^2)]
  have hbR : ContDiff ℝ 2 (barrier L R z) := contDiff_barrier _ _ _
  let v := fun x => (0:ℝ)+b*barrier L R z x
  have hv : ContDiff ℝ 2 v := contDiff_const.add (contDiff_const.mul hbR)
  obtain ⟨y,hy,hmax⟩ := (isCompact_closedBall z R).exists_isMaxOn
    ⟨z,mem_closedBall_self hR.le⟩ (hv.continuous.continuousOn.sub hc)
  intro x hx
  have hm := hmax hx
  change 0+b*barrier L R z x-u x ≤ 0+b*barrier L R z y-u y at hm
  by_cases hya : y ∈ closedBall z a
  · linarith [hcore y ⟨hy,hya⟩,mul_le_mul_of_nonneg_left (hbar y) hb.le]
  by_cases hyball : y ∈ ball z R
  · have huAt := hu.contDiffAt (isOpen_ball.mem_nhds hyball)
    have hvAt := hv.contDiffAt (x := y)
    have hlocal : IsLocalMax (fun q => v q-u q) y :=
      hmax.isLocalMax (mem_of_superset (isOpen_ball.mem_nhds hyball) ball_subset_closedBall)
    have hh := le_nondivOperator_of_isLocalMax (b := fun _ => 0) (c := fun _ => 0)
      (hA.symm y hyball) (hA.psd hyball) (hvAt.sub huAt) hlocal
    rw [nondivOperator_sub _ _ _ hvAt huAt] at hh
    dsimp only [v] at hh
    rw [nondivOperator_add_smul A _ _ contDiffAt_const hbR.contDiffAt,
      nondivOperator_const,nondivOperator_barrier] at hh
    simp only [zero_mul,zero_add,inner_zero_left,mul_zero,sub_zero,add_zero] at hh
    have hdist : a < ‖y-z‖ := by simpa [mem_closedBall,dist_eq_norm] using hya
    have hnorm : ‖y-z‖ ≤ R := by simpa only [mem_closedBall,dist_eq_norm] using hy
    have hq : θ*a^2 ≤ ⟪y-z,A y (y-z)⟫ := by
      rw [real_inner_comm]
      exact (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ ha.le hdist.le 2) hθ.le).trans
        (hA.coercive y hyball _)
    have ht := htr y hyball
    have hest : 2*L*LinearMap.trace ℝ SpatialPoint (A y : SpatialPoint →ₗ[ℝ] SpatialPoint) -
        4*L^2*⟪y-z,A y (y-z)⟫ ≤ -(2*L) := by
      have hq' := mul_le_mul_of_nonneg_left hq hL.le
      rw [hid] at hq'
      have := mul_le_mul_of_nonneg_left hq' (show 0 ≤ 4*L by positivity)
      nlinarith only [this,mul_le_mul_of_nonneg_left ht (show 0 ≤ 2*L by positivity),hT,hL,
        mul_nonneg hT hL.le]
    have he : Real.exp (-L*R^2) ≤ barrierExp L z y := by
      apply Real.exp_le_exp.mpr
      exact mul_le_mul_of_nonpos_left (pow_le_pow_left₀ (norm_nonneg _) hnorm 2) (by linarith)
    have hneg := mul_le_mul_of_nonneg_left hest (barrierExp_pos L z y).le
    have hlast := mul_le_mul_of_nonpos_right he (show -(2*L) ≤ 0 by linarith)
    have hup := mul_le_mul_of_nonneg_left (hneg.trans hlast) hb.le
    have hlo := (abs_le.mp (hsource y hyball)).1
    dsimp only [ε] at hlo
    exfalso
    nlinarith only [hh,hup,hlo,mul_pos (mul_pos hb hL) (Real.exp_pos (-L*R^2))]
  · have hd : dist y z = R := (mem_closedBall.mp hy).antisymm
      (le_of_not_gt (fun h => hyball (mem_ball.mpr h)))
    rw [barrier_eq_zero L hd] at hm
    linarith [hnonneg y hy]

/-- Moving the center of the tangent ball along the face turns positivity on
one fixed interior ball into a normal linear lower bound on a half-ball. -/
theorem positive_core_to_boundary_slope {a θ T b : ℝ}
    (ha : 0<a) (hθ : 0<θ) (hT : 0≤T) (hb : 0<b) :
    ∃ ρ > (0:ℝ), ρ ≤ 1/16 ∧ ∃ ε > (0:ℝ), ∃ gain > (0:ℝ),
    ∀ (A : SpatialPoint → SpatialPoint →L[ℝ] SpatialPoint) (u : SpatialPoint → ℝ),
      let O := ball (0:SpatialPoint) 1 ∩ {y | 0<y 0}
      let D := closedBall (0:SpatialPoint) 1 ∩ {y | 0≤y 0}
      IsUniformlyElliptic A O θ →
      (∀ x ∈ O, LinearMap.trace ℝ SpatialPoint (A x : SpatialPoint →ₗ[ℝ] SpatialPoint) ≤ T) →
      ContDiffOn ℝ 2 u O → ContinuousOn u D → (∀ x ∈ D, 0 ≤ u x) →
      (∀ x ∈ D ∩ closedBall ((1/4:ℝ) • spatialDirection 0) a, b ≤ u x) →
      (∀ x ∈ O, |nondivOperator A (fun _ => 0) (fun _ => 0) u x| ≤ ε) →
      ∀ x ∈ closedBall (0:SpatialPoint) ρ ∩ {y | 0≤y 0}, gain*x 0 ≤ u x := by
  let R := (1/4:ℝ)
  let L := (T+1)/(θ*(a/2)^2)
  let ρ := min (a/4) (1/16)
  let ε := b*L*Real.exp (-L*R^2)
  have hR : 0<R := by norm_num [R]
  have hL : 0<L := by dsimp [L]; positivity
  have hρ : 0<ρ := lt_min (by positivity) (by norm_num)
  have hρ1 : ρ ≤ 1/16 := min_le_right _ _
  have hρa : ρ ≤ a/4 := min_le_left _ _
  refine ⟨ρ,hρ,hρ1,ε,by dsimp [ε]; positivity,
    b*Real.exp (-L*R^2)*L*R,by positivity,?_⟩
  intro A u O D hA htr hu huc hn hcore hs x hx
  let n := spatialDirection (0:SpatialIndex)
  let z := x+(R-x 0) • n
  have hnn : ‖n‖=1 := by simp [n,spatialDirection]
  have hn0 : n 0=1 := by simp [n,spatialDirection]
  have hxN : ‖x‖≤ρ := by simpa using hx.1
  have hx0 : 0≤x 0 := hx.2
  have hxR : x 0 ≤ R := (le_abs_self _).trans ((PiLp.norm_apply_le x 0).trans (hxN.trans
    (hρ1.trans (by norm_num [R]))))
  have hxz : dist x z = R-x 0 := by
    rw [dist_comm,dist_eq_norm]
    simp [z,norm_smul,hnn,Real.norm_of_nonneg (sub_nonneg.mpr hxR)]
  have hz0 : z 0=R := by change x 0+(R-x 0)*n 0=R; rw [hn0]; ring
  have hzC : dist z (R • n) ≤ 2*ρ := by
    rw [dist_eq_norm,show z-R • n = x-(x 0) • n by dsimp only [z]; rw [sub_smul]; abel]
    have h := norm_sub_le x (x 0 • n)
    rw [norm_smul,hnn,mul_one] at h
    linarith [PiLp.norm_apply_le x 0]
  have hzN : ‖z‖ ≤ R+2*ρ := by
    have h := dist_triangle z (R • n) 0
    simp only [dist_zero_right,norm_smul,hnn,mul_one,Real.norm_of_nonneg hR.le] at h
    linarith
  have hdSub : closedBall z R ⊆ D := by
    intro y hy
    have hd := mem_closedBall.mp hy
    have hd0 := dist_triangle y z 0
    rw [dist_zero_right,dist_zero_right] at hd0
    have hcoord : |y 0-z 0| ≤ dist y z := by
      simpa only [dist_eq_norm,PiLp.sub_apply,Real.norm_eq_abs] using PiLp.norm_apply_le (y-z) 0
    rw [hz0] at hcoord
    refine ⟨mem_closedBall.mpr (by rw [dist_zero_right]; dsimp only [R] at *; linarith),?_⟩
    exact show 0≤y 0 by linarith [(abs_le.mp (hcoord.trans hd)).1]
  have hoSub : ball z R ⊆ O := by
    intro y hy
    have hd := mem_ball.mp hy
    have hd0 := dist_triangle y z 0
    rw [dist_zero_right,dist_zero_right] at hd0
    have hcoord : |y 0-z 0| ≤ dist y z := by
      simpa only [dist_eq_norm,PiLp.sub_apply,Real.norm_eq_abs] using PiLp.norm_apply_le (y-z) 0
    rw [hz0] at hcoord
    refine ⟨mem_ball.mpr (by rw [dist_zero_right]; dsimp only [R] at *; linarith),?_⟩
    exact show 0<y 0 by linarith [(abs_lt.mp (hcoord.trans_lt hd)).1]
  have h := interior_ball_lower_barrier A u z hR (show 0<a/2 by positivity) hθ hT hb
    (hA.mono hoSub) (fun y hy => htr y (hoSub hy)) (hu.mono hoSub) (huc.mono hdSub)
    (fun y hy => hn y (hdSub hy)) (fun y hy => hcore y ⟨hdSub hy.1,mem_closedBall.mpr
      ((dist_triangle y z (R • n)).trans (by linarith [mem_closedBall.mp hy.2]))⟩)
    (fun y hy => hs y (hoSub hy)) x (mem_closedBall.mpr (hxz.trans_le (by linarith)))
  change b * barrier L R z x ≤ u x at h
  have hbar : L*R*x 0*Real.exp (-L*R^2) ≤ barrier L R z x := by
    have hquad : R*x 0 ≤ R^2-(R-x 0)^2 := by
      nlinarith only [mul_nonneg hx0 (sub_nonneg.mpr hxR)]
    have hexp := Real.add_one_le_exp (L*(R^2-(R-x 0)^2))
    have he := mul_le_mul_of_nonneg_right hexp (Real.exp_pos (-L*R^2)).le
    rw [← Real.exp_add,show L*(R^2-(R-x 0)^2)+ -L*R^2= -L*(R-x 0)^2 by ring] at he
    simp only [barrier,barrierExp,← dist_eq_norm,hxz]
    have hlow := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hquad hL.le)
      (Real.exp_pos (-L*R^2)).le
    linarith only [he,hlow]
  calc _ = b*(L*R*x 0*Real.exp (-L*R^2)) := by ring
       _ ≤ b*barrier L R z x := mul_le_mul_of_nonneg_left hbar hb.le
       _ ≤ u x := h

/-- An oscillation estimate in a single interior ball improves at least one
of the two bounding normal slopes on the entire smaller half-ball. -/
theorem boundary_slope_interval_contraction_of_interior_modulus {a θ T : ℝ}
    (ha : 0<a) (hθ : 0<θ) (hT : 0≤T) :
    ∃ ρ > (0:ℝ), ρ ≤ 1/16 ∧ ∃ ε > (0:ℝ), ∃ γ > (0:ℝ), γ ≤ 1/2 ∧
    ∀ (A : SpatialPoint → SpatialPoint →L[ℝ] SpatialPoint) (u : SpatialPoint → ℝ),
      let O := ball (0:SpatialPoint) 1 ∩ {y | 0<y 0}
      let D := closedBall (0:SpatialPoint) 1 ∩ {y | 0≤y 0}
      let z := (1/4:ℝ) • spatialDirection 0
      IsUniformlyElliptic A O θ →
      (∀ x ∈ O, LinearMap.trace ℝ SpatialPoint (A x : SpatialPoint →ₗ[ℝ] SpatialPoint) ≤ T) →
      ContDiffOn ℝ 2 u O → ContinuousOn u D → (∀ x ∈ D, 0 ≤ u x ∧ u x ≤ x 0) →
      (∀ x ∈ O, |nondivOperator A (fun _ => 0) (fun _ => 0) u x| ≤ ε) →
      (∀ x ∈ D ∩ closedBall z a, |u x-u z| ≤ 1/16) →
      ∃ low high : ℝ, 0 ≤ low ∧ low ≤ high ∧ high ≤ 1 ∧ high-low=1-γ ∧
        ∀ x ∈ closedBall (0:SpatialPoint) ρ ∩ {y | 0≤y 0}, low*x 0 ≤ u x ∧ u x ≤ high*x 0 := by
  let c := min a (1/32:ℝ)
  have hc : 0<c := lt_min ha (by norm_num)
  obtain ⟨ρ,hρ,hρ1,ε,hε,g,hg,slope⟩ := positive_core_to_boundary_slope
    (a:=c) (b:=1/32) hc hθ hT (by norm_num)
  let γ := min g (1/2:ℝ)
  have hγ : 0<γ := lt_min hg (by norm_num)
  have hγ1 : γ ≤ 1/2 := min_le_right _ _
  have hγg : γ ≤ g := min_le_left _ _
  refine ⟨ρ,hρ,hρ1,ε,hε,γ,hγ,hγ1,?_⟩
  intro A u O D z hA htr hu huc hb hs hmo
  have hsmall : closedBall (0:SpatialPoint) ρ ∩ {y | 0≤y 0} ⊆ D :=
    inter_subset_inter (closedBall_subset_closedBall (hρ1.trans (by norm_num))) Subset.rfl
  have hmod (x : SpatialPoint) (hx : x ∈ D ∩ closedBall z c) :=
    hmo x ⟨hx.1,closedBall_subset_closedBall (min_le_left _ _) hx.2⟩
  by_cases hhigh : 1/8 ≤ u z
  · have h := slope A u hA htr hu huc (fun x hx => (hb x hx).1)
      (fun x hx => by linarith [(abs_le.mp (hmod x hx)).1]) hs
    refine ⟨γ,1,hγ.le,by linarith,le_rfl,rfl,fun x hx => ?_⟩
    exact ⟨(mul_le_mul_of_nonneg_right hγg hx.2).trans (h x hx),by simpa using (hb x (hsmall hx)).2⟩
  · let n : SpatialPoint →L[ℝ] ℝ := PiLp.proj (𝕜:=ℝ) 2 (fun _ : SpatialIndex => ℝ) 0
    let v := fun x => n x-u x
    have hv : ContDiffOn ℝ 2 v O := n.contDiff.contDiffOn.sub hu
    have hvc : ContinuousOn v D := n.continuous.continuousOn.sub huc
    have hnz : z 0=1/4 := by simp [z,spatialDirection]
    have hk (x : SpatialPoint) (hx : x ∈ D ∩ closedBall z c) : 1/32 ≤ v x := by
      have hcoord : |x 0-z 0| ≤ dist x z := by
        simpa only [dist_eq_norm,PiLp.sub_apply,Real.norm_eq_abs] using PiLp.norm_apply_le (x-z) 0
      have hxl := (abs_le.mp ((hcoord.trans (mem_closedBall.mp hx.2)).trans
        (min_le_right a (1/32:ℝ)))).1
      change 1/32 ≤ x 0-u x
      linarith [(abs_le.mp (hmod x hx)).2]
    have hO : IsOpen O := isOpen_ball.inter (isOpen_lt continuous_const n.continuous)
    have hvsource (x : SpatialPoint) (hx : x ∈ O) :
        |nondivOperator A (fun _ => 0) (fun _ => 0) v x| ≤ ε := by
      have hnf : fderiv ℝ (fun y => fderiv ℝ n y) x = 0 := by simp [ContinuousLinearMap.fderiv]
      have hn : nondivOperator A (fun _ => 0) (fun _ => 0) n x = 0 := by
        rw [nondivOperator,traceHessian_eq_sum (stdOrthonormalBasis ℝ SpatialPoint)]
        simp [hnf]
      rw [show v = fun y => n y-u y from rfl,nondivOperator_sub _ _ _
        n.contDiff.contDiffAt (hu.contDiffAt (hO.mem_nhds hx)),hn,zero_sub,abs_neg]
      exact hs x hx
    have h := slope A v hA htr hv hvc (fun x hx => sub_nonneg.mpr (hb x hx).2) hk hvsource
    refine ⟨0,1-γ,le_rfl,by linarith,by linarith,by ring,fun x hx => ?_⟩
    have hm := (mul_le_mul_of_nonneg_right hγg (show 0≤x 0 from hx.2)).trans (h x hx)
    change γ*x 0 ≤ x 0-u x at hm
    exact ⟨by simpa using (hb x (hsmall hx)).1,by nlinarith only [hm]⟩

end JSPPenrose.FlatDirichlet
#print axioms JSPPenrose.FlatDirichlet.interior_ball_lower_barrier
#print axioms JSPPenrose.FlatDirichlet.positive_core_to_boundary_slope
#print axioms JSPPenrose.FlatDirichlet.boundary_slope_interval_contraction_of_interior_modulus
