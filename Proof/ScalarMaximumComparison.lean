import ProfileEstimates.InteriorHeightComparison

/-! The sign of a divergence-form source at a maximum of a C¹ scalar. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace JSPPenrose.FixedProfileJet
open Filter MeasureTheory Metric Set ClosedFloorEstimates
open EllipticPdes.Sobolev EllipticPdes.Regularity EllipticPdes.Embedding
open scoped Topology ContDiff

/-- At an interior maximum the signed right side of div(A Dz) = S is
nonpositive. The coefficients need only be individually C¹ near the maximum.
The local ellipticity constants can depend on the solution. -/
theorem source_nonpos_at_C1_max {U : Set SpatialPoint} (ho : IsOpen U)
    (z S : SpatialPoint → ℝ) (A : TensorField) (hz : ContDiffOn ℝ 1 z U)
    (hS : ContinuousOn S U) (x : SpatialPoint) (hx : x∈U)
    (hmax : ∀ y∈U, z y≤z x) (ha : ∀ i k, ContDiffAt ℝ 1 (fun y => A y i k) x)
    (lam : ℝ) (hl : 0<lam)
    (ell : ∀ v : CartesianPoint, lam*(∑ i, (v i)^2)≤∑ i, ∑ k, A x i k*v i*v k)
    (hw : ∀ r : ℝ, closedBall x r⊆U → ∀ φ : SpatialPoint → ℝ,
      ContDiff ℝ (⊤ : ℕ∞) φ → HasCompactSupport φ → tsupport φ⊆ball x r →
      (∑ k, ∫ y in ball x r, (∑ i, A y i k*partialDerivative i z y)*partialDerivative k φ y) =
        ∫ y in ball x r, -S y*φ y) : S x≤0 := by
  by_contra! hpos
  obtain ⟨L,hL,hb,hc,hm⟩ := local_height_operator_of_coercive_matrix A x ha lam hl ell
  have near : ∀ᶠ y in 𝓝 x, y∈U ∧ ∀ i k, L.a y i k=A y i k :=
    Filter.Eventually.and (ho.mem_nhds hx) hm
  obtain ⟨R,hR,inc⟩ := Metric.mem_nhds_iff.mp near
  let V := ball x R
  have VU : V⊆U := fun _ hy => (inc hy).1
  have reg := hz.neg
  have big : -z x < -z x := by
    apply strict_height_at_interior_of_positive_weak_source (isOpen_ball.mem_nhds (mem_ball_self hR))
      (reg.continuousOn.mono VU) (fun y hy => neg_le_neg (hmax y (VU hy)))
      (hS.continuousAt (ho.mem_nhds hx)) hpos
    intro r _ hd
    let D := ball x r
    have DU : closedBall x r⊆U := hd.trans VU
    have sub : D⊆U := ball_subset_closedBall.trans DU
    have lp {v : SpatialPoint → ℝ} (hv : ContinuousOn v (closedBall x r)) :
        MemLp v 2 (volume.restrict D) :=
      WeakRegularizedSource.memLp_of_continuousOn_compact isOpen_ball.measurableSet
        (isCompact_closedBall x r) ball_subset_closedBall hv 2
    have part (i : SpatialIndex) (v : SpatialPoint → ℝ) (y : SpatialPoint) :
        partialD i v y=partialDerivative i v y := by rw [partialD_apply]; rfl
    have grad (i : SpatialIndex) : ContinuousOn (partialD i (-z)) U := by
      intro y hy
      change ContinuousWithinAt (fun w => fderiv ℝ (-z) w (spatialDirection i)) U y
      exact (((reg.contDiffAt (ho.mem_nhds hy)).fderiv_right (m:=0) (by norm_num)).continuousAt.clm_apply
        continuousAt_const).continuousWithinAt
    have coeff (i k : SpatialIndex) : Continuous (fun y => L.a y i k) := by
      apply LipschitzWith.continuous (K:=⟨hL.A1,hL.A1_nonneg⟩)
      apply LipschitzWith.of_dist_le_mul
      intro y w
      rw [Real.dist_eq,dist_eq_norm]
      exact hL.lip i k y w
    let J := fun (k : SpatialIndex) (y : SpatialPoint) => ∑ i, L.a y i k*partialD i (-z) y
    have jLp (k : SpatialIndex) : MemLp (J k) 2 (volume.restrict D) :=
      lp ((continuousOn_finsetSum _ fun i _ => (coeff i k).continuousOn.mul (grad i)).mono DU)
    have negpart (i : SpatialIndex) (y : SpatialPoint) : partialD i (-z) y = -partialDerivative i z y := by
      rw [part,partialDerivative,partialDerivative,fderiv_neg]
      rfl
    have identity (φ : SpatialPoint → ℝ) (hφ : ContDiff ℝ (⊤ : ℕ∞) φ)
        (hk : HasCompactSupport φ) (ht : tsupport φ⊆D) :
        (∑ k, ∫ y in D, J k y*partialD k φ y)=∫ y in D, S y*φ y := by
      have orig := hw r DU φ hφ hk ht
      have negcol (k : SpatialIndex) : (∫ y in D, J k y*partialD k φ y) =
          -(∫ y in D, (∑ i, A y i k*partialDerivative i z y)*partialDerivative k φ y) := by
        rw [← integral_neg]
        apply setIntegral_congr_fun isOpen_ball.measurableSet
        intro y hy
        simp only [J,(inc (hd (ball_subset_closedBall hy))).2,negpart,part,mul_neg,Finset.sum_neg_distrib,neg_mul]
      simp_rw [negcol,Finset.sum_neg_distrib]
      rw [orig]
      simp only [neg_mul,integral_neg,neg_neg,D]
    obtain ⟨v,f,hv,hf,eqn⟩ := WeakComparison.exists_weak_height_solution_of_flux_subtraction
      isOpen_ball L hb hc (-z) S (fun _ => 0) J (fun _ _ => 0) (reg.mono sub)
      (lp (reg.continuousOn.mono DU)) (fun i => lp ((grad i).mono DU))
      (lp (hS.mono DU)) (by simp)
      jLp (fun _ => by simp)
      (fun _ => Eventually.of_forall fun _ => (add_zero _).symm) identity (by intros; simp)
    exact ⟨L,hL,hc,v,f,eqn,hv,by simpa only [sub_zero] using hf⟩
  exact (lt_irrefl _) big

end JSPPenrose.FixedProfileJet
#print axioms JSPPenrose.FixedProfileJet.source_nonpos_at_C1_max
