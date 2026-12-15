module
public import WeakGradientLocal
public import PhysicalStrongSecond

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 600000
namespace JSPPenrose.FixedProfileJet
open Set Filter Metric Manifold MeasureTheory Matrix SmoothCoordinateChart CoupledWarp CompactFlatHessian
open EllipticPdes.Sobolev EllipticPdes.Regularity
open scoped Topology ContDiff Manifold Matrix.Norms.Elementwise
variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [IsManifold (𝓡∂ 3) ∞ M]

/-- Smooth representatives approximate the divergence balance of the actual
second field, with the original principal coefficient held fixed. -/
theorem smooth_approximation_of_canonical_balance (c : SmoothCoordinateChart M) (data : SmoothInitialData M)
    (scale s δ τ ε size : ℝ) (hs : 0<scale) {U : Set SpatialPoint} (ho : IsOpen U) (ht : U⊆c.chart.target)
    (f z ρ P₀ P₁ : SpatialPoint → ℝ) (penalty : ℝ → ℝ) (hf : ContDiffOn ℝ 2 f U) (hz : ContDiffOn ℝ 1 z U)
    (hρ : ContinuousOn ρ U) (h₀ : ContinuousOn P₀ U) (h₁ : ContinuousOn P₁ U) (hp : Continuous penalty)
    (hw : CanonicalWeakBalanceOn c data scale s δ τ ε size hs U f z (c.tensorInCoordinates data) ρ P₀ P₁ penalty)
    (center : SpatialPoint) (R ε₀ : ℝ) (hR : 0<R) (hε : 0<ε₀) (hsub : closedBall center (8*R)⊆U) :
    let P := secondFluxStateMaps c data scale hs ∘ fieldFluxState f z
    let A : TensorField := fun x i k => chartHeightAxial c data scale hs z f x i k
    let S := canonicalCoordinateBulk c data scale s δ τ ε size hs f z (c.tensorInCoordinates data) ρ P₀ P₁ penalty
    ∃ u : SpatialPoint → ℝ, ContDiff ℝ (⊤:ℕ∞) u ∧ ∀ x∈closedBall center R,
      |u x-z x|≤ε₀ ∧ (∀ i, |partialD i u x-partialD i z x|≤ε₀) ∧
      |(4*chartFluxWeight c data scale hs z f x)*LocalLpFreezing.classicalPrincipal A u x -
        (S x - ∑ k, ((∑ i, partialDerivative k (fun y => (P y).1 i k) x * partialDerivative i z x) +
          max (1-s) 0*partialDerivative k (fun y => (P y).2 k) x))|≤ε₀ := by
  intro P A S
  let a : CoefficientEntries := fun i k x => (P x).1 i k
  let b : FluxEntries := fun k x => max (1-s) 0*(P x).2 k
  have hP (x) (hx : x∈U) : ContDiffAt ℝ 1 P x :=
    (second_flux_state_smooth c data scale hs (fieldFluxState f z x) (ht hx)).comp x
      (contDiffAt_id.prodMk ((hz.contDiffAt (ho.mem_nhds hx)).prodMk
        ((hf.contDiffAt (ho.mem_nhds hx)).fderiv_right (m:=1) (by norm_num))))
  have ha (i k) : ContDiffOn ℝ 1 (a i k) U := fun x hx =>
    (contDiffAt_pi.mp (contDiffAt_pi.mp (hP x hx).fst i) k).contDiffWithinAt
  have hb (k) : ContDiffOn ℝ 1 (b k) U := fun x hx =>
    (contDiffAt_const.mul (contDiffAt_pi.mp (hP x hx).snd k)).contDiffWithinAt
  have hmatch (x) (hx : x∈U) (k) : (∑ i, a i k x*partialD i z x)+b k x =
      canonicalCoordinateFlux c data scale s hs f z (c.tensorInCoordinates data) k x := by
    rw [canonical_coordinate_flux_eq c data scale s hs f z (c.tensorInCoordinates data) x (ht hx) k]
    obtain ⟨hentry,hd⟩ := second_flux_state_matches c data scale s hs f z x k
    apply congrArg₂ (·+·) _ hd
    unfold chartScalarFlux
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    change (secondFluxStateMaps c data scale hs (fieldFluxState f z x)).1 i k * _ = _
    rw [hentry,partialD_eq_partialDerivative]; ring
  have hK : ContinuousOn (c.tensorInCoordinates data) U := fun x hx =>
    (continuousAt_pi.mpr fun i => continuousAt_pi.mpr fun k =>
      (chart_prepared_tensor_regular c data x (ht hx) i k).continuousAt).continuousWithinAt
  have hS := canonical_coordinate_bulk_continuousOn c data scale s δ τ ε size hs ho ht f z
    (c.tensorInCoordinates data) hf hz hK ρ P₀ P₁ penalty hρ h₀ h₁ hp
  have hweak : kernelWeakEquation a b z S U := by
    intro t hct hcomp hsup
    have he := hw t hct hcomp hsup
    apply Eq.trans _ (he.trans ?_)
    · apply Finset.sum_congr rfl
      intro k _
      rw [←setIntegral_eq_integral_of_forall_compl_eq_zero (s:=U) (f:=fun x => ((∑ i, a i k x*partialD i z x)+b k x)*partialD k t x) (by
        intro x hx
        have hpz : partialD k t x=0 := by
          by_contra hh
          exact hx (hsup (tsupport_partialD_subset k t (subset_tsupport (partialD k t) hh)))
        simp [hpz])]
      exact setIntegral_congr_fun ho.measurableSet (fun x hx => congrArg (fun v : ℝ => v*partialD k t x) (hmatch x hx k))
    · change (∫ y in U, -(S y)*t y) = -∫ y, S y*t y
      simp_rw [neg_mul,integral_neg]
      exact congrArg Neg.neg (setIntegral_eq_integral_of_forall_compl_eq_zero (fun x hx => by
        have hz' : t x=0 := by by_contra hh; exact hx (hsup (subset_tsupport t hh))
        simp [hz']))
  obtain ⟨u,hu,hm⟩ := local_smooth_approximation_of_weak_equation a b z S center R hR ho hsub hweak ha hb hz hS ε₀ hε
  refine ⟨u,hu,?_⟩
  intro x hx
  obtain ⟨hv,hp',htrace⟩ := hm x hx
  have hxU : x∈U := hsub (closedBall_subset_closedBall (by linarith only [hR]) hx)
  have hsmooth : ContDiffAt ℝ 2 u x := hu.contDiffAt.of_le (by simp)
  let w := 4*chartFluxWeight c data scale hs z f x
  have he (i k) := (second_flux_state_matches c data scale s hs f z x k).1 i
  have hweighted : weightedSecondTrace a u x=w*LocalLpFreezing.classicalPrincipal A u x := by
    rw [LocalLpFreezing.classicalPrincipal_eq_partial A hsmooth,weightedSecondTrace,Finset.sum_comm]
    simp only [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro k _
    change (secondFluxStateMaps c data scale hs (fieldFluxState f z x)).1 i k*_ = _
    rw [he,show partialD k (partialD i u) x=partialD i (partialD k u) x from partialD_commute_at hsmooth k i]
    exact mul_assoc .. 
  have hpb (k) : partialD k (b k) x=max (1-s) 0*partialDerivative k (fun y => (P y).2 k) x := by
    let v := fun y => (P y).2 k
    have h := ((contDiffAt_pi.mp (hP x hxU).snd k).differentiableAt one_ne_zero).hasFDerivAt.const_mul (max (1-s) 0)
    exact congrArg (fun T : SpatialPoint →L[ℝ] ℝ => T (spatialDirection k)) h.fderiv
  refine ⟨hv,hp',?_⟩
  rw [hweighted] at htrace
  simpa only [weakSecondLoad,hpb,a,partialD_eq_partialDerivative,mul_comm (partialDerivative _ z x)] using htrace

end JSPPenrose.FixedProfileJet
#print axioms JSPPenrose.FixedProfileJet.smooth_approximation_of_canonical_balance
