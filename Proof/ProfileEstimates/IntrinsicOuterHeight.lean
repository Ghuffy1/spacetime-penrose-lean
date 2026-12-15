module

public import ProfileEstimates.FirstProfileCoordinates

@[expose] public section

set_option backward.isDefEq.respectTransparency false

noncomputable section

namespace JSPPenrose.FixedProfileJet

open Bundle FiberBundle Filter Manifold Matrix Set
open scoped BigOperators Topology Manifold ContDiff

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [IsManifold (𝓡∂ 3) ∞ M]

/-- The Riesz dual of the within differential, using the metric on the original
initial data. This is the defining expression of SmoothInitialData.gradientWithin. -/
def truncationGradient (data : SmoothInitialData M) (D : Set M) (F : M → ℝ) (p : M) : SpatialTangent p :=
  letI : RiemannianBundle (SpatialTangent : M → Type _) := ⟨data.metric.toRiemannianMetric⟩
  (InnerProductSpace.toDual ℝ (SpatialTangent p)).symm (mvfderivWithin (I := 𝓡∂ 3) F D p)

/-- Inverse-Gram contraction gives the intrinsic norm of the actual one-sided
gradient at a point of a smooth chart. -/
theorem truncationGradient_norm_in_coordinates (c : SmoothCoordinateChart M) (data : SmoothInitialData M)
    (D : Set M) (F : M → ℝ) (x : SpatialPoint) (hx : x ∈ c.chart.target) :
    let p := c.chart.symm x
    let cov := mvfderivWithin (I := 𝓡∂ 3) F D p
    let u := fun i => cov (c.inverseDifferential x (spatialDirection i))
    data.tangentNorm p (truncationGradient data D F p) =
      Real.sqrt (max 0 (u ⬝ᵥ ((c.metricInCoordinates data x)⁻¹ *ᵥ u))) := by
  intro p cov u
  let : RiemannianBundle (SpatialTangent : M → Type _) := ⟨data.metric.toRiemannianMetric⟩
  let v := truncationGradient data D F p
  let b := c.coordinateBasis hx
  have hp (w : SpatialTangent p) : data.metric.inner p v w = cov w := by
    change inner ℝ v w = _
    exact InnerProductSpace.toDual_symm_apply
  have hcomp (i : SpatialIndex) : cov (b i) = u i := by
    dsimp only [b,u]
    rw [← c.coordinateVector_eq_basis i hx,c.coordinateVector_in_chart i hx]
  have hc (i : SpatialIndex) : b.repr v i = ((c.metricInCoordinates data x)⁻¹ *ᵥ u) i := by
    rw [congrFun (MetricContraction.basis_repr_eq_inverse_gram b v) i]
    rw [c.gram_coordinateBasis data hx]
    simp only [Matrix.mulVec,dotProduct]
    apply Finset.sum_congr rfl
    intro j _
    change _ * data.metric.inner p v (b j) = _
    rw [hp,hcomp]
  have hs : data.metric.inner p v v = u ⬝ᵥ ((c.metricInCoordinates data x)⁻¹ *ᵥ u) := by
    rw [hp,← b.sum_repr v]
    simp only [map_sum,map_smul,smul_eq_mul]
    apply Finset.sum_congr rfl
    intro i _
    rw [hc,hcomp,mul_comm]
  have hnon : 0 ≤ u ⬝ᵥ ((c.metricInCoordinates data x)⁻¹ *ᵥ u) := by
    rw [← hs,← data.tangentNorm_sq]
    positivity
  change Real.sqrt (data.metric.inner p v v) = _
  rw [hs,max_eq_right hnon]

/-- The intrinsic derivative on the closed truncation, pulled back along the
end chart, differentiates the actual field on the entire one-sided shell. -/
theorem end_shell_hasFDerivWithinAt [T2Space M] (e : AsymptoticEnd M) (R : ℝ)
    (hr : e.radius < R/2) (F : M → ℝ)
    (hF : ContMDiffOn (𝓡∂ 3) 𝓘(ℝ, ℝ) 1 F (e.outerTail R)ᶜ)
    (x : SpatialPoint) (hx : ‖x‖ = R) :
    HasFDerivWithinAt (F ∘ e.chart.symm)
      ((mvfderivWithin (I := 𝓡∂ 3) F (e.outerTail R)ᶜ (e.chart.symm x)).comp
        (e.toSmoothCoordinateChart.inverseDifferential x)) (outerShell R) x := by
  have hR : 0 < R := by linarith only [hr,e.radius_pos]
  have htarget (y : SpatialPoint) (hy : R/2 ≤ ‖y‖) : y ∈ e.chart.target := by
    rw [e.chart_target]
    exact hr.trans_le hy
  have hxShell : x ∈ outerShell R := ⟨by rw [hx]; linarith only [hR],hx.le⟩
  have hmap : MapsTo e.chart.symm (outerShell R) (e.outerTail R)ᶜ := by
    intro y hy
    have ht := htarget y hy.1
    apply (e.mem_compl_outerTail_iff_norm_le (by linarith only [hr,hR]) (e.chart.map_target ht)).2
    simpa only [e.chart.right_inv ht] using hy.2
  have hp := (hF _ (hmap hxShell)).mdifferentiableWithinAt (by norm_num)
  have hi := e.toSmoothCoordinateChart.chart_differentiable.mdifferentiableAt_symm (htarget x hxShell.1)
  exact (hp.hasMFDerivWithinAt.comp x hi.hasMFDerivAt.hasMFDerivWithinAt hmap).hasFDerivWithinAt

/-- Every actual C¹ representative on a sufficiently large closed truncation
satisfies the outer-sphere gradient and strict height estimates, uniformly
in the homotopy coefficient and the fields. -/
theorem eventually_intrinsic_truncation_outer_height [T2Space M] [ConnectedSpace M]
    (e : AsymptoticEnd M) (data : SmoothInitialData M) (hdecay : e.HasRequiredDecay data)
    (hcore : e.compactSet.Nonempty) (S : Set M) (hS : IsCompact S)
    (hK : ∀ p ∉ S, data.secondFundamentalForm p = 0) :
    ∃ C ≥ (0 : ℝ), ∀ (scale epsilon τ : ℝ) (hs : 0 < scale), 0 < epsilon → 0 < τ →
    ∀ᶠ R : ℝ in atTop, let D := (e.outerTail R)ᶜ
      ∀ (F Z : M → ℝ) (a : ℝ), |a| ≤ 1 → ContMDiffOn (𝓡∂ 3) 𝓘(ℝ, ℝ) 1 F D →
      (∀ p ∈ D, p ∉ interior D ∩ (𝓡∂ 3).interior M → F p = 0) →
      SolvesFirstTrace D data F Z a scale τ hs →
      ∀ (x : SpatialPoint), ‖x‖ = R → Z (e.chart.symm x) = 0 →
        let p := e.chart.symm x
        let n := data.tangentNorm p (truncationGradient data D F p)
        let u := CoupledWarp.profileHeight (V := ℝ) scale hs (Z p,n)
        n ≤ 20 * (C / τ) / R ∧ -epsilon / 2 < u ∧ u ≤ 0 := by
  obtain ⟨C,hC,hmain⟩ := eventually_classical_truncation_outer_height e data hdecay hcore S hS hK
  refine ⟨C,hC,?_⟩
  intro scale epsilon τ hs he hτ
  filter_upwards [hmain scale epsilon τ hs he hτ,eventually_gt_atTop (2*e.radius)] with R hR hlarge
  intro D F Z a ha hF hDir hsolve x hx hZ p n u
  have hr : e.radius < R/2 := by linarith only [hlarge]
  have ht : x ∈ e.chart.target := by
    rw [e.chart_target]
    change e.radius < ‖x‖
    rw [hx]
    linarith only [hlarge,e.radius_pos]
  let L := (mvfderivWithin (I := 𝓡∂ 3) F D p).comp (e.toSmoothCoordinateChart.inverseDifferential x)
  have hder : HasFDerivWithinAt (F ∘ e.chart.symm) L (outerShell R) x :=
    end_shell_hasFDerivWithinAt e R hr F hF x hx
  let j : Input := (Z p,0,fun i => L (spatialDirection i),0)
  let g := (e.metricInCoordinates data x)⁻¹
  have H : Real.sqrt (slopeNormSq g j) ≤ 20*(C/τ)/R ∧
      -epsilon/2 < height g scale hs j ∧ height g scale hs j ≤ 0 :=
    hR F Z a ha hF.continuousOn hDir hsolve x L hx hder hZ
  have hnorm : n = Real.sqrt (slopeNormSq g j) :=
    truncationGradient_norm_in_coordinates e.toSmoothCoordinateChart data D F x ht
  change n ≤ _ ∧ -epsilon/2 < CoupledWarp.profileHeight (V := ℝ) scale hs (Z p,n) ∧
    CoupledWarp.profileHeight (V := ℝ) scale hs (Z p,n) ≤ 0
  rw [hnorm]
  exact H

end JSPPenrose.FixedProfileJet
