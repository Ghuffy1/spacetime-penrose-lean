module

public import JSPPenrose.ProfileChartZeroWitnessSource
public import JSPPenrose.UpperProfileFields
public import JSPPenrose.ChartSecondFundamentalFormRegularity

/-! Transfer the actual coefficient jets on the closed half of a smooth chart. -/

@[expose] public section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1400000

namespace JSPPenrose.SmoothCoordinateChart

noncomputable section
open Filter Manifold Metric Set
open scoped ContDiff Manifold Topology NNReal RealInnerProductSpace Matrix.Norms.Elementwise
open CoupledWarp NeumannReflection
variable {M : Type*} [TopologicalSpace M] [T2Space M]
  [ChartedSpace (EuclideanHalfSpace 3) M] [IsManifold (𝓡∂ 3) ∞ M]

theorem profile_upper_agreement (chart : SmoothCoordinateChart M) (data : SmoothInitialData M)
    (Z : M → ℝ) (hZ : ContMDiff (𝓡∂ 3) 𝓘(ℝ, ℝ) 1 Z)
    (r a : ℝ) (ha : a < r)
    (target : closedBall (0 : SpatialPoint) r ⊆ chart.chart.target)
    (matrix : TensorField) (density P : SpatialPoint → ℝ)
    (agree : ∀ y ∈ closedBall (0 : SpatialPoint) r ∩ closedUpperHalfSpace (0 : SpatialIndex),
        matrix y = (chart.metricInCoordinates data y)⁻¹ ∧
        density y = chart.volumeDensity data y ∧ P y = Z (chart.chart.symm y))
    (K β : ℝ≥0) (holder : HolderOnWith K β (gradient (Z ∘ chart.chart.symm))
        (closedBall (0 : SpatialPoint) a ∩ closedUpperHalfSpace (0 : SpatialIndex))) :
    let H := closedUpperHalfSpace (0 : SpatialIndex)
    let A := closedBall (0 : SpatialPoint) a ∩ H
    (∀ y ∈ A, ContDiffWithinAt ℝ ∞ matrix H y) ∧
    (∀ y ∈ A, ContDiffWithinAt ℝ ∞ (chart.tensorInCoordinates data) H y) ∧
    (∀ y ∈ A, ContDiffWithinAt ℝ ∞ density H y) ∧
    (∀ y ∈ A, ContDiffWithinAt ℝ 1 P H y) ∧
    HolderOnWith K β (gradientWithin P H) A ∧
    ∀ (n : ℝ) (hn : 0 < n) (τ : ℝ) (F : SpatialPoint → ℝ), EqOn
      (upperProfileSource 0 n hn matrix (chart.tensorInCoordinates data) density P τ F)
      (fun y => density y * (chart.profileCoordinateSource data n hn Z y (gradient F y) - τ * F y)) A := by
  intro H A
  have inside (y : SpatialPoint) (hy : y ∈ A) : y ∈ closedBall (0 : SpatialPoint) r ∩ H :=
    ⟨closedBall_subset_closedBall ha.le hy.1,hy.2⟩
  have near (y : SpatialPoint) (hy : y ∈ A) :
      ∀ᶠ x in 𝓝[H] y, x ∈ closedBall (0 : SpatialPoint) r ∩ H := by
    filter_upwards [mem_nhdsWithin_of_mem_nhds
      (isOpen_ball.mem_nhds (closedBall_subset_ball ha hy.1)),self_mem_nhdsWithin] with x hx hs
    exact ⟨ball_subset_closedBall hx,hs⟩
  have smooth (y : SpatialPoint) (hy : y ∈ A) : ContDiffAt ℝ 1 (Z ∘ chart.chart.symm) y :=
    chart.scalar_contDiffAt_of_contMDiffAt_one Z (target (inside y hy).1) hZ.contMDiffAt
  have localP (y : SpatialPoint) (hy : y ∈ A) : P =ᶠ[𝓝[H] y] Z ∘ chart.chart.symm :=
    (near y hy).mono fun x hx => (agree x hx).2.2
  have gradientP : EqOn (gradientWithin P H) (gradient (Z ∘ chart.chart.symm)) A := by
    intro y hy
    unfold gradientWithin gradient
    rw [(localP y hy).fderivWithin_eq_of_mem hy.2,
      fderivWithin_eq_fderiv (uniqueDiffOn_closedUpperHalfSpace 0 y hy.2)
        ((smooth y hy).differentiableAt one_ne_zero)]
  refine ⟨?_,?_,?_,?_,?_,?_⟩
  · intro y hy
    have ty := target (inside y hy).1
    have inv := contDiffAt_tensor_inverse (chart.metricInCoordinates_contDiffAt data ty)
      (chart.metricInCoordinates_posDef data ty).det_pos.ne'
    exact inv.contDiffWithinAt.congr_of_eventuallyEq_of_mem
      ((near y hy).mono fun x hx => (agree x hx).1) hy.2
  · intro y hy
    exact (chart.tensorInCoordinates_contDiffAt data (target (inside y hy).1)).contDiffWithinAt
  · intro y hy
    exact (chart.volumeDensity_contDiffAt data (target (inside y hy).1)).contDiffWithinAt.congr_of_eventuallyEq_of_mem
      ((near y hy).mono fun x hx => (agree x hx).2.1) hy.2
  · intro y hy
    exact (smooth y hy).contDiffWithinAt.congr_of_eventuallyEq_of_mem (localP y hy) hy.2
  · intro x hx y hy
    rw [gradientP hx,gradientP hy]
    exact holder x hx y hy
  · intro n hn τ F y hy
    obtain ⟨hm,hd,hp⟩ := agree y (inside y hy)
    have eqGrad := gradientP hy
    change gradientWithin P (closedUpperHalfSpace 0) y = _ at eqGrad
    simp only [upperProfileSource, metricProfileSource, eqGrad, hm, hp, hd,
      profileCoordinateSource, profileTensorSource, Function.comp_apply]
    ring

end
end JSPPenrose.SmoothCoordinateChart
