import JSPPenrose.ExhaustionHessianLimit

/-! A local Hessian difference controls all covariant Hessian entries at a point of first-jet convergence. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
namespace JSPPenrose.FixedProfileJet.ExhaustionData
open MeasureTheory Metric Filter Set
open EllipticPdes.Sobolev EllipticPdes.Regularity JSPPenrose.NonlinearEvans
open scoped Topology ContDiff RealInnerProductSpace ENNReal NNReal Matrix.Norms.Elementwise

open TopologicalSpace EllipticPdes CoupledWarp


open CompactFlatHessian

def error (f g : SpatialPoint → ℝ) :=
  weakHessianSquare (fun k l x => classicalSecond f k l x - classicalSecond g k l x)

theorem error_nonneg (f g : SpatialPoint → ℝ) (x : SpatialPoint) : 0 ≤ error f g x := by
  unfold error weakHessianSquare
  positivity

theorem error_continuous {f g : SpatialPoint → ℝ} {D : Set SpatialPoint}
    (hf : ∀ y ∈ D, ContDiffAt ℝ 2 f y) (hg : ∀ y ∈ D, ContDiffAt ℝ 2 g y) :
    ContinuousOn (error f g) D := by
  unfold error weakHessianSquare
  apply continuousOn_finsetSum
  intro i _
  apply continuousOn_finsetSum
  intro j _ y hy
  exact (((classical_second_continuous (hf y hy) i j).sub
    (classical_second_continuous (hg y hy) i j)).pow 2).continuousWithinAt

theorem energy_control (f g : SpatialPoint → ℝ) (x : SpatialPoint) :
    weakHessianSquare (classicalSecond f) x ≤ 2 * error f g x + 2 * weakHessianSquare (classicalSecond g) x := by
  unfold error weakHessianSquare
  rw [Finset.mul_sum,Finset.mul_sum,← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro k _
  rw [Finset.mul_sum,Finset.mul_sum,← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro l _
  dsimp only
  nlinarith only [sq_nonneg (classicalSecond f k l x - 2 * classicalSecond g k l x)]

theorem component_le_error (f g : SpatialPoint → ℝ) (x : SpatialPoint) (k l : SpatialIndex) :
    (classicalSecond f k l x - classicalSecond g k l x)^2 ≤ error f g x := by
  unfold error weakHessianSquare
  exact (Finset.single_le_sum (f := fun b => (classicalSecond f k b x -
    classicalSecond g k b x)^2) (fun b _ => sq_nonneg _) (Finset.mem_univ l)).trans
      (Finset.single_le_sum (f := fun a : SpatialIndex => ∑ b : SpatialIndex,
        (classicalSecond f a b x - classicalSecond g a b x)^2)
        (fun _ _ => by positivity) (Finset.mem_univ k))

theorem covariant_hessian_limit (m : TensorField) {f : ℕ → SpatialPoint → ℝ} {g : SpatialPoint → ℝ}
    {x : SpatialPoint} (df : Tendsto (fun n => fderiv ℝ (f n) x) atTop (𝓝 (fderiv ℝ g x)))
    (hd : Tendsto (fun n => error (f n) g x) atTop (𝓝 0)) :
    Tendsto (fun n => coordinateHessian m (f n) x) atTop (𝓝 (coordinateHessian m g x)) := by
  have hg (i : SpatialIndex) : Tendsto (fun n => partialDerivative i (f n) x) atTop
      (𝓝 (partialDerivative i g x)) := by
    have h : Continuous (fun d : SpatialPoint →L[ℝ] ℝ => d (spatialDirection i)) :=
      continuous_id.clm_apply continuous_const
    exact (h.tendsto _).comp df
  apply tendsto_pi_nhds.mpr
  intro k
  apply tendsto_pi_nhds.mpr
  intro l
  have q : Tendsto (fun n => classicalSecond (f n) l k x) atTop (𝓝 (classicalSecond g l k x)) := by
    apply tendsto_iff_dist_tendsto_zero.mpr
    have hh := hd.sqrt
    rw [Real.sqrt_zero] at hh
    apply squeeze_zero (fun _ => dist_nonneg) _ hh
    intro n
    rw [Real.dist_eq]
    exact Real.abs_le_sqrt (component_le_error _ _ x l k)
  change Tendsto (fun n => classicalSecond (f n) l k x -
      ∑ a, coordinateChristoffel m x a k l * partialDerivative a (f n) x) atTop
    (𝓝 (classicalSecond g l k x - ∑ a, coordinateChristoffel m x a k l * partialDerivative a g x))
  exact q.sub (tendsto_finsetSum _ fun a _ => tendsto_const_nhds.mul (hg a))

end JSPPenrose.FixedProfileJet.ExhaustionData
