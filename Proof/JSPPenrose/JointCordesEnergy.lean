import JSPPenrose.ClassicalBallJet
import JSPPenrose.LocalIntegralZero

/-! Strong local convergence of classical Hessians from joint continuity of the lower jets and the contracted equation. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
namespace JSPPenrose.CompactFlatHessian
open MeasureTheory Metric Filter Set
open EllipticPdes.Sobolev EllipticPdes.Regularity JSPPenrose.NonlinearEvans
open scoped Topology ContDiff RealInnerProductSpace ENNReal NNReal Matrix.Norms.Elementwise

open EllipticPdes EllipticPdes.Embedding
variable {I : Type*} [TopologicalSpace I] [FirstCountableTopology I]

theorem joint_cordes_energy (i : I) (p : SpatialPoint) (r R d : ℝ)
    (hr : 0 ≤ r) (hrR : r < R) (hd : 0 ≤ d) (hd1 : d < 1)
    (u : I → SpatialPoint → ℝ) (a : I → TensorField)
    (reg : ∀ j x, x ∈ closedBall p R → ContDiffAt ℝ 2 (u j) x)
    (val : ContinuousOn (Function.uncurry u) (univ ×ˢ closedBall p R))
    (grad : ∀ k : SpatialIndex, ContinuousOn (fun z : I × SpatialPoint => gradient (u z.1) z.2 k)
      (univ ×ˢ closedBall p R))
    (coeff : ∀ k l, ContinuousOn (fun z : I × SpatialPoint => a z.1 z.2 k l)
      (univ ×ˢ closedBall p R))
    (eq : ContinuousOn (fun z : I × SpatialPoint =>
      weakPrincipalValue (a z.1) (classicalSecond (u z.1)) z.2) (univ ×ˢ closedBall p R))
    (close : ∀ j x, x ∈ closedBall p R →
      (∑ k : SpatialIndex, ∑ l : SpatialIndex,
        (a j x k l - (1 : CovariantTensor) k l) ^ 2) ≤ d ^ 2) :
    Tendsto (fun j => ∫ x in ball p r,
      weakHessianSquare (fun k l y => classicalSecond (u j) k l y - classicalSecond (u i) k l y) x)
        (𝓝 i) (𝓝 0) := by
  let S : Set (I × SpatialPoint) := univ ×ˢ closedBall p R
  have sec (f : I × SpatialPoint → ℝ) (h : ContinuousOn f S) (j : I) :
      ContinuousOn (fun x => f (j,x)) (closedBall p R) :=
    h.comp (f := fun x => (j,x)) (continuous_const.prodMk continuous_id).continuousOn
      (fun _ hx => ⟨mem_univ _,hx⟩)
  have old (f : I × SpatialPoint → ℝ) (h : ContinuousOn f S) :
      ContinuousOn (fun z : I × SpatialPoint => f (i,z.2)) S :=
    (sec f h i).comp continuous_snd.continuousOn (fun _ hx => hx.2)
  have mem (f : SpatialPoint → ℝ) (h : ContinuousOn f (closedBall p R)) :
      MemLp f 2 (volume.restrict (ball p R)) :=
    WeakRegularizedSource.memLp_of_continuousOn_compact isOpen_ball.measurableSet
      (isCompact_closedBall _ _) ball_subset_closedBall h 2
  have dd (j : I) (k l : SpatialIndex) : ContinuousOn (classicalSecond (u j) k l) (closedBall p R) :=
    fun x hx => (classical_second_continuous (reg j x hx) k l).continuousWithinAt
  have hres : ContinuousOn (fun z : I × SpatialPoint =>
      weakPrincipalValue (a z.1) (classicalSecond (u z.1)) z.2 -
      weakPrincipalValue (a z.1) (classicalSecond (u i)) z.2) S := by
    apply eq.sub
    unfold weakPrincipalValue matrixContraction
    apply ContinuousOn.neg
    change ContinuousOn (fun z : I × SpatialPoint => ∑ k, ∑ l,
      a z.1 z.2 k l * classicalSecond (u i) k l z.2) S
    apply continuousOn_finsetSum
    intro k _
    apply continuousOn_finsetSum
    intro l _
    exact (coeff k l).mul ((dd i k l).comp continuous_snd.continuousOn (fun _ hx => hx.2))
  have wf (j : I) := weak_classical_first_on_ball (p := p) (R := R) (u := u j)
    (fun x hx => ((reg j x (ball_subset_closedBall hx)).of_le (by norm_num : (1:ℕ∞ω) ≤ 2)).contDiffWithinAt)
  have ws (j : I) := weak_classical_second_on_ball (p := p) (R := R) (u := u j)
    (fun x hx => reg j x (ball_subset_closedBall hx))
  have mf (j : I) := mem (u j) (sec _ val j)
  have mg (j : I) (k : SpatialIndex) := mem (fun x => gradient (u j) x k) (sec _ (grad k) j)
  have ms (j : I) (k l : SpatialIndex) := mem _ (dd j k l)
  apply weak_hessian_difference_energy_tendsto_zero (𝓝 i) p r R d hr hrR hd hd1 u (u i)
    (fun j k x => gradient (u j) x k) (fun k x => gradient (u i) x k)
    (fun j => classicalSecond (u j)) (classicalSecond (u i)) a mf (mf i) mg (mg i) ms (ms i)
    wf (wf i) ws (ws i) (fun j k l => (mem _ (sec _ (coeff k l) j)).aestronglyMeasurable)
    (fun j => (ae_restrict_mem isOpen_ball.measurableSet).mono
      fun x hx => close j x (ball_subset_closedBall hx))
    (fun j => mem _ (sec _ hres j))
  · exact integral_vanishes_on_ball i p R _ ((val.sub (old _ val)).pow 2)
      (fun x _ => by simp)
  · apply integral_vanishes_on_ball
    · unfold Function.uncurry weakFirstSquare
      apply continuousOn_finsetSum
      intro k _
      exact ((grad k).sub (old _ (grad k))).pow 2
    · intro x _
      simp [weakFirstSquare]
  · exact integral_vanishes_on_ball i p R _ (hres.pow 2) (fun x _ => by simp)

end JSPPenrose.CompactFlatHessian
