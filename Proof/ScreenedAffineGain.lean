module
public import AffineGain
public import SignedChartRemainder

/-! A weak screened correction of a normalized C² profile gives strict affine improvement. -/

@[expose] public section
set_option maxHeartbeats 800000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace JSPPenrose.FixedAxisFreezing
open Filter MeasureTheory Metric Set TopologicalSpace NormedSpace
open EllipticPdes.Sobolev EllipticPdes.Regularity EllipticPdes.Embedding
open CompactFlatHessian NonlinearEvans
open scoped Topology ContDiff ENNReal RealInnerProductSpace Matrix.Norms.Elementwise

private theorem trace_coordinate_axis (axis : Fin 3) (χ : ℝ) (H : Fin 3 → Fin 3 → ℝ) :
    ∑ i, ∑ j, axialPrincipalMatrix χ (spatialDirection axis) i j * H i j =
      (∑ i, H i i) + (χ-1)*H axis axis := by
  classical
  fin_cases axis <;> simp [Fin.sum_univ_three,axialPrincipalMatrix,axialProjection,
    spatialDirection,PiLp.single_apply,Matrix.one_apply,Matrix.sub_apply,Matrix.smul_apply] <;> ring

theorem exists_coordinate_axis_affine_gain {r ℓ D S : ℝ} (hr : 0<r) (hℓ : 0<ℓ) (hS : 0≤S) :
    ∃ β > (0:ℝ), β<1 ∧ ∃ ρ > (0:ℝ), ρ<1/16 ∧ ρ<r ∧ ∃ ε > (0:ℝ), ε≤1 ∧
    ∀ (axis : Fin 3) (U : Set SpatialPoint) (w χ s : SpatialPoint → ℝ),
      IsOpen U → closedBall 0 r ⊆ U → ContDiffOn ℝ 2 w U →
      (∀ x ∈ closedBall 0 r, |w x|≤1) →
      (∫ x in closedBall 0 r, ‖gradient w x‖^2) ≤ D →
      AEStronglyMeasurable χ (volume.restrict (ball 0 r)) →
      (∀ x ∈ ball 0 r, ℓ≤χ x ∧ χ x≤1) →
      AEStronglyMeasurable s (volume.restrict (ball 0 r)) →
      (∀ x ∈ ball 0 r, |s x|≤S) →
      RealChartCorrection (closedBall 0 r) (spatialDirection axis) χ
        (fun x => principalValue (fun y => axialPrincipalMatrix (χ y) (spatialDirection axis)) w x-s x) ε →
      ∃ (m : SpatialPoint →L[ℝ] ℝ) (b : ℝ), ‖m‖ ≤ 4/ρ ∧ |b|≤2 ∧
        ∀ x ∈ closedBall (0:SpatialPoint) ρ, |w x-(m x+b)| ≤ ρ^(1+β) := by
  let c := ((2*Real.pi)^2 : ℝ)⁻¹
  have hc : 0≤c := by dsimp [c]; positivity
  let L := Real.sqrt D + c*(2*Real.pi)
  have hL : 0≤L := by dsimp [L]; positivity
  obtain ⟨R,hR,hRr,α,hα,C,hC,holder⟩ :=
    FixedAxis.exists_uniform_inhomogeneous_fixed_axis_gradient_holder 0 r ℓ L (2*L) (S+1)
      hr hℓ hL (by positivity) (by positivity)
  obtain ⟨β,hβ,hβ1,ρ,hρ,hρ16,hρR,ε,hε,hε1,hsmall⟩ :=
    FixedAxis.exists_affine_gain_scales hR hα hC hc
  refine ⟨β,hβ,hβ1,ρ,hρ,hρ16,hρR.trans hRr,ε,hε,hε1,?_⟩
  intro axis U w χ s hU hI hw hval henergy hχ hχrange hsm hs hcorr
  obtain ⟨q,v,first,second,hqv,hvc,hqc,hvmax,hclose,hfirst,hsecond,hfirstLp,hsecondLp,
    ⟨graph,hgraph,hvalue,hgraphFirst,hgraphD⟩,heq,hforce⟩ :=
    hcorr.signed_remainder hU hI hw (spatialDirection axis) hs
  obtain ⟨hlocalFirst,hlocalGrad⟩ := hgraphD D henergy
  have hlocalL : Real.sqrt D + c*((2*Real.pi)*ε) ≤ L := by
    dsimp [L]
    exact add_le_add le_rfl (mul_le_mul_of_nonneg_left
      ((mul_le_mul_of_nonneg_left hε1 (by positivity : 0≤2*Real.pi)).trans_eq (mul_one _)) hc)
  let F := fun x => -(s x + v x)
  have hfm : AEStronglyMeasurable F (volume.restrict (ball 0 r)) :=
    (hsm.add hvc.aestronglyMeasurable).neg
  have hfb : ∀ᵐ x ∂volume.restrict (ball (0:SpatialPoint) r), |F x|≤S+1 :=
    (ae_restrict_mem isOpen_ball.measurableSet).mono fun x hx => by
      simpa only [F,abs_neg] using (hforce x hx).trans (add_le_add le_rfl hε1)
  have hPDE : ∀ᵐ x ∂volume.restrict (ball (0:SpatialPoint) r),
      (∑ i, second i x (EuclideanSpace.single i 1)) +
      (χ x-1)*second axis x (EuclideanSpace.single axis 1) = F x := by
    filter_upwards [heq] with x hx
    have ht := trace_coordinate_axis axis (χ x) (fun i j => second j x (EuclideanSpace.single i 1))
    rw [ht] at hx
    exact neg_eq_iff_eq_neg.mp hx
  have haxisLp : ‖(hfirstLp axis).toLp (first axis)‖ ≤ L := by
    have hi : (hfirstLp axis).toLp (first axis) = graph axis.succ :=
      Lp.ext ((hfirstLp axis).coeFn_toLp.trans (hgraphFirst axis).symm)
    exact hi ▸ (hlocalFirst axis).trans hlocalL
  obtain ⟨hqC,hh⟩ := holder q first second hqc hfirst hsecond hfirstLp hsecondLp graph hgraph hvalue
    hgraphFirst (hlocalGrad.trans (mul_le_mul_of_nonneg_left hlocalL (by norm_num)))
    axis χ F hχ ((ae_restrict_mem isOpen_ball.measurableSet).mono fun x hx => hχrange x hx)
    hfm hfb hPDE haxisLp
  exact FixedAxis.uniform_affine_approximation_of_close_holder_remainder hα hC hβ hρ
    (by linarith) hρR hsmall hqC hh hclose (fun x hx => hval x
      (closedBall_subset_closedBall (hρR.trans hRr).le hx))
end JSPPenrose.FixedAxisFreezing

#print axioms JSPPenrose.FixedAxisFreezing.exists_coordinate_axis_affine_gain
