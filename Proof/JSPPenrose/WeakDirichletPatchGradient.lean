module
public import JSPPenrose.WeakDirichletApproximation
public import WeakGradientOriginalLoad

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 500000
namespace JSPPenrose.FixedAxisFreezing
open Metric MeasureTheory Set Filter NeumannReflection FixedProfileJet CompactFlatHessian FlatDirichlet LocalLpFreezing
open EllipticPdes.Sobolev EllipticPdes.Regularity
open scoped Topology ContDiff ENNReal

/-- The quadratic energy and Morrey pointwise estimate apply to the original
field once exact-face approximants are available. The smoothing scale and the
size of the fields' individual first derivatives do not occur in the output. -/
theorem local_dirichlet_gradient_from_quadratic_approximants (ell Q Λ : ℝ)
    (hell : 0<ell) (hQ : 0≤Q) (hΛ : 0≤Λ) :
    ∃ δ>(0:ℝ), ∃m>(0:ℝ), ∀ (r rh B : ℝ), 0<r → r≤rh → ∃T≥(0:ℝ),
    ∀ (U : Set SpatialPoint) (z f : SpatialPoint → ℝ) (A : TensorField) (A₀ : CovariantTensor),
      IsOpen U → closedBall (0:SpatialPoint) (2*r)⊆U →
      (∀ ξ : SpatialPoint, ell*‖ξ‖^2≤A₀.toQuadraticForm' ξ.ofLp) →
      (∀ y∈upperClosedBall r, ‖Elliptic.matrixCLM (A y)-Elliptic.matrixCLM A₀‖≤δ*ell) →
      (∀ y∈upperClosedBall r, |z y|≤m) → (∀ y∈upperClosedBall r, ∀ i j,|A y i j|≤Λ) →
      (∀ i j, ContinuousOn (fun y => A y i j) U) →
      MemLp (iteratedFDeriv ℝ 2 f) 8 (volume.restrict (upperClosedBall rh)) →
      lpNorm (iteratedFDeriv ℝ 2 f) 8 (volume.restrict (upperClosedBall rh)) ≤ B →
      (∀ ε>(0:ℝ), ∃ u : SpatialPoint → ℝ, ContDiff ℝ (⊤:ℕ∞) u ∧
        (∀ x : SpatialPoint, x 0=0 → u x=0) ∧
        (∀ x∈upperClosedBall r, |u x-z x|≤ε ∧ ∀ i, |partialD i u x-partialD i z x|≤ε) ∧
        ∀ x∈upperClosedBall r, 0<x 0 → |classicalPrincipal A u x|≤
          Q*(1+‖iteratedFDeriv ℝ 2 f x‖^2)+Q*∑ i : Fin 3, (partialD i u x)^2) →
      ∀ y∈upperClosedBall (r/2), ‖_root_.gradient z y‖≤T := by
  obtain ⟨δ,hδ,m,hm,hest⟩ := local_dirichlet_gradient_from_first_hessian ell Q Λ hell hQ hΛ
  refine ⟨δ,hδ,m/2,half_pos hm,?_⟩
  intro r rh B hr hrr
  obtain ⟨T,hT,hgrad⟩ := hest r rh B hr hrr
  refine ⟨3*(T+1),by positivity,?_⟩
  intro U z f A A₀ ho hU h0 hnear hz hA hcont hmem hB happ
  obtain ⟨u,hu,hface,hjets,hsrc⟩ := happ (min (m/2) 1) (lt_min (half_pos hm) zero_lt_one)
  have hamp (x) (hx : x∈upperClosedBall r) : |u x|≤m :=
    (abs_le_sub_add_abs _ (z x)).trans
      ((add_le_add ((hjets x hx).1.trans (min_le_left _ _)) (hz x hx)).trans_eq (add_halves _))
  have hp := hgrad U u f A A₀ ho (hu.of_le (by simp)).contDiffOn hU (fun x _ => hface x)
    h0 hnear hamp hA hcont hmem hB hsrc
  intro x hx
  have hxR : x∈upperClosedBall r := ⟨closedBall_subset_closedBall (by linarith only [hr]) hx.1,hx.2⟩
  apply gradient_bound_from_partials (by positivity : (0:ℝ)≤T+1)
  intro i
  apply (abs_le_sub_add_abs _ (partialD i u x)).trans
  rw [abs_sub_comm]
  linarith only [((hjets x hxR).2 i).trans (min_le_right _ _),
    (abs_partialD_le_norm_gradient u x i).trans (hp x hx)]

end JSPPenrose.FixedAxisFreezing
#print axioms JSPPenrose.FixedAxisFreezing.local_dirichlet_gradient_from_quadratic_approximants



