module
public import JSPPenrose.QuarterHolderDirichletPatch
public import JSPPenrose.WeakDirichletPatchGradient
@[expose] public section
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace JSPPenrose.FixedAxisFreezing
open Set Metric MeasureTheory FixedProfileJet FlatDirichlet CompactFlatHessian LocalLpFreezing
open EllipticPdes.Sobolev EllipticPdes.Regularity
open scoped Topology ContDiff ENNReal

theorem first_derivative_distance_of_partials (u z : SpatialPoint → ℝ) (x : SpatialPoint)
    (e : ℝ) (he : 0≤e) (h : ∀ i, |partialD i u x-partialD i z x|≤e) :
    dist (fderiv ℝ u x) (fderiv ℝ z x)≤3*e := by
  let L := fderiv ℝ u x-fderiv ℝ z x
  have hd : fderiv ℝ (fun y => L y) 0=L := L.hasFDerivAt.fderiv
  have hp (i) : partialD i (fun y => L y) 0=partialD i u x-partialD i z x := by
    change fderiv ℝ (fun y => L y) 0 (spatialDirection i)=_
    rw [hd]; rfl
  have hh := gradient_bound_from_partials he (fun i => (hp i).symm ▸ h i)
  rw [←norm_fderiv_eq_norm_gradient,hd] at hh
  simpa only [dist_eq_norm,L] using hh

/-- Uniform convergence of the first jets transfers the same Hölder modulus
to the original C¹ field. The witnesses can be selected separately at each accuracy. -/
theorem gradient_quarter_limit_of_approximants (S : Set SpatialPoint) (z : SpatialPoint → ℝ)
    (T distMax : ℝ) (ha : ∀ e>(0:ℝ), ∃ u : SpatialPoint → ℝ,
      (∀ x∈S, ∀ i, |partialD i u x-partialD i z x|≤e) ∧
      ∀ x∈S, ∀ y∈S, dist x y≤distMax →
        dist (fderiv ℝ u x) (fderiv ℝ u y)≤T*dist x y^(1/4:ℝ)) :
    ∀ x∈S, ∀ y∈S, dist x y≤distMax →
      dist (fderiv ℝ z x) (fderiv ℝ z y)≤T*dist x y^(1/4:ℝ) := by
  intro x hx y hy hd
  by_contra! hbad
  let d := dist (fderiv ℝ z x) (fderiv ℝ z y)-T*dist x y^(1/4:ℝ)
  have hpos : 0<d := sub_pos.mpr hbad
  obtain ⟨u,hu,hholder⟩ := ha (d/8) (by positivity)
  have hdx := first_derivative_distance_of_partials u z x (d/8) (by positivity) (hu x hx)
  have hdy := first_derivative_distance_of_partials u z y (d/8) (by positivity) (hu y hy)
  have ht := dist_triangle (fderiv ℝ z x) (fderiv ℝ u x) (fderiv ℝ z y)
  have ht' := dist_triangle (fderiv ℝ u x) (fderiv ℝ u y) (fderiv ℝ z y)
  rw [dist_comm (fderiv ℝ z x) (fderiv ℝ u x)] at ht
  have hh := hholder x hx y hy hd
  dsimp only [d] at hpos hdx hdy
  linarith only [hdx,hdy,ht,ht',hpos,hh]

end JSPPenrose.FixedAxisFreezing
#print axioms JSPPenrose.FixedAxisFreezing.gradient_quarter_limit_of_approximants

