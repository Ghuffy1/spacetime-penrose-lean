module

public import JSPPenrose.EllipticStrongMaximum

/-!
Maximum and uniqueness principles with Dirichlet conditions on one part of
the boundary and homogeneous Neumann conditions on the other. An interior
ball supplies the normal direction at each Neumann point. The Dirichlet
anchor excludes the constant kernel in the mixed scalar problem.
-/

@[expose] public section

namespace JSPPenrose.Elliptic.nondivOperator

noncomputable section

open Set Filter Topology Metric InnerProductSpace
open scoped RealInnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E]
variable {A : E → E →L[ℝ] E} {b : E → E} {U : Set E} {θ T B : ℝ}

theorem mixed_maximum_principle
    (hU : IsOpen U) (hconnected : IsPreconnected U)
    (hbounded : Bornology.IsBounded U) (hnonempty : U.Nonempty)
    (helliptic : IsUniformlyElliptic A U θ)
    (htrace : ∀ x ∈ U, LinearMap.trace ℝ E (A x : E →ₗ[ℝ] E) ≤ T)
    (hdrift : ∀ x ∈ U, ‖b x‖ ≤ B)
    {function : E → ℝ} (hsmooth : ContDiffOn ℝ 2 function U)
    (hcontinuous : ContinuousOn function (closure U))
    (hoperator : ∀ x ∈ U, nondivOperator A b (fun _ => 0) function x ≤ 0)
    {anchor : E} (hanchor : anchor ∈ closure U) (hanchorValue : function anchor ≤ 0)
    (hboundary : ∀ point ∈ frontier U, function point ≤ 0 ∨
      (DifferentiableAt ℝ function point ∧
        ∃ center radius, 0 < radius ∧ ball center radius ⊆ U ∧
          dist point center = radius ∧ fderiv ℝ function point (point - center) ≤ 0)) :
    ∀ point ∈ closure U, function point ≤ 0 := by
  obtain ⟨maximum, hmaximum, hmaximal⟩ :=
    hbounded.isCompact_closure.exists_isMaxOn (hnonempty.mono subset_closure) hcontinuous
  suffices hvalue : function maximum ≤ 0 from
    fun point hpoint => (hmaximal hpoint).trans hvalue
  by_contra hvalue
  have hpositive : 0 < function maximum := lt_of_not_ge hvalue
  have hstrict : ∀ point ∈ U, function point < function maximum := by
    intro point hpoint
    refine lt_of_le_of_ne (hmaximal (subset_closure hpoint)) ?_
    intro hequal
    have hconstant := strong_maximum_principle hU hconnected helliptic htrace hdrift
      (C := 0) (fun _ _ => le_rfl) (fun _ _ => le_rfl) hsmooth hoperator hpoint
      (fun other hother => by rw [hequal]; exact hmaximal (subset_closure hother))
      (fun _ _ => by simp)
    have hanchorConstant : function anchor = function point :=
      ((hcontinuous anchor hanchor).mono subset_closure).eq_const_of_mem_closure
        hanchor hconstant
    linarith
  have hfrontier : maximum ∈ frontier U := by
    rw [hU.frontier_eq]
    exact ⟨hmaximum, fun hpoint => lt_irrefl _ (hstrict maximum hpoint)⟩
  rcases hboundary maximum hfrontier with hnonpositive | ⟨hdifferentiable,
      center, radius, hradius, hball, hdistance, hnormal⟩
  · exact (not_lt_of_ge hnonpositive) hpositive
  · have hhopf := hopf_lemma helliptic htrace hdrift (C := 0)
      (fun _ _ => le_rfl) (fun _ _ => le_rfl) hsmooth hcontinuous hoperator
      hradius hball hdistance hstrict (fun _ _ => by simp) hdifferentiable
    linarith

theorem mixed_dirichlet_neumann_unique
    (hU : IsOpen U) (hconnected : IsPreconnected U)
    (hbounded : Bornology.IsBounded U) (hnonempty : U.Nonempty)
    (helliptic : IsUniformlyElliptic A U θ)
    (htrace : ∀ x ∈ U, LinearMap.trace ℝ E (A x : E →ₗ[ℝ] E) ≤ T)
    (hdrift : ∀ x ∈ U, ‖b x‖ ≤ B)
    {first second : E → ℝ} (hfirst : ContDiffOn ℝ 2 first U)
    (hsecond : ContDiffOn ℝ 2 second U)
    (hfirstContinuous : ContinuousOn first (closure U))
    (hsecondContinuous : ContinuousOn second (closure U))
    (hoperator : ∀ x ∈ U, nondivOperator A b (fun _ => 0) first x =
      nondivOperator A b (fun _ => 0) second x)
    {anchor : E} (hanchor : anchor ∈ closure U) (hanchorValue : first anchor = second anchor)
    (hboundary : ∀ point ∈ frontier U, first point = second point ∨
      (DifferentiableAt ℝ first point ∧ DifferentiableAt ℝ second point ∧
        ∃ center radius, 0 < radius ∧ ball center radius ⊆ U ∧
          dist point center = radius ∧
          fderiv ℝ first point (point - center) =
            fderiv ℝ second point (point - center))) :
    ∀ point ∈ closure U, first point = second point := by
  have hcomparison (left right : E → ℝ)
      (hleft : ContDiffOn ℝ 2 left U) (hright : ContDiffOn ℝ 2 right U)
      (hleftContinuous : ContinuousOn left (closure U))
      (hrightContinuous : ContinuousOn right (closure U))
      (hequation : ∀ x ∈ U, nondivOperator A b (fun _ => 0) left x =
        nondivOperator A b (fun _ => 0) right x)
      (hvalue : left anchor = right anchor)
      (hdata : ∀ point ∈ frontier U, left point = right point ∨
        (DifferentiableAt ℝ left point ∧ DifferentiableAt ℝ right point ∧
          ∃ center radius, 0 < radius ∧ ball center radius ⊆ U ∧
            dist point center = radius ∧
            fderiv ℝ left point (point - center) =
              fderiv ℝ right point (point - center))) :
      ∀ point ∈ closure U, left point ≤ right point := by
    have hbound := mixed_maximum_principle hU hconnected hbounded hnonempty
      helliptic htrace hdrift (hleft.sub hright) (hleftContinuous.sub hrightContinuous)
      (function := fun point => left point - right point) ?_ hanchor ?_ ?_
    · intro point hpoint
      exact sub_nonpos.mp (hbound point hpoint)
    · intro point hpoint
      rw [nondivOperator_sub A b (fun _ => 0)
        (hleft.contDiffAt (hU.mem_nhds hpoint)) (hright.contDiffAt (hU.mem_nhds hpoint)),
        hequation point hpoint, sub_self]
    · simp [hvalue]
    · intro point hpoint
      rcases hdata point hpoint with hequal | ⟨hdleft, hdright,
          center, radius, hradius, hball, hdistance, hnormal⟩
      · exact Or.inl (by simp [hequal])
      · refine Or.inr ⟨hdleft.sub hdright, center, radius, hradius, hball, hdistance, ?_⟩
        rw [fderiv_fun_sub hdleft hdright, sub_apply, hnormal, sub_self]
  have hforward := hcomparison first second hfirst hsecond hfirstContinuous hsecondContinuous
    hoperator hanchorValue hboundary
  have hbackward := hcomparison second first hsecond hfirst hsecondContinuous hfirstContinuous
    (fun point hpoint => (hoperator point hpoint).symm) hanchorValue.symm (by
      intro point hpoint
      rcases hboundary point hpoint with hequal | ⟨hdfirst, hdsecond,
          center, radius, hradius, hball, hdistance, hnormal⟩
      · exact Or.inl hequal.symm
      · exact Or.inr ⟨hdsecond, hdfirst, center, radius, hradius, hball, hdistance, hnormal.symm⟩)
  exact fun point hpoint => le_antisymm (hforward point hpoint) (hbackward point hpoint)

end

end JSPPenrose.Elliptic.nondivOperator
