module

public import ProfileEstimates.ActiveCutoffEnergy
public import ProfileEstimates.ProductFaceSource
public import JSPPenrose.NeumannReflection
public import JSPPenrose.CoordinateLaplacian

@[expose] public section

set_option backward.isDefEq.respectTransparency false

noncomputable section

namespace JSPPenrose.FixedProfileJet

open CoupledWarp ClosedFloorEstimates NeumannReflection MeasureTheory
open scoped Topology

/-- Pullback by the reflection in the first coordinate negates both
differentials of the odd graph function at the join. -/
structure OddJoinJet (j : Input) : Prop where
  first : ∀ i, reflectionSign 0 i * j.2.2.1 i = -j.2.2.1 i
  second : ∀ i k, (reflectionSign 0 i * reflectionSign 0 k) * j.2.2.2 i k = -j.2.2.2 i k

private theorem partial_of_reflection_law {f : CoordinateSpace 3 → ℝ}
    (hf : Differentiable ℝ f) (i : SpatialIndex) (x : CoordinateSpace 3) (a : ℝ)
    (h : (fun y => f (reflection 0 y)) =ᶠ[𝓝 x] (fun y => a * f y)) :
    reflectionSign 0 i * NeumannReflection.partialDerivative i f (reflection 0 x) =
      a * NeumannReflection.partialDerivative i f x := by
  rw [← partialDerivative_comp_reflection hf]
  unfold NeumannReflection.partialDerivative
  rw [h.fderiv_eq, fderiv_const_mul (hf x)]
  rfl

/-- A C² function odd under coordinate reflection in a neighborhood of the
join gives the required first- and second-derivative parity there. -/
theorem oddJoinJet_of_local_odd (f : CoordinateSpace 3 → ℝ) (hf : ContDiff ℝ 2 f)
    (x : CoordinateSpace 3) (hx : x 0 = 0)
    (hodd : (fun y => f (reflection 0 y)) =ᶠ[𝓝 x] (fun y => -f y))
    (z : ℝ) (dz : CartesianPoint) :
    OddJoinJet (z, dz, (fun i => NeumannReflection.partialDerivative i f x),
      (fun i k => NeumannReflection.partialDerivative i (NeumannReflection.partialDerivative k f) x)) := by
  let D := fun i => NeumannReflection.partialDerivative i f
  have hdiff := hf.differentiable (by norm_num)
  have hD (k : SpatialIndex) : Differentiable ℝ (D k) :=
    ((hf.fderiv_right (m := 1) (by norm_num)).clm_apply
      (contDiff_const (c := EuclideanSpace.single k (1 : ℝ)))).differentiable_one
  have hfix : reflection 0 x = x := by
    ext i
    rw [reflection_apply]
    by_cases hi : i = 0
    · subst i
      simp [hx]
    · simp [reflectionSign, hi]
  have hnear : (fun y => f (reflection 0 y)) =ᶠ[𝓝 x] (fun y => (-1 : ℝ) * f y) := by
    simpa only [neg_one_mul] using hodd
  have hpar (k : SpatialIndex) : (fun y => D k (reflection 0 y)) =ᶠ[𝓝 x]
      (fun y => (-reflectionSign 0 k) * D k y) := by
    filter_upwards [hnear.eventuallyEq_nhds] with y hy
    have hd := partial_of_reflection_law hdiff k y (-1) hy
    change reflectionSign 0 k * D k (reflection 0 y) = -1 * D k y at hd
    have hid := congrArg (fun z : ℝ => reflectionSign 0 k * z) hd
    simpa only [← mul_assoc, reflectionSign_mul_self, one_mul, mul_neg_one] using hid
  constructor
  · intro i
    simpa only [hfix, neg_one_mul] using partial_of_reflection_law hdiff i x (-1) hnear
  · intro i k
    have hd := partial_of_reflection_law (hD k) i x (-reflectionSign 0 k) (hpar k)
    rw [hfix] at hd
    have hid := congrArg (fun z : ℝ => reflectionSign 0 k * z) hd
    change (reflectionSign 0 i * reflectionSign 0 k) * NeumannReflection.partialDerivative i (D k) x =
      -NeumannReflection.partialDerivative i (D k) x
    calc
      _ = reflectionSign 0 k * (reflectionSign 0 i * NeumannReflection.partialDerivative i (D k) x) := by ring
      _ = _ := by simpa only [← mul_assoc, mul_neg, reflectionSign_mul_self, neg_one_mul] using hid

theorem oddJoin_jet_components (j : Input) (h : OddJoinJet j) :
    (∀ i ≠ (0 : SpatialIndex), j.2.2.1 i = 0) ∧
    (∀ i, j.2.2.2 i i = 0) ∧
    (∀ i k : SpatialIndex, i ≠ 0 → k ≠ 0 → j.2.2.2 i k = 0) := by
  refine ⟨?_, ?_, ?_⟩
  · intro i hi
    have hf := h.first i
    simp only [reflectionSign, ite_eq_right hi, one_mul] at hf
    linarith only [hf]
  · intro i
    have hH := h.second i i
    rw [reflectionSign_mul_self, one_mul] at hH
    linarith only [hH]
  · intro i k hi hk
    have hH := h.second i k
    simp only [reflectionSign, ite_eq_right hi, ite_eq_right hk, one_mul] at hH
    linarith only [hH]

/-- In normalized product coordinates the only connection coefficients
that could see the odd function's nonzero normal derivative vanish. This
identifies the parity of the covariant Hessian used in the finite jet. -/
theorem oddJoinJet_of_product_metric (metric : TensorField) (f : SpatialPoint → ℝ)
    (hf : ContDiff ℝ 2 f) (x : SpatialPoint) (hx : x 0 = 0)
    (hodd : (fun y => f (reflection 0 y)) =ᶠ[𝓝 x] (fun y => -f y))
    (hmetric : metric x = 1)
    (hrow : ∀ i, (fun y => metric y 0 i) =ᶠ[𝓝 x] (fun _ => if i = 0 then 1 else 0))
    (hcol : ∀ i, (fun y => metric y i 0) =ᶠ[𝓝 x] (fun _ => if i = 0 then 1 else 0))
    (hstationary : ∀ i k, JSPPenrose.partialDerivative 0 (fun y => metric y i k) x = 0)
    (z : ℝ) (dz : CartesianPoint) :
    OddJoinJet (z, dz, (fun i => JSPPenrose.partialDerivative i f x), coordinateHessian metric f x) := by
  have h := oddJoinJet_of_local_odd f hf x hx hodd z dz
  obtain ⟨ha, _, _⟩ := oddJoin_jet_components _ h
  have hconstant (g : SpatialPoint → ℝ) (c : ℝ) (i : SpatialIndex)
      (hg : g =ᶠ[𝓝 x] (fun _ => c)) : JSPPenrose.partialDerivative i g x = 0 := by
    unfold JSPPenrose.partialDerivative
    rw [hg.fderiv_eq, fderiv_const_apply, _root_.zero_apply]
  have hΓ (i k : SpatialIndex) : coordinateChristoffel metric x 0 i k = 0 := by
    unfold coordinateChristoffel
    rw [hmetric, inv_one, Finset.sum_eq_single 0]
    · rw [hconstant _ _ _ (hrow k), hconstant _ _ _ (hcol i), hstationary]
      ring
    · intro b _ hb
      simp [Ne.symm hb]
    · simp
  have hcov (i k : SpatialIndex) : coordinateHessian metric f x i k =
      NeumannReflection.partialDerivative i (NeumannReflection.partialDerivative k f) x := by
    unfold coordinateHessian
    have hzero : ∀ a : SpatialIndex, coordinateChristoffel metric x a i k *
        JSPPenrose.partialDerivative a f x = 0 := by
      intro a
      by_cases h0 : a = 0
      · simp only [h0, hΓ, zero_mul]
      · exact mul_eq_zero_of_right _ (ha a h0)
    simp only [hzero, Finset.sum_const_zero, sub_zero]
    rfl
  refine ⟨h.first, ?_⟩
  intro i k
  change _ * coordinateHessian metric f x i k = -coordinateHessian metric f x i k
  rw [hcov]
  exact h.second i k

/-- Mixed normal-tangential Hessian entries may be nonzero. The actual
projected trace still vanishes at the product join with zero prepared tensor. -/
theorem traceValue_zero_at_odd_join (scale : ℝ) (hscale : 0 < scale) (j : Input)
    (h : OddJoinJet j) : traceValue 1 0 scale hscale j = 0 := by
  obtain ⟨haxis, hdiag, _⟩ := oddJoin_jet_components j h
  rw [orthonormal_axial_trace 0 scale hscale j haxis]
  simp [transverseTrace, sumTensor, hdiag]

/-- On the reflected collar the mean curvature, prepared tensor and
boundary weight vanish. The projected trace identity then cancels the
canonical boundary load for all homotopy parameters and either normal. -/
theorem boundaryLoad_zero_at_odd_join (scale : ℝ) (hscale : 0 < scale) (j : Input)
    (h : OddJoinJet j) (s : ℝ) (normal : CartesianPoint) (switch : ℝ → ℝ) :
    boundaryLoad 1 0 scale hscale s normal 0 0 0 switch j = 0 := by
  simp [boundaryLoad, traceValue_zero_at_odd_join scale hscale j h, tensorPairing]

/-- The signed weak balance with a reflected product join has zero tested
bulk integral. There is no lower bound on the normal slope in this theorem. -/
theorem bulk_integral_zero_at_odd_join {X B : Type*} [MeasurableSpace X] [MeasurableSpace B]
    (μ : Measure X) (ν : Measure B) (scale : ℝ) (hscale : 0 < scale) (s : ℝ)
    (j : B → Input) (normal : B → CartesianPoint) (switch : ℝ → ℝ) (test : B → ℝ)
    (work : X → ℝ) (h : ∀ᵐ y ∂ν, OddJoinJet (j y))
    (hbalance : |∫ x, work x ∂μ| = |∫ y, test y *
      boundaryLoad 1 0 scale hscale s (normal y) 0 0 0 switch (j y) ∂ν|) :
    (∫ x, work x ∂μ) = 0 := by
  have heq : (fun y => test y * boundaryLoad 1 0 scale hscale s (normal y) 0 0 0 switch (j y)) =ᵐ[ν]
      (fun _ => (0 : ℝ)) := by
    filter_upwards [h] with y hy
    simp only [boundaryLoad_zero_at_odd_join scale hscale (j y) hy, mul_zero]
  rw [integral_congr_ae heq, integral_zero, abs_zero, abs_eq_zero] at hbalance
  exact hbalance

/-- Product-join floor source comparison in terms of the reflected jet,
without separately prescribing tangential Hessian entries or the trace. -/
theorem scalarLoad_lt_odd_join_critical_terms (scale : ℝ) (hscale : 0 < scale) (j : Input)
    (h : OddJoinJet j) (hsym : ∀ i k, j.2.2.2 i k = j.2.2.2 k i)
    (hcritical : heightCovector 1 scale hscale j = 0)
    (s delta capillarity epsilon size ρ P₀ P₁ : ℝ) (penalty : ℝ → ℝ)
    (hpen : penalty 0 = 1) (hfloor : height 1 scale hscale j = -epsilon)
    (hs : s < 4) (hdelta : delta ≤ 1) (hcap : 0 ≤ capillarity)
    (hcharge : ρ < size * (P₀ + (1 - (denominator 1 scale hscale j)⁻¹) * P₁)) :
    scalarLoad 1 0 scale hscale s delta capillarity epsilon size ρ P₀ P₁ penalty j <
      conformalWeight 1 scale hscale j *
        (criticalBochnerTensor (sumTensor 1 0 scale hscale j)
          (slopeVector 1 scale hscale j) (traceValue 1 0 scale hscale j) +
          capillarity * profileCapillarySlope scale (height 1 scale hscale j) (slopeNormSq 1 j)) := by
  obtain ⟨haxis, _, htangent⟩ := oddJoin_jet_components j h
  simpa only [traceValue_zero_at_odd_join scale hscale j h] using
    scalarLoad_lt_product_face_critical_terms scale hscale j haxis hsym htangent
      (traceValue_zero_at_odd_join scale hscale j h) hcritical s delta capillarity epsilon size
      ρ P₀ P₁ penalty hpen hfloor hs hdelta hcap hcharge

end JSPPenrose.FixedProfileJet
