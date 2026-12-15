module

public import ProfileEstimates.ReflectedWeakTransmission
public import JSPPenrose.EvenReflectionC1

@[expose] public section

set_option backward.isDefEq.respectTransparency false
noncomputable section

namespace JSPPenrose.FixedProfileJet

open MeasureTheory Set Metric Filter Matrix NeumannReflection SmoothCoordinateChart CoupledWarp
open scoped ContDiff Topology Matrix.Norms.Elementwise

private abbrev Upper := closedUpperHalfSpace (0 : SpatialIndex)
local notation "e" => spatialDirection

private theorem plane_partial_zero {U : Set SpatialPoint} (hU : IsOpen U)
    (f : SpatialPoint → ℝ) (A : SpatialPoint →L[ℝ] ℝ) (x : SpatialPoint) (hx : x ∈ U)
    (hplane : x 0 = 0) (hzero : ∀ y ∈ U, y 0 = 0 → f y = 0)
    (hA : HasFDerivWithinAt f A (U ∩ Upper) x) (i : SpatialIndex) (hi : i ≠ 0) : A (e i) = 0 := by
  let line := fun t : ℝ => x + t • e i
  have hline : HasDerivAt line (e i) 0 := by
    simpa only [line,one_smul,id_eq] using ((hasDerivAt_id (0 : ℝ)).smul_const (e i)).const_add x
  have h0 : line 0 = x := by simp [line]
  have hball : ∀ᶠ t in 𝓝 0, line t ∈ U := hline.continuousAt (h0.symm ▸ hU.mem_nhds hx)
  have hface (t : ℝ) : line t 0 = 0 := by simp [line,spatialDirection,hplane,Ne.symm hi]
  have hu : ∀ᶠ t in 𝓝 0, line t ∈ U ∩ Upper :=
    hball.mono fun t ht => ⟨ht,le_of_eq (hface t).symm⟩
  have hcomp := hA.comp_hasDerivAt_of_eq 0 hline hu h0.symm
  have hz : f ∘ line =ᶠ[𝓝 (0:ℝ)] fun _ => 0 :=
    hball.mono fun t ht => hzero (line t) ht (hface t)
  simpa only [deriv_const] using hcomp.deriv.symm.trans hz.deriv_eq

/-- One-sided Dirichlet data killed twice in tangent directions. All
derivatives here are taken within the upper part of the coordinate chart. -/
theorem dirichlet_tangent_jet_zero {U : Set SpatialPoint} (hU : IsOpen U) (f : SpatialPoint → ℝ)
    (hf : ContDiffOn ℝ 2 f (U ∩ closedUpperHalfSpace (0 : SpatialIndex)))
    (hzero : ∀ y ∈ U, y 0 = 0 → f y = 0) (x : SpatialPoint) (hx : x ∈ U) (hplane : x 0 = 0) :
    let H := U ∩ closedUpperHalfSpace (0 : SpatialIndex)
    let A := fderivWithin ℝ f H
    let B := fderivWithin ℝ A H
    (∀ i ≠ 0, A x (e i) = 0) ∧ (∀ i k : SpatialIndex, i ≠ 0 → k ≠ 0 → B x (e i) (e k) = 0) := by
  intro H A B
  have hu : UniqueDiffOn ℝ H := by
    simpa only [H,inter_comm] using (uniqueDiffOn_closedUpperHalfSpace (0 : SpatialIndex)).inter hU
  have hA : ContDiffOn ℝ 1 A H := hf.fderivWithin hu (by norm_num)
  have first (y : SpatialPoint) (hy : y ∈ U) (hp : y 0 = 0) (i : SpatialIndex) (hi : i ≠ 0) :
      A y (e i) = 0 :=
    plane_partial_zero hU f _ y hy hp hzero ((hf.differentiableOn (by norm_num)) y ⟨hy,le_of_eq hp.symm⟩).hasFDerivWithinAt i hi
  refine ⟨first x hx hplane,?_⟩
  intro i k hi hk
  let ev := ContinuousLinearMap.apply ℝ ℝ (e k)
  have hB := ((hA.differentiableOn one_ne_zero) x ⟨hx,le_of_eq hplane.symm⟩).hasFDerivWithinAt
  exact plane_partial_zero hU (fun y => A y (e k)) _
    x hx hplane (fun y hy hp => first y hy hp k hk)
      (ev.hasFDerivAt.comp_hasFDerivWithinAt x hB) i hi

/-- The positive normal trace coefficient forces the normal-normal
component with zero tangential Hessian in a block-product chart. -/
theorem normal_hessian_zero_of_product_trace (G : CovariantTensor) (hG : G.PosDef)
    (hcol : ∀ i ≠ 0, G i 0 = 0) (hrow : ∀ i ≠ 0, G 0 i = 0) (scale : ℝ) (hs : 0 < scale) (j : Input)
    (hdf : ∀ i ≠ 0, j.2.2.1 i = 0)
    (hH : ∀ i k : SpatialIndex, i ≠ 0 → k ≠ 0 → j.2.2.2 i k = 0)
    (heq : traceValue G 0 scale hs j = 0) : j.2.2.2 0 0 = 0 := by
  let b := fluxWeight G scale hs j
  let v := gradient G j
  let C := tracePrincipal G scale hs j
  have hb : 0 < b := div_pos (profileLapse_pos _ _) (Real.sqrt_pos.mpr (denominator_pos G scale hs j))
  have hC : 0 < C 0 0 := (tracePrincipal_posDef G hG scale hs j).diag_pos
  have hv (i : SpatialIndex) (hi : i ≠ 0) : v i = 0 := by
    unfold v gradient Matrix.mulVec dotProduct
    simp [Fin.sum_univ_three,hdf 1 (by decide),hdf 2 (by decide),hcol i hi]
  have hCcol (i : SpatialIndex) (hi : i ≠ 0) : C i 0 = 0 := by
    change G i 0 - correction G scale hs j * (v i * v 0) = 0
    rw [hcol i hi,hv i hi]; ring
  have hCrow (i : SpatialIndex) (hi : i ≠ 0) : C 0 i = 0 := by
    change G 0 i - correction G scale hs j * (v 0 * v i) = 0
    rw [hrow i hi,hv i hi]; ring
  have ht : traceValue G 0 scale hs j = b * ∑ i, ∑ k, C i k * j.2.2.2 i k := by
    simp only [traceValue,sumTensor,zero_add,tensorTrace,tensorPairing,C,tracePrincipal,b,Matrix.sub_apply,
      Matrix.smul_apply,Matrix.vecMulVec_apply,smul_eq_mul,Finset.mul_sum,← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun k _ => by ring
  rw [ht] at heq
  simp only [Fin.sum_univ_three,hCcol 1 (by decide),hCcol 2 (by decide),hCrow 1 (by decide),hCrow 2 (by decide),
    hH 1 1 (by decide) (by decide),hH 1 2 (by decide) (by decide),
    hH 2 1 (by decide) (by decide),hH 2 2 (by decide) (by decide),mul_zero,zero_mul,add_zero] at heq
  exact (mul_eq_zero.mp ((mul_eq_zero.mp heq).resolve_left hb.ne')).resolve_left hC.ne'

private theorem clm_equal_on_axes (A B : SpatialPoint →L[ℝ] ℝ)
    (h : ∀ i, A (e i) = B (e i)) : A = B := by
  ext v
  have hv : (∑ i : SpatialIndex, v i • e i) = v := by
    simpa only [EuclideanSpace.basisFun_repr, EuclideanSpace.basisFun_apply,spatialDirection] using
      (EuclideanSpace.basisFun SpatialIndex ℝ).sum_repr v
  rw [← hv]
  simp only [map_sum,map_smul,h]

private theorem reflect_axis (i : SpatialIndex) :
    reflection 0 (e i) = reflectionSign 0 i • e i := by
  ext k
  rw [reflection_apply]
  by_cases h : k = i
  · subst k
    simp [spatialDirection]
  · simp [spatialDirection,h]

/-- One-sided C¹ reflection with prescribed parity. Plane value and
derivative matching are imposed only at points of the local patch. -/
theorem signed_extension_C1_of_plane_jet {U : Set SpatialPoint} (hU : IsOpen U)
    (hinv : ∀ x ∈ U, reflection 0 x ∈ U) (a : ℝ) (f : SpatialPoint → ℝ)
    (hf : ContDiffOn ℝ 1 f (U ∩ closedUpperHalfSpace (0 : SpatialIndex)))
    (hval : ∀ x ∈ U, x 0 = 0 → f x = a*f x)
    (hdf : ∀ x ∈ U, x 0 = 0 → ∀ i : SpatialIndex,
      let A := fderivWithin ℝ f (U ∩ closedUpperHalfSpace (0 : SpatialIndex)) x
      A (e i) = (a * reflectionSign 0 i) * A (e i)) :
    ContDiffOn ℝ 1 (signedExtension 0 a f) U ∧
      ∀ x ∈ U, ∀ i : SpatialIndex,
        fderiv ℝ (signedExtension 0 a f) x (e i) =
          signedExtension 0 (a * reflectionSign 0 i)
            (fun y => fderivWithin ℝ f (U ∩ closedUpperHalfSpace (0 : SpatialIndex)) y (e i)) x := by
  let H := U ∩ Upper
  let L := U ∩ {x : SpatialPoint | x 0 ≤ 0}
  let A := fderivWithin ℝ f H
  let R := reflection (0 : SpatialIndex)
  let r := R.toContinuousLinearEquiv.toContinuousLinearMap
  let D := fun x : SpatialPoint => if 0 ≤ x 0 then A x else a • (A (R x)).comp r
  let F := signedExtension 0 a f
  have hu : UniqueDiffOn ℝ H := by
    simpa only [H,inter_comm] using (uniqueDiffOn_closedUpperHalfSpace (0 : SpatialIndex)).inter hU
  have hAc : ContinuousOn A H := hf.continuousOn_fderivWithin hu le_rfl
  have hm : MapsTo R L H := by
    intro x hx
    refine ⟨hinv x hx.1,?_⟩
    change 0 ≤ reflection 0 x 0
    rw [reflection_apply_normal]
    exact neg_nonneg.mpr hx.2
  have hmatch (x : SpatialPoint) (hx : x ∈ U) (hp : x 0 = 0) : A x = a • (A (R x)).comp r := by
    rw [show R x = x from reflection_fix_of_normal_zero 0 x hp]
    apply clm_equal_on_axes
    intro i
    change A x (e i) = a * A x (R (e i))
    rw [show R (e i) = _ from reflect_axis i,map_smul]
    change A x (e i) = a * (reflectionSign 0 i * A x (e i))
    rw [← mul_assoc]
    exact hdf x hx hp i
  have hDu : EqOn D A H := fun x hx => ite_eq_left hx.2
  have hDl : EqOn D (fun y => a • (A (R y)).comp r) L := by
    intro x hx
    by_cases hp : 0 ≤ x 0
    · exact (ite_eq_left hp).trans (hmatch x hx.1 (le_antisymm hx.2 hp))
    · exact ite_eq_right hp
  have hFu : EqOn F f H := fun x hx => signedExtension_of_nonneg 0 a f hx.2
  have hFl : EqOn F (fun y => a * f (R y)) L := by
    intro x hx
    change F x = a * f (R x)
    by_cases hp : 0 ≤ x 0
    · rw [show R x = x from reflection_fix_of_normal_zero 0 x (le_antisymm hx.2 hp)]
      exact (signedExtension_of_nonneg 0 a f hp).trans (hval x hx.1 (le_antisymm hx.2 hp))
    · exact signedExtension_of_neg 0 a f (lt_of_not_ge hp)
  have hcover : H ∪ L = U := by
    ext x
    change (x ∈ U ∧ 0 ≤ x 0) ∨ (x ∈ U ∧ x 0 ≤ 0) ↔ x ∈ U
    constructor
    · rintro (h|h) <;> exact h.1
    · intro hx
      rcases le_total 0 (x 0) with h|h
      · exact Or.inl ⟨hx,h⟩
      · exact Or.inr ⟨hx,h⟩
  have houtsideU {x : SpatialPoint} (h : ¬ 0 ≤ x 0) : x ∉ closure H := fun hx =>
    h (closure_minimal inter_subset_right (isClosed_le continuous_const (EuclideanSpace.proj (0 : SpatialIndex)).continuous) hx)
  have houtsideL {x : SpatialPoint} (h : ¬ x 0 ≤ 0) : x ∉ closure L := fun hx =>
    h (closure_minimal inter_subset_right (isClosed_le (EuclideanSpace.proj (0 : SpatialIndex)).continuous continuous_const) hx)
  have hD (x : SpatialPoint) (hx : x ∈ U) : HasFDerivAt F (D x) x := by
    have hupper : HasFDerivWithinAt F (D x) H x := by
      by_cases hp : 0 ≤ x 0
      · rw [hDu ⟨hx,hp⟩]
        exact ((hf.differentiableOn one_ne_zero x ⟨hx,hp⟩).hasFDerivWithinAt).congr' hFu ⟨hx,hp⟩
      · exact HasFDerivWithinAt.of_notMem_closure (houtsideU hp)
    have hlower : HasFDerivWithinAt F (D x) L x := by
      by_cases hp : x 0 ≤ 0
      · rw [hDl ⟨hx,hp⟩]
        have hcomp := ((hf.differentiableOn one_ne_zero (R x) (hm ⟨hx,hp⟩)).hasFDerivWithinAt.comp x
          R.toContinuousLinearEquiv.hasFDerivAt.hasFDerivWithinAt hm).const_smul a
        exact hcomp.congr' hFl ⟨hx,hp⟩
      · exact HasFDerivWithinAt.of_notMem_closure (houtsideL hp)
    have hfull := hupper.union hlower
    rw [hcover] at hfull
    exact hfull.hasFDerivAt (hU.mem_nhds hx)
  have hcU : ContinuousOn D H := hAc.congr hDu
  have hcL : ContinuousOn D L := ((hAc.comp R.continuous.continuousOn hm).clm_comp continuousOn_const).const_smul a |>.congr hDl
  have hDc : ContinuousOn D U := by
    intro x hx
    rw [← hcover]
    apply ContinuousWithinAt.union
    · by_cases hp : 0 ≤ x 0
      · exact hcU x ⟨hx,hp⟩
      · exact continuousWithinAt_of_notMem_closure (houtsideU hp)
    · by_cases hp : x 0 ≤ 0
      · exact hcL x ⟨hx,hp⟩
      · exact continuousWithinAt_of_notMem_closure (houtsideL hp)
  constructor
  · rw [show (1 : ℕ∞ω) = 0 + 1 from rfl,contDiffOn_succ_iff_fderiv_of_isOpen hU]
    exact ⟨fun x hx => (hD x hx).differentiableAt.differentiableWithinAt, by simp,
      contDiffOn_zero.mpr (hDc.congr fun x hx => (hD x hx).fderiv)⟩
  · intro x hx i
    rw [(hD x hx).fderiv]
    by_cases hp : 0 ≤ x 0
    · rw [hDu ⟨hx,hp⟩,signedExtension_of_nonneg 0 _ _ hp]
    · rw [hDl ⟨hx,(lt_of_not_ge hp).le⟩,signedExtension_of_neg 0 _ _ (lt_of_not_ge hp)]
      change a * A (R x) (R (e i)) = (a * reflectionSign 0 i) * A (R x) (e i)
      rw [show R (e i) = _ from reflect_axis i,map_smul]
      exact (mul_assoc _ _ _).symm

/-- The upper-half jet uses the one-sided derivative and its one-sided
derivative; the Christoffel correction is the ambient product metric's. -/
def upperDirichletJet (U : Set SpatialPoint) (g : TensorField) (f z : SpatialPoint → ℝ)
    (dz : SpatialPoint → CartesianPoint) (x : SpatialPoint) : Input :=
  let H := U ∩ closedUpperHalfSpace (0 : SpatialIndex)
  let A := fderivWithin ℝ f H
  let B := fderivWithin ℝ A H
  (z x,dz x,(fun i => A x (e i)), fun i k => B x (e i) (e k) -
      ∑ a, coordinateChristoffel g x a i k * A x (e a))

private theorem product_inverse_normal (g : TensorField) (x : SpatialPoint) (hp : (g x).PosDef)
    (hg : ProductCollarAt g x) :
    (∀ i, (g x)⁻¹ i 0 = if i = 0 then 1 else 0) ∧
    (∀ i, (g x)⁻¹ 0 i = if i = 0 then 1 else 0) := by
  have h1 := Matrix.nonsing_inv_mul (g x) (isUnit_iff_ne_zero.mpr hp.det_pos.ne')
  have h2 := Matrix.mul_nonsing_inv (g x) (isUnit_iff_ne_zero.mpr hp.det_pos.ne')
  constructor
  · intro i
    have h := congrFun (congrFun h1 i) 0
    simpa [Matrix.mul_apply,fun k => (hg.normalColumn k).self_of_nhds,Matrix.one_apply] using h
  · intro i
    have h := congrFun (congrFun h2 0) i
    simpa [Matrix.mul_apply,fun k => (hg.normalRow k).self_of_nhds,Matrix.one_apply,eq_comm] using h

private theorem product_christoffel_upper_normal (g : TensorField) (x : SpatialPoint) (hp : (g x).PosDef)
    (hg : ProductCollarAt g x) (i k : SpatialIndex) : coordinateChristoffel g x 0 i k = 0 := by
  have hG := (product_inverse_normal g x hp hg).2
  have hc (u : SpatialPoint → ℝ) (v : ℝ) (j : SpatialIndex) (hu : u =ᶠ[𝓝 x] (fun _ => v)) :
      JSPPenrose.partialDerivative j u x = 0 := by
    unfold JSPPenrose.partialDerivative
    rw [hu.fderiv_eq, fderiv_const_apply, _root_.zero_apply]
  unfold coordinateChristoffel
  simp [hG,hc _ _ i (hg.normalRow k),hc _ _ k (hg.normalColumn i),(hg.stationary i k).self_of_nhds]

/-- At a physical point of a product collar, the zero Dirichlet value
and canonical capillary trace equation determine both pure types of
second derivative. Mixed normal/tangential entries are unrestricted. -/
theorem physical_dirichlet_boundary_jet {U : Set SpatialPoint} (hU : IsOpen U)
    (g : TensorField) (f z : SpatialPoint → ℝ) (dz : SpatialPoint → CartesianPoint)
    (scale τ : ℝ) (hs : 0 < scale)
    (hf : ContDiffOn ℝ 2 f (U ∩ closedUpperHalfSpace (0 : SpatialIndex)))
    (hzero : ∀ y ∈ U, y 0 = 0 → f y = 0) (x : SpatialPoint) (hx : x ∈ U) (hplane : x 0 = 0)
    (hp : (g x).PosDef) (hg : ProductCollarAt g x)
    (heq : traceValue (g x)⁻¹ 0 scale hs (upperDirichletJet U g f z dz x) = τ*f x) :
    let H := U ∩ closedUpperHalfSpace (0 : SpatialIndex)
    let A := fderivWithin ℝ f H
    let B := fderivWithin ℝ A H
    (∀ i ≠ 0, A x (e i) = 0) ∧ B x (e 0) (e 0) = 0 ∧
      (∀ i k : SpatialIndex, i ≠ 0 → k ≠ 0 → B x (e i) (e k) = 0) := by
  intro H A B
  obtain ⟨hfirst,htan⟩ := dirichlet_tangent_jet_zero hU f hf hzero x hx hplane
  let j := upperDirichletJet U g f z dz x
  have hj (i k : SpatialIndex) : j.2.2.2 i k = B x (e i) (e k) := by
    change B x (e i) (e k) - (∑ a, coordinateChristoffel g x a i k * A x (e a)) = _
    have hz (a : SpatialIndex) : coordinateChristoffel g x a i k * A x (e a) = 0 := by
      by_cases ha : a = 0
      · simp only [ha,product_christoffel_upper_normal g x hp hg i k,zero_mul]
      · exact mul_eq_zero_of_right _ (hfirst a ha)
    simp only [hz,Finset.sum_const_zero,sub_zero]
  obtain ⟨hcol,hrow⟩ := product_inverse_normal g x hp hg
  have hτ : traceValue (g x)⁻¹ 0 scale hs j = 0 := by simpa [j,hzero x hx hplane] using heq
  have hN := normal_hessian_zero_of_product_trace _ hp.inv
    (fun i hi => by rw [hcol,ite_eq_right hi]) (fun i hi => by rw [hrow,ite_eq_right hi])
    scale hs j hfirst (fun i k hi hk => (hj i k).trans (htan i k hi hk)) hτ
  exact ⟨hfirst,(hj 0 0).symm.trans hN,htan⟩

/-- The odd reflection of the actual one-sided first scalar is C² on
the full chart. The trace equation supplies exactly the missing pure
normal second derivative at the face. -/
theorem odd_C2_of_product_dirichlet_trace {U : Set SpatialPoint} (hU : IsOpen U)
    (hinv : ∀ x ∈ U, reflection 0 x ∈ U)
    (g : TensorField) (f z : SpatialPoint → ℝ) (dz : SpatialPoint → CartesianPoint)
    (scale τ : ℝ) (hs : 0 < scale)
    (hf : ContDiffOn ℝ 2 f (U ∩ closedUpperHalfSpace (0 : SpatialIndex)))
    (hzero : ∀ x ∈ U, x 0 = 0 → f x = 0)
    (hface : ∀ x ∈ U, x 0 = 0 → (g x).PosDef ∧ ProductCollarAt g x ∧
      traceValue (g x)⁻¹ 0 scale hs (upperDirichletJet U g f z dz x) = τ*f x) :
    ContDiffOn ℝ 2 (signedExtension 0 (-1) f) U ∧
      (∀ x ∈ U, signedExtension 0 (-1) f (reflection 0 x) = -signedExtension 0 (-1) f x) ∧
      EqOn (signedExtension 0 (-1) f) f (U ∩ closedUpperHalfSpace (0 : SpatialIndex)) := by
  let H := U ∩ Upper
  let A := fderivWithin ℝ f H
  let B := fderivWithin ℝ A H
  let F := signedExtension (0 : SpatialIndex) (-1) f
  have hu : UniqueDiffOn ℝ H := by
    simpa only [H,inter_comm] using (uniqueDiffOn_closedUpperHalfSpace (0 : SpatialIndex)).inter hU
  have hA : ContDiffOn ℝ 1 A H := hf.fderivWithin hu (by norm_num)
  have hj (x : SpatialPoint) (hx : x ∈ U) (hp : x 0 = 0) :=
    physical_dirichlet_boundary_jet hU g f z dz scale τ hs hf hzero x hx hp (hface x hx hp).1
      (hface x hx hp).2.1 (hface x hx hp).2.2
  have hmatch (x : SpatialPoint) (hx : x ∈ U) (hp : x 0 = 0) (i : SpatialIndex) :
      A x (e i) = ((-1 : ℝ)*reflectionSign 0 i)*A x (e i) := by
    by_cases hi : i = 0
    · simp [hi,reflectionSign]
    · rw [(hj x hx hp).1 i hi]; simp
  obtain ⟨hC,hformula⟩ := signed_extension_C1_of_plane_jet hU hinv (-1) f (hf.of_le (by norm_num))
    (fun x hx hp => by rw [hzero x hx hp]; simp) hmatch
  have hgrad (k : SpatialIndex) : ContDiffOn ℝ 1 (fun x => fderiv ℝ F x (e k)) U := by
    let p := fun y => A y (e k)
    let a := (-1 : ℝ) * reflectionSign 0 k
    have hp : ContDiffOn ℝ 1 p H := hA.clm_apply contDiffOn_const
    have hdp (x : SpatialPoint) (hx : x ∈ H) (i : SpatialIndex) :
        fderivWithin ℝ p H x (e i) = B x (e i) (e k) := by
      let ev := ContinuousLinearMap.apply ℝ ℝ (e k)
      exact congrArg (fun L : SpatialPoint →L[ℝ] ℝ => L (e i))
        ((ev.hasFDerivAt.comp_hasFDerivWithinAt x (hA.differentiableOn one_ne_zero x hx).hasFDerivWithinAt).fderivWithin (hu x hx))
    have hm2 (x : SpatialPoint) (hx : x ∈ U) (hplane : x 0 = 0) (i : SpatialIndex) :
        fderivWithin ℝ p H x (e i) = (a * reflectionSign 0 i)*fderivWithin ℝ p H x (e i) := by
      rw [hdp x ⟨hx,le_of_eq hplane.symm⟩]
      obtain ⟨_,hN,hT⟩ := hj x hx hplane
      by_cases hi : i = 0 <;> by_cases hk : k = 0
      · subst i; subst k; rw [hN]; simp
      · simp [hi,hk,a,reflectionSign]
      · simp [hi,hk,a,reflectionSign]
      · rw [hT i k hi hk]; simp
    exact (signed_extension_C1_of_plane_jet hU hinv a p hp
      (fun x hx hplane => hmatch x hx hplane k) hm2).1.congr (fun x hx => hformula x hx k)
  refine ⟨?_,?_,fun x hx => signedExtension_of_nonneg 0 (-1) f hx.2⟩
  · rw [show (2 : ℕ∞ω) = 1+1 from rfl,contDiffOn_succ_iff_fderiv_of_isOpen hU]
    refine ⟨hC.differentiableOn one_ne_zero,by simp,contDiffOn_clm_apply.mpr ?_⟩
    intro v
    have hv : (∑ i : SpatialIndex, v i • e i) = v := by
      simpa only [EuclideanSpace.basisFun_repr,EuclideanSpace.basisFun_apply,spatialDirection] using
        (EuclideanSpace.basisFun SpatialIndex ℝ).sum_repr v
    have hsums : ContDiffOn ℝ 1 (fun x => ∑ i : SpatialIndex, v i • fderiv ℝ F x (e i)) U :=
      ContDiffOn.sum fun i _ => (contDiffOn_const (c := v i)).mul (hgrad i)
    apply hsums.congr
    intro x _
    change fderiv ℝ F x v = _
    conv_lhs => rw [← hv]
    simp only [map_sum,map_smul]
  · intro x hx
    rcases lt_trichotomy 0 (x 0) with h|h|h
    · rw [signedExtension_reflection 0 (-1) f h,signedExtension_of_nonneg 0 (-1) f h.le,neg_one_mul]
    · rw [reflection_fix_of_normal_zero 0 x h.symm,signedExtension_of_nonneg 0 (-1) f h.le,hzero x hx h.symm,neg_zero]
    · have hr : 0 ≤ (reflection (0 : SpatialIndex) x) 0 := by
        rw [reflection_apply_normal]
        exact neg_nonneg.mpr h.le
      rw [signedExtension_of_nonneg 0 (-1) f hr,signedExtension_of_neg 0 (-1) f h,neg_one_mul,neg_neg]

end JSPPenrose.FixedProfileJet
