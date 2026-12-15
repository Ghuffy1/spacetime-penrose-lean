module

public import JSPPenrose.WithinFiniteJetHolder

/-! Two one-sided first jets retain a common Holder modulus under a C1 coefficient formula. -/

@[expose] public section

set_option backward.isDefEq.respectTransparency false

namespace JSPPenrose.FiniteJetCalculus

noncomputable section

open Filter Metric Set
open scoped BigOperators ContDiff Topology NNReal
open NeumannReflection

theorem exists_two_within_first_jets_composition_holder
    {Target : Type*} [NormedAddCommGroup Target] [NormedSpace ℝ Target]
    (normal : SpatialIndex) (center : SpatialPoint) (hcenter : center ∈ closedUpperHalfSpace normal)
    (outerRadius : ℝ) (houter : 0 < outerRadius)
    (first second : SpatialPoint → ℝ)
    (hfirst : ContDiffWithinAt ℝ 1 first (closedUpperHalfSpace normal) center)
    (hsecond : ContDiffWithinAt ℝ 1 second (closedUpperHalfSpace normal) center)
    (firstConstant secondConstant exponent : ℝ≥0)
    (hexponent : 0 < exponent) (hexponentOne : exponent ≤ 1)
    (hfirstHolder : HolderOnWith firstConstant exponent
      (gradientWithin first (closedUpperHalfSpace normal))
      (closedBall center outerRadius ∩ closedUpperHalfSpace normal))
    (hsecondHolder : HolderOnWith secondConstant exponent
      (gradientWithin second (closedUpperHalfSpace normal))
      (closedBall center outerRadius ∩ closedUpperHalfSpace normal))
    (formula : Jet 1 × Jet 1 → Target)
    (hformula : ContDiffWithinAt ℝ 1 formula
      (jetDomain 1 (closedUpperHalfSpace normal) ×ˢ univ)
      (withinJetOf normal 1 first center, withinJetOf normal 1 second center)) :
    ∃ radius > (0 : ℝ), radius < outerRadius ∧ ∃ constant : ℝ≥0,
      HolderOnWith constant exponent
        (fun point => formula (withinJetOf normal 1 first point, withinJetOf normal 1 second point))
        (closedBall center radius ∩ closedUpperHalfSpace normal) := by
  let half := closedUpperHalfSpace normal
  let domain := jetDomain 1 half ×ˢ (univ : Set (Jet 1))
  have hconvexHalf : Convex ℝ half :=
    (convex_Ici (0 : ℝ)).linear_preimage (EuclideanSpace.proj (𝕜 := ℝ) normal).toLinearMap
  have hdomain : domain = ((half ×ˢ (univ : Set ℝ)) ×ˢ
      (univ : Set (Word 1 → ℝ))) ×ˢ (univ : Set (Jet 1)) := by
    ext jet
    simp only [domain, jetDomain, basePoint, mem_prod, mem_univ, and_true,
      mem_preimage, true_and]
  have hconvex : Convex ℝ domain := by
    rw [hdomain]
    exact ((hconvexHalf.prod convex_univ).prod convex_univ).prod convex_univ
  obtain ⟨firstRadius, hfirstRadius, hfirstSmall, firstJetConstant, hfirstJetHolder⟩ :=
    exists_withinJet_holder_closedHalfBall normal 0 first center hcenter outerRadius houter
      (by simpa only [Nat.zero_add] using! hfirst) (fun _ => firstConstant) exponent hexponent hexponentOne
      (fun word => by simpa only [withinWordPartial_zero] using! hfirstHolder)
  obtain ⟨secondRadius, hsecondRadius, hsecondSmall, secondJetConstant, hsecondJetHolder⟩ :=
    exists_withinJet_holder_closedHalfBall normal 0 second center hcenter firstRadius hfirstRadius
      (by simpa only [Nat.zero_add] using! hsecond) (fun _ => secondConstant) exponent hexponent hexponentOne
      (fun word => by
        simpa only [withinWordPartial_zero] using! hsecondHolder.mono
          (show closedBall center firstRadius ∩ half ⊆ closedBall center outerRadius ∩ half from
            fun point hp => ⟨closedBall_subset_closedBall hfirstSmall.le hp.1, hp.2⟩))
  let jets := fun point => (withinJetOf normal 1 first point, withinJetOf normal 1 second point)
  obtain ⟨formulaConstant, neighborhood, hneighborhood, hformulaLipschitz⟩ :=
    hformula.exists_lipschitzOnWith hconvex
  have hjetContinuous : ContinuousWithinAt jets half center :=
    ((withinJetOf_contDiffWithinAt normal 1 0 first center hcenter
      (by simpa only [Nat.zero_add] using! hfirst)).continuousWithinAt).prodMk
      ((withinJetOf_contDiffWithinAt normal 1 0 second center hcenter
        (by simpa only [Nat.zero_add] using! hsecond)).continuousWithinAt)
  have hmaps : MapsTo jets half domain := by
    intro point hp
    exact ⟨by simpa only [jetDomain, mem_preimage, basePoint_withinJetOf] using! hp, mem_univ _⟩
  obtain ⟨delta, hdelta, hdeltaSubset⟩ := Metric.mem_nhdsWithin_iff.mp
    ((hjetContinuous.tendsto_nhdsWithin hmaps) hneighborhood)
  let radius := min (secondRadius / 2) (delta / 2)
  have hradius : 0 < radius := lt_min (half_pos hsecondRadius) (half_pos hdelta)
  have hradiusSecond : radius < secondRadius := (min_le_left _ _).trans_lt (half_lt_self hsecondRadius)
  have hradiusDelta : radius < delta := (min_le_right _ _).trans_lt (half_lt_self hdelta)
  have hsmallSecond (point : SpatialPoint) (hp : point ∈ closedBall center radius ∩ half) :
      point ∈ closedBall center secondRadius ∩ half :=
    ⟨closedBall_subset_closedBall hradiusSecond.le hp.1, hp.2⟩
  have hsmallFirst (point : SpatialPoint) (hp : point ∈ closedBall center radius ∩ half) :
      point ∈ closedBall center firstRadius ∩ half :=
    ⟨closedBall_subset_closedBall (hradiusSecond.trans hsecondSmall).le hp.1, hp.2⟩
  have hmap (point : SpatialPoint) (hp : point ∈ closedBall center radius ∩ half) :
      jets point ∈ neighborhood := hdeltaSubset ⟨closedBall_subset_ball hradiusDelta hp.1, hp.2⟩
  let constant : ℝ := (formulaConstant : ℝ) * max (firstJetConstant : ℝ) (secondJetConstant : ℝ)
  have hconstant : 0 ≤ constant := mul_nonneg formulaConstant.coe_nonneg
    (le_trans firstJetConstant.coe_nonneg (le_max_left _ _))
  refine ⟨radius, hradius, (hradiusSecond.trans hsecondSmall).trans hfirstSmall,
    Real.toNNReal constant, ?_⟩
  apply CompactFlatHessian.holderOnWith_of_real_distance_bound constant hconstant exponent
  intro firstPoint hf secondPoint hs
  have hjets : dist (jets firstPoint) (jets secondPoint) ≤
      max (firstJetConstant : ℝ) (secondJetConstant : ℝ) * dist firstPoint secondPoint ^ (exponent : ℝ) := by
    rw [Prod.dist_eq]
    apply max_le
    · exact (hfirstJetHolder.dist_le (hsmallFirst firstPoint hf) (hsmallFirst secondPoint hs)).trans
        (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.rpow_nonneg dist_nonneg _))
    · exact (hsecondJetHolder.dist_le (hsmallSecond firstPoint hf) (hsmallSecond secondPoint hs)).trans
        (mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.rpow_nonneg dist_nonneg _))
  exact ((hformulaLipschitz.dist_le_mul _ (hmap firstPoint hf) _ (hmap secondPoint hs)).trans
    (mul_le_mul_of_nonneg_left hjets formulaConstant.coe_nonneg)).trans_eq (by
      simp only [constant, mul_assoc])

end

end JSPPenrose.FiniteJetCalculus
