module

public import JSPPenrose.WithinFiniteJetCalculus
public import JSPPenrose.FiniteJetHolder
public import Mathlib.Analysis.Convex.Basic

/-!
Holder gradients of the highest within-word derivatives control the
complete next jet on a smaller closed half-ball. A locally smooth function
of that jet inherits the same exponent.
-/

@[expose] public section

set_option backward.isDefEq.respectTransparency false

namespace JSPPenrose.FiniteJetCalculus

noncomputable section

open Filter Metric Set
open scoped BigOperators ContDiff NNReal Topology
open JSPPenrose.NeumannReflection

private theorem convex_halfJetDomain (normal : SpatialIndex) (order : ℕ) :
    Convex ℝ (jetDomain order (closedUpperHalfSpace normal)) := by
  induction order with
  | zero =>
    have hequal : jetDomain 0 (closedUpperHalfSpace normal) =
        closedUpperHalfSpace normal ×ˢ (univ : Set ℝ) := by
      ext jet
      exact ⟨fun h => ⟨h, mem_univ _⟩, fun h => h.1⟩
    rw [hequal]
    exact ((convex_Ici (0 : ℝ)).linear_preimage
      (EuclideanSpace.proj (𝕜 := ℝ) normal).toLinearMap).prod convex_univ
  | succ order ih =>
    have hequal : jetDomain (order + 1) (closedUpperHalfSpace normal) =
        jetDomain order (closedUpperHalfSpace normal) ×ˢ (univ : Set (Word (order + 1) → ℝ)) := by
      ext jet
      exact ⟨fun h => ⟨h, mem_univ _⟩, fun h => h.1⟩
    rw [hequal]
    exact ih.prod convex_univ

private theorem topEntry_eq_gradientWithin (normal : SpatialIndex) (order : ℕ)
    (word : Word (order + 1)) (scalar : SpatialPoint → ℝ) (point : SpatialPoint) :
    withinWordPartial normal (order + 1) word scalar point =
      gradientWithin (withinWordPartial normal order (Fin.tail word) scalar)
        (closedUpperHalfSpace normal) point (word 0) := by
  have hword := congrFun (withinWordPartial_cons normal order (word 0) (Fin.tail word) scalar) point
  rw [Fin.cons_self_tail] at hword
  exact hword.trans (gradientWithin_coordinate_apply normal
    (withinWordPartial normal order (Fin.tail word) scalar) point (word 0)).symm

theorem exists_withinJet_holder_closedHalfBall (normal : SpatialIndex) (order : ℕ)
    (scalar : SpatialPoint → ℝ) (center : SpatialPoint)
    (hcenter : center ∈ closedUpperHalfSpace normal)
    (outerRadius : ℝ) (houter : 0 < outerRadius)
    (hscalar : ContDiffWithinAt ℝ (order + 1 : ℕ) scalar (closedUpperHalfSpace normal) center)
    (rowConstant : Word order → ℝ≥0) (exponent : ℝ≥0)
    (hexponent : 0 < exponent) (hexponentOne : exponent ≤ 1)
    (hrowHolder : ∀ word, HolderOnWith (rowConstant word) exponent
      (gradientWithin (withinWordPartial normal order word scalar) (closedUpperHalfSpace normal))
      (closedBall center outerRadius ∩ closedUpperHalfSpace normal)) :
    ∃ radius > (0 : ℝ), radius < outerRadius ∧ ∃ constant : ℝ≥0,
      HolderOnWith constant exponent (withinJetOf normal (order + 1) scalar)
        (closedBall center radius ∩ closedUpperHalfSpace normal) := by
  classical
  let half := closedUpperHalfSpace normal
  have hconvex : Convex ℝ half :=
    (convex_Ici (0 : ℝ)).linear_preimage (EuclideanSpace.proj (𝕜 := ℝ) normal).toLinearMap
  have hlowerRegular := withinJetOf_contDiffWithinAt normal order 1 scalar center hcenter
    (by simpa only [Nat.add_comm] using hscalar)
  obtain ⟨lowerLipschitz, neighborhood, hneighborhood, hlowerLipschitz⟩ :=
    hlowerRegular.exists_lipschitzOnWith hconvex
  obtain ⟨delta, hdelta, hdeltaSubset⟩ := Metric.mem_nhdsWithin_iff.mp hneighborhood
  let radius := min (delta / 2) (min (outerRadius / 2) (1 / 2))
  have hradius : 0 < radius := lt_min (half_pos hdelta) (lt_min (half_pos houter) (by norm_num))
  have hradiusDelta : radius < delta := (min_le_left _ _).trans_lt (half_lt_self hdelta)
  have hradiusOuter : radius < outerRadius :=
    ((min_le_right _ _).trans (min_le_left _ _)).trans_lt (half_lt_self houter)
  have hradiusHalf : radius ≤ 1 / 2 := (min_le_right _ _).trans (min_le_right _ _)
  have hnear (point : SpatialPoint) (hpoint : point ∈ closedBall center radius ∩ half) :
      point ∈ neighborhood :=
    hdeltaSubset ⟨closedBall_subset_ball hradiusDelta hpoint.1, hpoint.2⟩
  have hlarge (point : SpatialPoint) (hpoint : point ∈ closedBall center radius ∩ half) :
      point ∈ closedBall center outerRadius ∩ half :=
    ⟨closedBall_subset_closedBall hradiusOuter.le hpoint.1, hpoint.2⟩
  let bound : ℝ := 1 + lowerLipschitz + ∑ word, (rowConstant word : ℝ)
  have hsum : 0 ≤ ∑ word : Word order, (rowConstant word : ℝ) :=
    Finset.sum_nonneg (fun word _ => (rowConstant word).coe_nonneg)
  have hbound : 0 ≤ bound := by
    dsimp only [bound]
    linarith [lowerLipschitz.coe_nonneg]
  have hlowerBound : (lowerLipschitz : ℝ) ≤ bound := by
    dsimp only [bound]
    linarith
  have hrowBound (word : Word order) : (rowConstant word : ℝ) ≤ bound := by
    have hsingle := Finset.single_le_sum (fun index _ => (rowConstant index).coe_nonneg)
      (Finset.mem_univ word)
    dsimp only [bound]
    linarith [lowerLipschitz.coe_nonneg]
  refine ⟨radius, hradius, hradiusOuter, Real.toNNReal bound, ?_⟩
  apply CompactFlatHessian.holderOnWith_of_real_distance_bound bound hbound
  intro first hfirst second hsecond
  have hdistance : dist first second ≤ 1 := by
    have htriangle := dist_triangle first center second
    have hfirstRadius := mem_closedBall.mp hfirst.1
    have hsecondRadius := mem_closedBall.mp hsecond.1
    rw [dist_comm center second] at htriangle
    linarith
  have hpower : dist first second ≤ dist first second ^ (exponent : ℝ) :=
    Real.self_le_rpow_of_le_one dist_nonneg hdistance (by exact_mod_cast hexponentOne)
  have hpowerNonnegative := Real.rpow_nonneg (dist_nonneg : 0 ≤ dist first second) (exponent : ℝ)
  have hlower : dist (withinJetOf normal order scalar first) (withinJetOf normal order scalar second) ≤
      bound * dist first second ^ (exponent : ℝ) :=
    ((hlowerLipschitz.dist_le_mul first (hnear first hfirst) second (hnear second hsecond)).trans
      (mul_le_mul_of_nonneg_left hpower lowerLipschitz.coe_nonneg)).trans
        (mul_le_mul_of_nonneg_right hlowerBound hpowerNonnegative)
  have htop : dist (fun word : Word (order + 1) => withinWordPartial normal (order + 1) word scalar first)
      (fun word : Word (order + 1) => withinWordPartial normal (order + 1) word scalar second) ≤
        bound * dist first second ^ (exponent : ℝ) := by
    apply (dist_pi_le_iff (mul_nonneg hbound hpowerNonnegative)).mpr
    intro word
    rw [topEntry_eq_gradientWithin normal order word scalar first,
      topEntry_eq_gradientWithin normal order word scalar second]
    exact (PiLp.dist_apply_le _ _ (word 0)).trans
      (((hrowHolder (Fin.tail word)).dist_le (hlarge first hfirst) (hlarge second hsecond)).trans
        (mul_le_mul_of_nonneg_right (hrowBound (Fin.tail word)) hpowerNonnegative))
  change dist (withinJetOf normal order scalar first,
      fun word : Word (order + 1) => withinWordPartial normal (order + 1) word scalar first)
    (withinJetOf normal order scalar second,
      fun word : Word (order + 1) => withinWordPartial normal (order + 1) word scalar second) ≤ _
  rw [Prod.dist_eq]
  exact max_le hlower htop

theorem exists_withinJet_composition_holder_closedHalfBall
    {Target : Type*} [NormedAddCommGroup Target] [NormedSpace ℝ Target]
    (normal : SpatialIndex) (order : ℕ) (scalar : SpatialPoint → ℝ) (center : SpatialPoint)
    (hcenter : center ∈ closedUpperHalfSpace normal)
    (outerRadius : ℝ) (houter : 0 < outerRadius)
    (hscalar : ContDiffWithinAt ℝ (order + 1 : ℕ) scalar (closedUpperHalfSpace normal) center)
    (rowConstant : Word order → ℝ≥0) (exponent : ℝ≥0)
    (hexponent : 0 < exponent) (hexponentOne : exponent ≤ 1)
    (hrowHolder : ∀ word, HolderOnWith (rowConstant word) exponent
      (gradientWithin (withinWordPartial normal order word scalar) (closedUpperHalfSpace normal))
      (closedBall center outerRadius ∩ closedUpperHalfSpace normal))
    (formula : Jet (order + 1) → Target)
    (hformula : ContDiffWithinAt ℝ ∞ formula (jetDomain (order + 1) (closedUpperHalfSpace normal))
      (withinJetOf normal (order + 1) scalar center)) :
    ∃ radius > (0 : ℝ), radius < outerRadius ∧ ∃ constant : ℝ≥0,
      HolderOnWith constant exponent (formula ∘ withinJetOf normal (order + 1) scalar)
        (closedBall center radius ∩ closedUpperHalfSpace normal) := by
  let half := closedUpperHalfSpace normal
  obtain ⟨jetRadius, hjetRadius, hjetOuter, jetConstant, hjetHolder⟩ :=
    exists_withinJet_holder_closedHalfBall normal order scalar center hcenter outerRadius houter
      hscalar rowConstant exponent hexponent hexponentOne hrowHolder
  obtain ⟨formulaLipschitz, neighborhood, hneighborhood, hformulaLipschitz⟩ :=
    (hformula.of_le (by simp : (1 : ℕ∞ω) ≤ ∞)).exists_lipschitzOnWith
      (convex_halfJetDomain normal (order + 1))
  have hjetContinuous : ContinuousWithinAt (withinJetOf normal (order + 1) scalar) half center :=
    (withinJetOf_contDiffWithinAt normal (order + 1) 0 scalar center hcenter
      (by simpa only [Nat.zero_add] using hscalar)).continuousWithinAt
  have hmaps : MapsTo (withinJetOf normal (order + 1) scalar) half
      (jetDomain (order + 1) half) := by
    intro point hpoint
    simpa only [jetDomain, mem_preimage, basePoint_withinJetOf] using hpoint
  obtain ⟨delta, hdelta, hdeltaSubset⟩ := Metric.mem_nhdsWithin_iff.mp
    ((hjetContinuous.tendsto_nhdsWithin hmaps) hneighborhood)
  let radius := min (jetRadius / 2) (delta / 2)
  have hradius : 0 < radius := lt_min (half_pos hjetRadius) (half_pos hdelta)
  have hradiusJet : radius < jetRadius := (min_le_left _ _).trans_lt (half_lt_self hjetRadius)
  have hradiusDelta : radius < delta := (min_le_right _ _).trans_lt (half_lt_self hdelta)
  have hclosedJet (point : SpatialPoint) (hpoint : point ∈ closedBall center radius ∩ half) :
      point ∈ closedBall center jetRadius ∩ half :=
    ⟨closedBall_subset_closedBall hradiusJet.le hpoint.1, hpoint.2⟩
  have hmap (point : SpatialPoint) (hpoint : point ∈ closedBall center radius ∩ half) :
      withinJetOf normal (order + 1) scalar point ∈ neighborhood :=
    hdeltaSubset ⟨closedBall_subset_ball hradiusDelta hpoint.1, hpoint.2⟩
  have hconstant : 0 ≤ (formulaLipschitz : ℝ) * jetConstant :=
    mul_nonneg formulaLipschitz.coe_nonneg jetConstant.coe_nonneg
  refine ⟨radius, hradius, hradiusJet.trans hjetOuter,
    Real.toNNReal ((formulaLipschitz : ℝ) * jetConstant), ?_⟩
  apply CompactFlatHessian.holderOnWith_of_real_distance_bound _ hconstant
  intro first hfirst second hsecond
  exact ((hformulaLipschitz.dist_le_mul _ (hmap first hfirst) _ (hmap second hsecond)).trans
    (mul_le_mul_of_nonneg_left (hjetHolder.dist_le (hclosedJet first hfirst) (hclosedJet second hsecond))
      formulaLipschitz.coe_nonneg)).trans_eq (by simp only [Function.comp_apply, mul_assoc])

end

end JSPPenrose.FiniteJetCalculus
