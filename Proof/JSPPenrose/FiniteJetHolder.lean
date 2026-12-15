module

public import JSPPenrose.FiniteJetCalculus
public import JSPPenrose.UniformPrincipalSourceHolder
public import Mathlib.Analysis.Calculus.ContDiff.RCLike

/-!
Holder bounds for the gradients of fixed-order word derivatives control
the next full jet on a smaller closed ball. Smooth functions of that jet
inherit the same exponent by local Lipschitz composition.
-/

@[expose] public section

set_option backward.isDefEq.respectTransparency false

namespace JSPPenrose.FiniteJetCalculus

noncomputable section

open Filter Metric Set
open scoped BigOperators ContDiff NNReal Topology RealInnerProductSpace
open EllipticPdes.Sobolev EllipticPdes.Regularity

private theorem topEntry_eq_gradient (order : ℕ) (word : Word (order + 1))
    (scalar : SpatialPoint → ℝ) (point : SpatialPoint) :
    wordPartial (order + 1) word scalar point =
      gradient (wordPartial order (Fin.tail word) scalar) point (word 0) := by
  have hword := congrFun (wordPartial_cons order (word 0) (Fin.tail word) scalar) point
  rw [Fin.cons_self_tail] at hword
  have hgradient := EllipticPdes.inner_gradient_right
    (wordPartial order (Fin.tail word) scalar) point (EuclideanSpace.single (word 0) 1)
  exact hword.trans (by
    simpa only [EuclideanSpace.inner_single_left, map_one, one_mul, partialD] using hgradient.symm)

theorem exists_jet_holder_closedBall (order : ℕ)
    (scalar : SpatialPoint → ℝ) (center : SpatialPoint)
    (outerRadius : ℝ) (houter : 0 < outerRadius)
    (region : Set SpatialPoint) (hregion : IsOpen region) (hcenter : center ∈ region)
    (hscalar : ContDiffOn ℝ (order + 1 : ℕ) scalar region)
    (rowConstant : Word order → ℝ≥0) (exponent : ℝ≥0)
    (hexponent : 0 < exponent) (hexponentOne : exponent ≤ 1)
    (hrowHolder : ∀ word, HolderOnWith (rowConstant word) exponent
      (gradient (wordPartial order word scalar)) region) :
    ∃ radius > (0 : ℝ), radius < outerRadius ∧ closedBall center radius ⊆ region ∧
      ∃ constant : ℝ≥0, HolderOnWith constant exponent
        (jetOf (order + 1) scalar) (closedBall center radius) := by
  classical
  have hscalarAt : ContDiffAt ℝ (1 + order : ℕ) scalar center := by
    simpa only [Nat.add_comm] using hscalar.contDiffAt (hregion.mem_nhds hcenter)
  obtain ⟨lowerLipschitz, neighborhood, hneighborhood, hlowerLipschitz⟩ :=
    (jetOf_contDiffAt order 1 scalar center hscalarAt).exists_lipschitzOnWith
  obtain ⟨delta, hdelta, hdeltaSubset⟩ := Metric.mem_nhds_iff.mp
    (inter_mem (hregion.mem_nhds hcenter) hneighborhood)
  let radius := min (delta / 2) (min (outerRadius / 2) (1 / 2))
  have hradius : 0 < radius := lt_min (half_pos hdelta) (lt_min (half_pos houter) (by norm_num))
  have hradiusDelta : radius < delta := (min_le_left _ _).trans_lt (half_lt_self hdelta)
  have hradiusOuter : radius < outerRadius :=
    ((min_le_right _ _).trans (min_le_left _ _)).trans_lt (half_lt_self houter)
  have hradiusHalf : radius ≤ 1 / 2 := (min_le_right _ _).trans (min_le_right _ _)
  have hnear (point : SpatialPoint) (hpoint : point ∈ closedBall center radius) :=
    hdeltaSubset (closedBall_subset_ball hradiusDelta hpoint)
  have hclosed : closedBall center radius ⊆ region := fun point hp => (hnear point hp).1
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
  refine ⟨radius, hradius, hradiusOuter, hclosed, Real.toNNReal bound, ?_⟩
  apply CompactFlatHessian.holderOnWith_of_real_distance_bound bound hbound
  intro first hfirst second hsecond
  have hdistance : dist first second ≤ 1 := by
    have htriangle := dist_triangle first center second
    have hfirstRadius := mem_closedBall.mp hfirst
    have hsecondRadius := mem_closedBall.mp hsecond
    rw [dist_comm center second] at htriangle
    linarith
  have hpower : dist first second ≤ dist first second ^ (exponent : ℝ) :=
    Real.self_le_rpow_of_le_one dist_nonneg hdistance (by exact_mod_cast hexponentOne)
  have hpowerNonnegative := Real.rpow_nonneg (dist_nonneg : 0 ≤ dist first second) (exponent : ℝ)
  have hlower : dist (jetOf order scalar first) (jetOf order scalar second) ≤
      bound * dist first second ^ (exponent : ℝ) :=
    ((hlowerLipschitz.dist_le_mul first (hnear first hfirst).2
      second (hnear second hsecond).2).trans
        (mul_le_mul_of_nonneg_left hpower lowerLipschitz.coe_nonneg)).trans
          (mul_le_mul_of_nonneg_right hlowerBound hpowerNonnegative)
  have htop : dist (fun word : Word (order + 1) => wordPartial (order + 1) word scalar first)
      (fun word : Word (order + 1) => wordPartial (order + 1) word scalar second) ≤
        bound * dist first second ^ (exponent : ℝ) := by
    apply (dist_pi_le_iff (mul_nonneg hbound hpowerNonnegative)).mpr
    intro word
    rw [topEntry_eq_gradient order word scalar first, topEntry_eq_gradient order word scalar second]
    exact (PiLp.dist_apply_le _ _ (word 0)).trans
      (((hrowHolder (Fin.tail word)).dist_le (hclosed hfirst) (hclosed hsecond)).trans
        (mul_le_mul_of_nonneg_right (hrowBound (Fin.tail word)) hpowerNonnegative))
  change dist (jetOf order scalar first,
      fun word : Word (order + 1) => wordPartial (order + 1) word scalar first)
    (jetOf order scalar second,
      fun word : Word (order + 1) => wordPartial (order + 1) word scalar second) ≤ _
  rw [Prod.dist_eq]
  exact max_le hlower htop

theorem exists_smooth_jet_composition_holder_closedBall
    {Target : Type*} [NormedAddCommGroup Target] [NormedSpace ℝ Target]
    (order : ℕ) (scalar : SpatialPoint → ℝ) (center : SpatialPoint)
    (outerRadius : ℝ) (houter : 0 < outerRadius)
    (region : Set SpatialPoint) (hregion : IsOpen region) (hcenter : center ∈ region)
    (hscalar : ContDiffOn ℝ (order + 1 : ℕ) scalar region)
    (rowConstant : Word order → ℝ≥0) (exponent : ℝ≥0)
    (hexponent : 0 < exponent) (hexponentOne : exponent ≤ 1)
    (hrowHolder : ∀ word, HolderOnWith (rowConstant word) exponent
      (gradient (wordPartial order word scalar)) region)
    (formula : Jet (order + 1) → Target)
    (hformula : ContDiffOn ℝ ∞ formula (jetDomain (order + 1) region)) :
    ∃ radius > (0 : ℝ), radius < outerRadius ∧ closedBall center radius ⊆ region ∧
      ∃ constant : ℝ≥0, HolderOnWith constant exponent
        (formula ∘ jetOf (order + 1) scalar) (closedBall center radius) := by
  obtain ⟨jetRadius, hjetRadius, hjetOuter, hjetClosed, jetConstant, hjetHolder⟩ :=
    exists_jet_holder_closedBall order scalar center outerRadius houter region hregion hcenter
      hscalar rowConstant exponent hexponent hexponentOne hrowHolder
  have hjetCenter : jetOf (order + 1) scalar center ∈ jetDomain (order + 1) region := by
    simpa only [jetDomain, Set.mem_preimage, basePoint_jetOf] using hcenter
  have hformulaAt := hformula.contDiffAt
    ((jetDomain_isOpen (order + 1) hregion).mem_nhds hjetCenter)
  obtain ⟨formulaLipschitz, neighborhood, hneighborhood, hformulaLipschitz⟩ :=
    (hformulaAt.of_le (by simp : (1 : ℕ∞ω) ≤ ∞)).exists_lipschitzOnWith
  have hjetContinuous : ContinuousAt (jetOf (order + 1) scalar) center :=
    (jetOf_contDiffAt (order + 1) 0 scalar center
      (by simpa only [Nat.zero_add] using hscalar.contDiffAt (hregion.mem_nhds hcenter))).continuousAt
  obtain ⟨delta, hdelta, hdeltaSubset⟩ := Metric.mem_nhds_iff.mp
    (hjetContinuous.preimage_mem_nhds hneighborhood)
  let radius := min (jetRadius / 2) (delta / 2)
  have hradius : 0 < radius := lt_min (half_pos hjetRadius) (half_pos hdelta)
  have hradiusJet : radius < jetRadius := (min_le_left _ _).trans_lt (half_lt_self hjetRadius)
  have hradiusDelta : radius < delta := (min_le_right _ _).trans_lt (half_lt_self hdelta)
  have hclosedJet : closedBall center radius ⊆ closedBall center jetRadius :=
    closedBall_subset_closedBall hradiusJet.le
  have hmap (point : SpatialPoint) (hp : point ∈ closedBall center radius) :
      jetOf (order + 1) scalar point ∈ neighborhood :=
    hdeltaSubset (closedBall_subset_ball hradiusDelta hp)
  have hconstant : 0 ≤ (formulaLipschitz : ℝ) * jetConstant :=
    mul_nonneg formulaLipschitz.coe_nonneg jetConstant.coe_nonneg
  refine ⟨radius, hradius, hradiusJet.trans hjetOuter, hclosedJet.trans hjetClosed,
    Real.toNNReal ((formulaLipschitz : ℝ) * jetConstant), ?_⟩
  apply CompactFlatHessian.holderOnWith_of_real_distance_bound _ hconstant
  intro first hfirst second hsecond
  exact ((hformulaLipschitz.dist_le_mul _ (hmap first hfirst) _ (hmap second hsecond)).trans
    (mul_le_mul_of_nonneg_left (hjetHolder.dist_le (hclosedJet hfirst) (hclosedJet hsecond))
      formulaLipschitz.coe_nonneg)).trans_eq (by simp only [Function.comp_apply, mul_assoc])

end

end JSPPenrose.FiniteJetCalculus
