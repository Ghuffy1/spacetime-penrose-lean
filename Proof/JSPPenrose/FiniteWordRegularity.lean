module

public import JSPPenrose.FiniteJetCalculus
public import EllipticPdes.Embedding.WeakGradient

/-!
Classical regularity of all words of one fixed length reconstructs the
corresponding regularity of the original scalar on an open region.
The word order is preserved throughout the descent.
-/

@[expose] public section

set_option backward.isDefEq.respectTransparency false

namespace JSPPenrose.FiniteJetCalculus

noncomputable section

open Set
open scoped ContDiff Topology
open EllipticPdes.Sobolev EllipticPdes.Regularity EllipticPdes.Embedding

private theorem scalar_succ_of_partials (regularity : ℕ)
    (scalar : SpatialPoint → ℝ) (region : Set SpatialPoint) (hregion : IsOpen region)
    (hscalar : ContDiffOn ℝ 1 scalar region)
    (hpartials : ∀ direction : SpatialIndex, ContDiffOn ℝ regularity (partialD direction scalar) region) :
    ContDiffOn ℝ (regularity + 1 : ℕ) scalar region := by
  have hderivative (point : SpatialPoint) : fderiv ℝ scalar point =
      gradCLM (fun direction => partialD direction scalar) point := by
    apply ContinuousLinearMap.coe_injective
    apply (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis.ext
    intro direction
    simp only [OrthonormalBasis.coe_toBasis,EuclideanSpace.basisFun_apply]
    change fderiv ℝ scalar point (EuclideanSpace.single direction 1) =
      gradCLM (fun direction => partialD direction scalar) point (EuclideanSpace.single direction 1)
    simp only [gradCLM_apply_single, partialD]
  rw [Nat.cast_add, Nat.cast_one, contDiffOn_succ_iff_fderiv_of_isOpen hregion]
  refine ⟨hscalar.differentiableOn one_ne_zero, by simp, ?_⟩
  apply (contDiffOn_gradCLM hpartials).congr
  intro point _
  exact hderivative point

theorem contDiffOn_of_wordPartials (order regularity : ℕ)
    (scalar : SpatialPoint → ℝ) (region : Set SpatialPoint) (hregion : IsOpen region)
    (hscalar : ContDiffOn ℝ order scalar region)
    (hwords : ∀ word : Word order,
      ContDiffOn ℝ regularity (wordPartial order word scalar) region) :
    ContDiffOn ℝ (regularity + order : ℕ) scalar region := by
  induction order generalizing regularity with
  | zero =>
    simpa only [Nat.add_zero, wordPartial_zero] using hwords (Fin.elim0)
  | succ order ih =>
    have hlower : ContDiffOn ℝ order scalar region :=
      hscalar.of_le (by exact_mod_cast Nat.le_succ order)
    have htailC1 (word : Word order) : ContDiffOn ℝ 1 (wordPartial order word scalar) region := by
      intro point hpoint
      have hpointScalar : ContDiffAt ℝ (1 + order : ℕ) scalar point := by
        simpa only [Nat.add_comm] using hscalar.contDiffAt (hregion.mem_nhds hpoint)
      exact (wordPartial_contDiffAt order 1 word scalar point hpointScalar).contDiffWithinAt
    have htailRegularity (word : Word order) :
        ContDiffOn ℝ (regularity + 1 : ℕ) (wordPartial order word scalar) region := by
      apply scalar_succ_of_partials regularity (wordPartial order word scalar) region hregion
        (htailC1 word)
      intro direction
      simpa only [wordPartial_cons] using hwords (Fin.cons direction word)
    have hresult := ih (regularity + 1) hlower htailRegularity
    simpa only [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using hresult

end

end JSPPenrose.FiniteJetCalculus
