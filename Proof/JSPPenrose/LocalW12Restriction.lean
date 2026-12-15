module

public import JSPPenrose.LocalW12Compactness

/-!
Restriction preserves the complete weak-gradient graph. Every component
is restricted through the existing extension and restriction operators.
-/

@[expose] public section

set_option backward.isDefEq.respectTransparency false

namespace JSPPenrose.NonlinearEvans

noncomputable section

open Filter MeasureTheory Set
open scoped Topology RealInnerProductSpace
open EllipticPdes.Sobolev EllipticPdes.Regularity EllipticPdes.Embedding

variable {dimension : ℕ} {domain region : Set (EuclideanSpace ℝ (Fin dimension))}

def localGraphRestriction (hdomain : MeasurableSet domain)
    (region : Set (EuclideanSpace ℝ (Fin dimension))) : H1amb domain →L[ℝ] H1amb region :=
  (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin (dimension + 1) => L2D region)).symm.toContinuousLinearMap.comp
    (ContinuousLinearMap.pi fun index =>
      (restrictL2 (Ω := region)).comp ((extendL2 hdomain).toContinuousLinearMap.comp
        (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin (dimension + 1) => L2D domain) index)))

theorem localGraphRestriction_ae (hdomain : MeasurableSet domain)
    (hregion : MeasurableSet region) (hsubset : region ⊆ domain)
    (graph : H1amb domain) (index : Fin (dimension + 1)) :
    (localGraphRestriction hdomain region graph index : EuclideanSpace ℝ (Fin dimension) → ℝ)
      =ᵐ[volume.restrict region] (graph index : EuclideanSpace ℝ (Fin dimension) → ℝ) :=
  coeFn_restrictL2_extendL2_of_subset hdomain hregion hsubset (graph index)

theorem localGraphRestriction_mem_W12 (hdomain : MeasurableSet domain)
    (hregion : MeasurableSet region) (hsubset : region ⊆ domain)
    (graph : H1amb domain) (hgraph : graph ∈ W12 domain) :
    localGraphRestriction hdomain region graph ∈ W12 region := by
  let restricted := localGraphRestriction hdomain region graph
  have hweak : HasWeakGradOn region (restricted 0) (fun index => restricted index.succ) :=
    ((EllipticPdes.Extension.hasWeakGradOn_of_mem_W12 hgraph).mono hsubset).congr_ae
      (localGraphRestriction_ae hdomain hregion hsubset graph 0).symm
      (fun index => (localGraphRestriction_ae hdomain hregion hsubset graph index.succ).symm)
  have hnew := EllipticPdes.Extension.mem_W12_of_hasWeakGradOn
    (Lp.memLp (restricted 0)) (fun index => Lp.memLp (restricted index.succ)) hweak
  have hequal : (WithLp.toLp 2 (Fin.cons ((Lp.memLp (restricted 0)).toLp (restricted 0))
      (fun index => (Lp.memLp (restricted index.succ)).toLp (restricted index.succ))) :
        H1amb region) = restricted := by
    apply PiLp.ext
    intro index
    refine Fin.cases ?_ (fun direction => ?_) index
    · exact Lp.toLp_coeFn (restricted 0) (Lp.memLp _)
    · exact Lp.toLp_coeFn (restricted direction.succ) (Lp.memLp _)
  rwa [hequal] at hnew

theorem localGraphRestriction_value (hdomain : MeasurableSet domain)
    (region : Set (EuclideanSpace ℝ (Fin dimension))) (graph : W12 domain) :
    localGraphRestriction hdomain region (graph : H1amb domain) 0 =
      localValueRestriction hdomain region graph := rfl

end

end JSPPenrose.NonlinearEvans
