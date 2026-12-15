module

public import JSPPenrose.NonlinearEvansLocalization
public import EllipticPdes.Sobolev.GraphLattice

/-!
Arbitrary-level truncations of a local W12 graph on a finite-measure
set. A compact cutoff of the truncation is an actual H01 test.
-/

@[expose] public section

set_option backward.isDefEq.respectTransparency false

namespace JSPPenrose.NonlinearEvans

noncomputable section

open Filter MeasureTheory Set
open scoped Topology RealInnerProductSpace
open EllipticPdes.Sobolev EllipticPdes.Regularity

variable {dimension : ℕ} {region : Set (EuclideanSpace ℝ (Fin dimension))}

private theorem general_gradient_ae (graph : H1amb region) :
    (EllipticPdes.H1Graph.gradL ((EllipticPdes.H1Graph.h1Equiv region).symm graph) :
      EuclideanSpace ℝ (Fin dimension) → EuclideanSpace ℝ (Fin dimension))
      =ᵐ[volume.restrict region]
        fun point => WithLp.toLp 2 (fun index => graph index.succ point) := by
  change (EllipticPdes.H1Graph.piLpLpₗ (volume.restrict region)
    (WithLp.toLp 2 (fun index => graph index.succ)) :
      EuclideanSpace ℝ (Fin dimension) → EuclideanSpace ℝ (Fin dimension)) =ᵐ[volume.restrict region] _
  exact EllipticPdes.H1Graph.coeFn_piLpLpₗ _ _

theorem exists_local_positive_part
    (hregion : IsOpen region) [IsFiniteMeasure (volume.restrict region)]
    (graph : H1amb region) (hgraph : graph ∈ W12 region) (level : ℝ) :
    ∃ truncated : H1amb region, truncated ∈ W12 region ∧
      (truncated 0 : EuclideanSpace ℝ (Fin dimension) → ℝ) =ᵐ[volume.restrict region]
        (fun point => max (graph 0 point - level) 0) ∧
      ∀ index : Fin dimension, (truncated index.succ : EuclideanSpace ℝ (Fin dimension) → ℝ)
        =ᵐ[volume.restrict region]
          (fun point => if level < graph 0 point then graph index.succ point else 0) := by
  classical
  let original := (EllipticPdes.H1Graph.h1Equiv region).symm graph
  have horiginal : original ∈ EllipticPdes.H1Graph.W12 volume region := by
    apply (EllipticPdes.H1Graph.h1Equiv_mem_W12_iff original).mp
    simpa only [original, LinearIsometryEquiv.apply_symm_apply] using hgraph
  let value : EuclideanSpace ℝ (Fin dimension) → ℝ := fun point =>
    max (EllipticPdes.H1Graph.fnL original point - level) 0
  let vector : EuclideanSpace ℝ (Fin dimension) → EuclideanSpace ℝ (Fin dimension) := fun point =>
    if level < EllipticPdes.H1Graph.fnL original point then EllipticPdes.H1Graph.gradL original point else 0
  have hvalue : MemLp value 2 (volume.restrict region) :=
    ((Lp.memLp (EllipticPdes.H1Graph.fnL original)).sub (memLp_const level)).pos_part
  have hvector : MemLp vector 2 (volume.restrict region) :=
    EllipticPdes.memLp_ite_lt_vec (Lp.memLp (EllipticPdes.H1Graph.fnL original))
      (Lp.memLp (EllipticPdes.H1Graph.gradL original)) level
  let truncatedGeneral := EllipticPdes.H1Graph.mk (hvalue.toLp value) (hvector.toLp vector)
  have htruncatedGeneral : truncatedGeneral ∈ EllipticPdes.H1Graph.W12 volume region := by
    apply (EllipticPdes.H1Graph.mem_W12_iff_hasWeakFDerivOn hregion truncatedGeneral).mpr
    have hweak := ((EllipticPdes.H1Graph.mem_W12_iff_hasWeakFDerivOn hregion original).mp
      horiginal).sub_const level |>.posPart
    refine hweak.congr_ae hvalue.coeFn_toLp.symm ?_
    filter_upwards [hvector.coeFn_toLp] with point hpoint
    change (if 0 < EllipticPdes.H1Graph.fnL original point - level then
      innerSL ℝ (EllipticPdes.H1Graph.gradL original point) else 0) =
        innerSL ℝ (hvector.toLp vector point)
    rw [hpoint]
    dsimp only [vector]
    by_cases habove : level < EllipticPdes.H1Graph.fnL original point
    · simp only [sub_pos, habove, ↓reduceIte]
    · simp only [sub_pos, habove, ↓reduceIte, map_zero]
  let truncated := EllipticPdes.H1Graph.h1Equiv region truncatedGeneral
  have htruncated : truncated ∈ W12 region :=
    (EllipticPdes.H1Graph.h1Equiv_mem_W12_iff truncatedGeneral).mpr htruncatedGeneral
  refine ⟨truncated, htruncated, ?_, ?_⟩
  · change (hvalue.toLp value : EuclideanSpace ℝ (Fin dimension) → ℝ) =ᵐ[volume.restrict region] _
    exact hvalue.coeFn_toLp
  · intro index
    have hprojection := (EuclideanSpace.proj (𝕜 := ℝ) index :
      EuclideanSpace ℝ (Fin dimension) →L[ℝ] ℝ).coeFn_compLp
      (p := 2) (EllipticPdes.H1Graph.gradL truncatedGeneral)
    filter_upwards [hprojection, hvector.coeFn_toLp, general_gradient_ae graph]
      with point hproject hvectorAt horiginalAt
    change ((EuclideanSpace.proj (𝕜 := ℝ) index :
      EuclideanSpace ℝ (Fin dimension) →L[ℝ] ℝ).compLp
        (EllipticPdes.H1Graph.gradL truncatedGeneral)) point = _
    rw [hproject]
    change hvector.toLp vector point index = _
    rw [hvectorAt]
    dsimp only [vector]
    change (if level < graph 0 point then
      EllipticPdes.H1Graph.gradL original point else 0) index = _
    rw [horiginalAt]
    split_ifs <;> rfl

theorem exists_cutoff_positive_part_test
    (hregion : IsOpen region) [IsFiniteMeasure (volume.restrict region)]
    (graph : H1amb region) (hgraph : graph ∈ W12 region) (level : ℝ)
    {cutoff : EuclideanSpace ℝ (Fin dimension) → ℝ} (hcutoff : IsTestFn region cutoff) :
    ∃ test : H01 region,
      ((test : H1amb region) 0 : EuclideanSpace ℝ (Fin dimension) → ℝ) =ᵐ[volume.restrict region]
      (fun point => cutoff point ^ 2 * max (graph 0 point - level) 0) ∧
      ∀ index, ((test : H1amb region) index.succ : EuclideanSpace ℝ (Fin dimension) → ℝ)
        =ᵐ[volume.restrict region] (fun point =>
          cutoff point ^ 2 * (if level < graph 0 point then graph index.succ point else 0) +
            2 * cutoff point * partialD index cutoff point * max (graph 0 point - level) 0) := by
  obtain ⟨truncated, htruncated, hvalue, hgradient⟩ := exists_local_positive_part hregion graph hgraph level
  let test : H01 region := ⟨cutoffMul (isTestFn_mul hcutoff hcutoff) truncated,
    cutoffMul_mem_H01_of_mem_W12 hregion (isTestFn_mul hcutoff hcutoff) htruncated⟩
  refine ⟨test, ?_, ?_⟩
  · filter_upwards [cutoffMul_zero_ae (isTestFn_mul hcutoff hcutoff) truncated, hvalue]
      with point htest htruncated
    change cutoffMul (isTestFn_mul hcutoff hcutoff) truncated 0 point = _
    rw [htest, htruncated]
    ring
  · intro index
    filter_upwards [cutoffMul_succ_ae (isTestFn_mul hcutoff hcutoff) truncated index,
      hvalue, hgradient index] with point htest htruncated hpartial
    change cutoffMul (isTestFn_mul hcutoff hcutoff) truncated index.succ point = _
    rw [htest, htruncated, hpartial,
      partialD_mul hcutoff.differentiable hcutoff.differentiable]
    ring

end

end JSPPenrose.NonlinearEvans
