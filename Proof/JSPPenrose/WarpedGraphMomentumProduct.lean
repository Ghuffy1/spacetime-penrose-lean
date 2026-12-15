module

public import JSPPenrose.WarpedGraphTraceReversal
public import Mathlib.Analysis.Calculus.FDeriv.Mul

/-!
Scalar multiplication of an actual symmetric tensor gives the two terms
in its momentum covector. This is the product rule needed to pass from
the unnormalized warped tensor to the auxiliary tensor k.
-/

@[expose] public section

namespace JSPPenrose.WarpedGraph

noncomputable section

open Matrix
open scoped BigOperators ContDiff Matrix.Norms.Elementwise

theorem tensorDivergence_scalar_mul
    (base tensor : TensorField) (scalar : SpatialPoint → ℝ) {point : SpatialPoint}
    (htensor : DifferentiableAt ℝ tensor point) (hscalar : DifferentiableAt ℝ scalar point)
    (index : SpatialIndex) :
    tensorDivergence base (fun other => scalar other • tensor other) point index =
      scalar point * tensorDivergence base tensor point index +
        ∑ first, ∑ second, (base point)⁻¹ first second *
          partialDerivative first scalar point * tensor point second index := by
  have hpartial (direction row column : SpatialIndex) :
      partialDerivative direction (fun other => scalar other * tensor other row column) point =
        partialDerivative direction scalar point * tensor point row column +
          scalar point * partialDerivative direction (fun other => tensor other row column) point :=
    partialDerivative_mul hscalar
      ((tensorEntryMap row column).differentiableAt.comp point htensor) direction
  unfold tensorDivergence
  simp only [Matrix.smul_apply, smul_eq_mul, hpartial]
  have hfirst (first second : SpatialIndex) :
      (∑ output, coordinateChristoffel base point output first second *
        (scalar point * tensor point output index)) =
      scalar point * ∑ output, coordinateChristoffel base point output first second *
        tensor point output index := by
    simp only [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro output _
    ring
  have hsecond (first second : SpatialIndex) :
      (∑ output, coordinateChristoffel base point output first index *
        (scalar point * tensor point second output)) =
      scalar point * ∑ output, coordinateChristoffel base point output first index *
        tensor point second output := by
    simp only [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro output _
    ring
  simp_rw [hfirst, hsecond]
  conv_rhs => rw [Finset.mul_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro first _
  conv_rhs => rw [Finset.mul_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro second _
  ring

theorem momentumDensity_scalar_mul
    (base tensor : TensorField) (scalar : SpatialPoint → ℝ) {point : SpatialPoint}
    (hbase : ContDiffAt ℝ 1 base point) (htensor : ContDiffAt ℝ 1 tensor point)
    (hpositive : (base point).PosDef) (hscalar : DifferentiableAt ℝ scalar point)
    (index : SpatialIndex) :
    momentumDensity base (fun other => scalar other • tensor other) point index =
      scalar point * momentumDensity base tensor point index +
        (∑ first, ∑ second, (base point)⁻¹ first second *
          partialDerivative first scalar point * tensor point second index) -
        partialDerivative index scalar point * tensorTrace base tensor point := by
  have htrace : tensorTrace base (fun other => scalar other • tensor other) =
      (fun other => scalar other * tensorTrace base tensor other) := by
    funext other
    simp only [tensorTrace, Matrix.smul_apply, smul_eq_mul, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro first _
    apply Finset.sum_congr rfl
    intro second _
    ring
  have hinverse := contDiffAt_tensor_inverse_order 1 hbase hpositive.det_pos.ne'
  have htraceRegular : ContDiffAt ℝ 1 (tensorTrace base tensor) point := by
    unfold tensorTrace
    apply ContDiffAt.sum
    intro first _
    apply ContDiffAt.sum
    intro second _
    exact ((tensorEntryMap first second).contDiff.contDiffAt.comp point hinverse).mul
      ((tensorEntryMap first second).contDiff.contDiffAt.comp point htensor)
  unfold momentumDensity
  rw [tensorDivergence_scalar_mul base tensor scalar (htensor.differentiableAt one_ne_zero) hscalar,
    htrace, partialDerivative_mul hscalar (htraceRegular.differentiableAt one_ne_zero)]
  ring

end

end JSPPenrose.WarpedGraph
