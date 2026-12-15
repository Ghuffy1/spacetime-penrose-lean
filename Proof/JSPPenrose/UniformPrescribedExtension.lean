module

public import JSPPenrose.UniformCoordinatePrescribedLip
public import JSPPenrose.ReflectedCoefficientExtension

/-! The same compact projection extends every bounded prescribed field with its common modulus. -/

@[expose] public section

namespace JSPPenrose.NeumannReflection

noncomputable section

open Metric Set
open scoped Topology

theorem exists_uniform_prescribed_halfBall_extension
    (normal : SpatialIndex) (base : SpatialPoint) (hbase : base normal = 0)
    (radius : ℝ) (hradius : 0 ≤ radius) (valueBound lipschitzBound : ℝ)
    (hlipschitzBound : 0 ≤ lipschitzBound) (scalar : SpatialPoint → ℝ)
    (hlipschitz : LipschitzOnWith (NNReal.mk lipschitzBound hlipschitzBound) scalar
      (closedBall base radius ∩ closedUpperHalfSpace normal))
    (hvalue : ∀ point ∈ closedBall base radius ∩ closedUpperHalfSpace normal,
      |scalar point| ≤ valueBound) :
    ∃ extension : SpatialPoint → ℝ, Continuous extension ∧
      EqOn extension scalar (closedBall base radius ∩ closedUpperHalfSpace normal) ∧
      (∀ point, |extension point| ≤ valueBound) ∧
      ∀ first second, |extension first - extension second| ≤ lipschitzBound * ‖first - second‖ := by
  let projection := upperHalfBallProjection normal base radius hradius
  let extension := scalar ∘ projection
  have hprojection : ∀ point, projection point ∈
      closedBall base radius ∩ closedUpperHalfSpace normal :=
    upperHalfBallProjection_mem normal base hbase radius hradius
  have hglobal : LipschitzWith (NNReal.mk lipschitzBound hlipschitzBound) extension := by
    have h := hlipschitz.comp
      ((upperHalfBallProjection_lipschitzWith normal base radius hradius).lipschitzOnWith (s := univ))
      (fun point _ => hprojection point)
    simpa only [mul_one, extension, projection, Function.comp_def] using lipschitzOnWith_univ.mp h
  refine ⟨extension, hglobal.continuous, ?_, fun point => hvalue _ (hprojection point), ?_⟩
  · intro point hpoint
    change scalar (projection point) = scalar point
    unfold projection
    rw [upperHalfBallProjection_eq_self normal base radius hradius hpoint]
  · intro first second
    simpa only [dist_eq_norm, Real.norm_eq_abs, NNReal.coe_mk] using hglobal.dist_le_mul first second

end

end JSPPenrose.NeumannReflection
