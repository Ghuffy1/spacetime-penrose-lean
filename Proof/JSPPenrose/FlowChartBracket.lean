import JSPPenrose.FlowChartFrame

/-! The commutator of an arbitrary smooth spatial field with a constant chart field. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
namespace JSPPenrose.FixedProfileJet.ExhaustionData
open Bundle Manifold MeasureTheory Filter Set Metric
open scoped Topology ContDiff Manifold ENNReal NNReal

namespace Robinson.SmoothFlow

universe u
variable {M : Type u} [TopologicalSpace M]
  [ChartedSpace (EuclideanHalfSpace 3) M] [IsManifold (𝓡∂ 3) ∞ M]


open SmoothInitialData FiberBundle
open scoped RealInnerProductSpace Matrix.Norms.Elementwise

variable (c : SmoothCoordinateChart M) (g : SmoothInitialData M)
  {V : SpatialVectorField M} {y : SpatialPoint} {p : M}

def rep (V : SpatialVectorField M) (w : SpatialPoint) :
    TangentSpace 𝓘(ℝ, SpatialPoint) w := c.vectorInCoordinates V w

lemma rep_reg (h : Regular V) (hy : y ∈ c.chart.target) :
    ContMDiffAt 𝓘(ℝ, SpatialPoint) 𝓘(ℝ, SpatialPoint).tangent ∞
      (fun z => TotalSpace.mk' SpatialPoint (E := TangentSpace 𝓘(ℝ, SpatialPoint)) z (rep c V z)) y :=
  contMDiffAt_vectorSpace_iff_contDiffAt.mpr (coord_smooth c h hy)

lemma pull_rep (V : SpatialVectorField M) (hp : p ∈ c.chart.source) :
    VectorField.mpullback (𝓡∂ 3) 𝓘(ℝ, SpatialPoint) c.chart (rep c V) =ᶠ[𝓝 p] V := by
  filter_upwards [c.chart.open_source.mem_nhds hp] with x hx
  change (mfderiv (𝓡∂ 3) 𝓘(ℝ, SpatialPoint) c.chart x).inverse
    (c.vectorInCoordinates V (c.chart x)) = _
  apply (c.chartDifferential_isInvertible hx).inverse_apply_eq.mpr
  unfold SmoothCoordinateChart.vectorInCoordinates
  rw [c.chart.left_inv hx]

lemma rep_bracket (V : SpatialVectorField M) (v : SpatialPoint) (y : SpatialPoint) :
    VectorField.mlieBracket 𝓘(ℝ, SpatialPoint) (rep c V) (constantSpatialVector v) y =
      -(fderiv ℝ (c.vectorInCoordinates V) y v) := by
  rw [← VectorField.mlieBracketWithin_univ, VectorField.mlieBracketWithin_eq_lieBracketWithin]
  change VectorField.lieBracketWithin ℝ (c.vectorInCoordinates V) (fun _ => v) univ y = _
  rw [VectorField.lieBracketWithin_eq]
  simp

lemma frame_bracket (h : Regular V) (v : SpatialPoint) (hy : y ∈ c.chart.target) :
    VectorField.mlieBracket (𝓡∂ 3) V (frame c v) (c.chart.symm y) =
    -(c.inverseDifferential y (fderiv ℝ (c.vectorInCoordinates V) y v)) := by
  let : IsManifold (𝓡∂ 3) (minSmoothness ℝ 2) M := by
    simpa using (inferInstance : IsManifold (𝓡∂ 3) 2 M)
  have hp := c.chart.map_target hy
  have ht := c.chart.map_source hp
  have he := VectorField.mpullback_mlieBracket (I := 𝓡∂ 3) (I' := 𝓘(ℝ, SpatialPoint))
    (f := c.chart) (V := rep c V) (W := constantSpatialVector v)
    ((rep_reg c h ht).mdifferentiableAt (by simp))
    ((constantSpatialVector_smooth v _).mdifferentiableAt (by simp))
    (c.chart_smooth.contMDiffAt (c.chart.open_source.mem_nhds hp)) (by simp)
  have hh : frame c v =ᶠ[𝓝 (c.chart.symm y)] frame c v := EventuallyEq.rfl
  rw [← (pull_rep c V hp).mlieBracket_vectorField_eq hh, frame, ← he]
  unfold VectorField.mpullback
  rw [rep_bracket]
  simp only [c.chart.right_inv hy, map_neg]
  exact congrArg Neg.neg (frame_at c (fderiv ℝ (c.vectorInCoordinates V) y v) hy)

def Infinitesimal (V : SpatialVectorField M) : Prop :=
  ∀ (x : M) (v : SpatialTangent x), g.connection V x v = v

lemma frame_connection (h : Regular V) (he : Infinitesimal g V)
    (v : SpatialPoint) (hy : y ∈ c.chart.target) :
    g.connection (frame c v) (c.chart.symm y) (V (c.chart.symm y)) =
      c.inverseDifferential y v - c.inverseDifferential y (fderiv ℝ (c.vectorInCoordinates V) y v) := by
  have ht := g.connection_torsion_free ((h (c.chart.symm y)).mdifferentiableAt (by simp))
    ((frame_reg c v (c.chart.map_target hy)).mdifferentiableAt (by simp))
  rw [he, frame_at c v hy, frame_bracket c h v hy] at ht
  rw [sub_eq_iff_eq_add.mp ht]
  abel

end Robinson.SmoothFlow

end JSPPenrose.FixedProfileJet.ExhaustionData
