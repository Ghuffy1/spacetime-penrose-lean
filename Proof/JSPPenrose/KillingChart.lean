import JSPPenrose.StaticIdentification

/-! Coordinate derivatives of a metric dual and the Lie derivative in a moving frame. -/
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


open scoped Develop.Instances
set_option synthInstance.maxHeartbeats 115000
set_option maxHeartbeats 2000000

lemma partial_scalar (hy : y ∈ c.chart.target) {f : M → ℝ}
    (hf : MDifferentiableAt (𝓡∂ 3) 𝓘(ℝ, ℝ) f (c.chart.symm y)) (v : SpatialPoint) :
    fderiv ℝ (f ∘ c.chart.symm) y v =
      mvfderiv (I := 𝓡∂ 3) f (c.chart.symm y) (c.inverseDifferential y v) := by
  have he := c.scalar_derivative_vectorInCoordinates_of_mdifferentiableAt f (frame c v) hy hf
  have hv : c.vectorInCoordinates (frame c v) y = v :=
    c.inverseDifferential_injective hy
      ((c.inverseDifferential_vectorInCoordinates _ hy).trans (frame_at c v hy))
  rwa [hv,frame_at c v hy] at he

lemma frame_symm (hy : y ∈ c.chart.target) (v w : SpatialPoint) :
    g.connection (frame c v) (c.chart.symm y) (c.inverseDifferential y w) =
      g.connection (frame c w) (c.chart.symm y) (c.inverseDifferential y v) := by
  let : IsManifold (𝓡∂ 3) (minSmoothness ℝ 2) M := by
    simpa using (inferInstance : IsManifold (𝓡∂ 3) 2 M)
  have hp := c.chart.map_target hy
  have ht := g.connection_torsion_free ((frame_reg c v hp).mdifferentiableAt (by simp))
    ((frame_reg c w hp).mdifferentiableAt (by simp))
  have he := VectorField.mpullback_mlieBracket (I := 𝓡∂ 3) (I' := 𝓘(ℝ, SpatialPoint))
    (f := c.chart) (V := constantSpatialVector v) (W := constantSpatialVector w)
    ((constantSpatialVector_smooth v _).mdifferentiableAt (by simp))
    ((constantSpatialVector_smooth w _).mdifferentiableAt (by simp))
    (c.chart_smooth.contMDiffAt (c.chart.open_source.mem_nhds hp)) (by simp)
  have hz : VectorField.mlieBracket 𝓘(ℝ, SpatialPoint)
      (constantSpatialVector v) (constantSpatialVector w) = 0 := by
    funext x
    rw [← VectorField.mlieBracketWithin_univ,VectorField.mlieBracketWithin_eq_lieBracketWithin]
    change VectorField.lieBracketWithin ℝ (fun _ => v) (fun _ => w) univ x = 0
    rw [VectorField.lieBracketWithin_eq]
    simp
  rw [hz] at he
  change _ = VectorField.mlieBracket (𝓡∂ 3) (frame c v) (frame c w) (c.chart.symm y) at he
  rw [frame_at c v hy,frame_at c w hy,← he] at ht
  symm
  apply sub_eq_zero.mp
  simpa [VectorField.mpullback] using ht

lemma frame_shift (h : Regular V) (hy : y ∈ c.chart.target) (v : SpatialPoint) :
    g.connection (frame c v) (c.chart.symm y) (V (c.chart.symm y)) =
      g.connection V (c.chart.symm y) (c.inverseDifferential y v) -
        c.inverseDifferential y (fderiv ℝ (c.vectorInCoordinates V) y v) := by
  have ht := g.connection_torsion_free ((h (c.chart.symm y)).mdifferentiableAt (by simp))
    ((frame_reg c v (c.chart.map_target hy)).mdifferentiableAt (by simp))
  rw [frame_at c v hy, frame_bracket c h v hy] at ht
  rw [sub_eq_iff_eq_add.mp ht]
  abel

def dual (V : SpatialVectorField M) (y : SpatialPoint) :=
  form c g y (c.vectorInCoordinates V y)

lemma dual_at (V : SpatialVectorField M) (hy : y ∈ c.chart.target) (v : SpatialPoint) :
    dual c g V y v = g.metric.inner (c.chart.symm y) (V (c.chart.symm y))
      (c.inverseDifferential y v) := by
  rw [dual,form_at,c.inverseDifferential_vectorInCoordinates V hy]

lemma dual_smooth (h : Regular V) (hy : y ∈ c.chart.target) :
    ContDiffAt ℝ ∞ (dual c g V) y :=
  (form_smooth c g hy).clm_apply (coord_smooth c h hy)

lemma dual_derivative (h : Regular V) (hy : y ∈ c.chart.target) (v w : SpatialPoint) :
    fderiv ℝ (dual c g V) y v w =
      g.metric.inner (c.chart.symm y) (g.connection V (c.chart.symm y)
        (c.inverseDifferential y v)) (c.inverseDifferential y w) +
      g.metric.inner (c.chart.symm y) (V (c.chart.symm y))
        (g.connection (frame c w) (c.chart.symm y) (c.inverseDifferential y v)) := by
  have hp := c.chart.map_target hy
  have hf := (h (c.chart.symm y)).mdifferentiableAt (by simp)
  have hw := (frame_reg c w hp).mdifferentiableAt (by simp)
  have hs := SmoothInitialData.tensorEvaluation_mdifferentiableAt
    (g.metric.contMDiff.contMDiffAt.mdifferentiableAt (by simp)) hf hw
  have he : (fun z => dual c g V z w) =ᶠ[𝓝 y]
      (fun x => g.metric.inner x (V x) (frame c w x)) ∘ c.chart.symm := by
    filter_upwards [c.chart.open_target.mem_nhds hy] with z hz
    rw [dual_at c g V hz,Function.comp_apply,frame_at c w hz]
  have ht := g.connection_metricDerivative_zero (c.inverseDifferential y v) hf hw
  unfold tensorDerivativeOnFields at ht
  rw [frame_at c w hy] at ht
  have hh := congrArg (fun d : SpatialPoint →L[ℝ] ℝ => d v) he.fderiv_eq
  rw [fderiv_clm_apply ((dual_smooth c g h hy).differentiableAt (by simp))
    (differentiableAt_const w)] at hh
  simp [partial_scalar c hy hs] at hh
  linarith only [ht,hh]

end Robinson.SmoothFlow

end JSPPenrose.FixedProfileJet.ExhaustionData
