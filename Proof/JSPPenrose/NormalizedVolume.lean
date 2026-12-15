module

public import JSPPenrose.NormalizedChart
public import Mathlib.Analysis.InnerProductSpace.NormDet

/-!
The normalized charts compare intrinsic volume to Euclidean volume with the
exact linear calibration factor at their center and errors tending to one.
-/

@[expose] public section

namespace JSPPenrose.RiemannianVolume

noncomputable section

open Bundle Filter Manifold MeasureTheory Set
open scoped ENNReal NNReal Manifold ContDiff Topology

section General

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {N : Type*} [EMetricSpace N] [ChartedSpace H N] [IsManifold I 1 N]
  [RiemannianBundle (fun x : N => TangentSpace I x)]
  [MeasurableSpace N] [BorelSpace N]

omit [RiemannianBundle (fun x : N => TangentSpace I x)]
  [MeasurableSpace N] [BorelSpace N] in
theorem normalizedInverse_image_chart (p : N) {s : Set N}
    (hs : s ⊆ (extChartAt I p).source) :
    (normalizedInverse (I := I) p) '' ((normalizedChart (I := I) p) '' s) = s := by
  ext y
  constructor
  · rintro ⟨v, ⟨z, hz, rfl⟩, rfl⟩
    simpa only [normalizedInverse_chart p (hs hz)] using hz
  · intro hy
    exact ⟨normalizedChart (I := I) p y, ⟨y, hy, rfl⟩, normalizedInverse_chart p (hs hy)⟩

set_option backward.isDefEq.respectTransparency false in
/-- A normalized chart changes dimensional volume by arbitrarily small multiplicative errors. -/
theorem normalizedChart_volume_comparison
    [IsContinuousRiemannianBundle E (fun x : N => TangentSpace I x)]
    [IsRiemannianManifold I N] (dimension : ℕ) (p : N) (hp : I.IsInteriorPoint p)
    {factor : ℝ≥0} (hfactor : 1 < factor) :
    letI : MeasurableSpace (TangentSpace I p) := borel _
    letI : BorelSpace (TangentSpace I p) := ⟨rfl⟩
    ∃ u ∈ 𝓝 p, u ⊆ (extChartAt I p).source ∧ ∀ s ⊆ u,
      GeometricMeasure.ofDimension dimension (TangentSpace I p)
          ((normalizedChart (I := I) p) '' s) ≤
        (factor : ℝ≥0∞) ^ dimension * GeometricMeasure.ofDimension dimension N s ∧
      GeometricMeasure.ofDimension dimension N s ≤
        (factor : ℝ≥0∞) ^ dimension *
          GeometricMeasure.ofDimension dimension (TangentSpace I p)
            ((normalizedChart (I := I) p) '' s) := by
  let : MeasurableSpace (TangentSpace I p) := borel _
  let : BorelSpace (TangentSpace I p) := ⟨rfl⟩
  obtain ⟨u, hu, hsource, hforward, hinverse⟩ :=
    normalizedChart_bilipschitz_nhds (I := I) p hp hfactor
  refine ⟨u, hu, hsource, ?_⟩
  intro s hs
  have hfirst := GeometricMeasure.lipschitzOn_image_le dimension (hforward.mono hs)
  have hsecond := GeometricMeasure.lipschitzOn_image_le dimension
    (hinverse.mono (image_mono hs))
  rw [normalizedInverse_image_chart p (hs.trans hsource)] at hsecond
  simpa only [ENNReal.rpow_natCast] using And.intro hfirst hsecond

end General

section EuclideanModel

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {N : Type*} [EMetricSpace N] [ChartedSpace H N] [IsManifold I 1 N]
  [RiemannianBundle (fun x : N => TangentSpace I x)]

set_option backward.isDefEq.respectTransparency false in
/-- The fixed linear calibration of a chart has precisely its norm-determinant volume factor. -/
theorem normalizedChart_volume (p : N) (s : Set N) :
    letI : MeasurableSpace (TangentSpace I p) := borel _
    letI : BorelSpace (TangentSpace I p) := ⟨rfl⟩
    GeometricMeasure.ofDimension (Module.finrank ℝ E) (TangentSpace I p)
        ((normalizedChart (I := I) p) '' s) =
      ENNReal.ofReal (chartLinearEquiv (I := I) p).symm.toLinearMap.normDet *
        MeasureTheory.volume ((extChartAt I p) '' s) := by
  let : MeasurableSpace (TangentSpace I p) := borel _
  let : BorelSpace (TangentSpace I p) := ⟨rfl⟩
  have h := (chartLinearEquiv (I := I) p).symm.toLinearMap
    |>.euclideanHausdorffMeasure_image_eq_normDet_mul_volume ((extChartAt I p) '' s)
  convert! h using 1
  simp only [GeometricMeasure.ofDimension, image_image, normalizedChart]
  rfl

end EuclideanModel

end

end JSPPenrose.RiemannianVolume
