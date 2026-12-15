import JSPPenrose.CommonCollarSeamMetric
import JSPPenrose.MetricNeighborhoodLowerBound

/-!
The product reference metric is unit in time and equals the original
surface metric in the tangential directions. It agrees with the actual
normal-collar pullback at time zero on every tangent vector.
-/


set_option backward.isDefEq.respectTransparency false

namespace JSPPenrose.ProductCollar

noncomputable section

open Bundle Manifold Set
open scoped ContDiff Manifold Topology

variable {M S : Type*} [TopologicalSpace M]
  [ChartedSpace (EuclideanHalfSpace 3) M] [IsManifold (𝓡∂ 3) ∞ M]
  [TopologicalSpace S] [ChartedSpace SurfacePoint S] [IsManifold (𝓡 2) ∞ S]
  [CompactSpace S] {left right : ℝ} [Fact (left < right)]

def referenceData (surface : EmbeddedSurface M S) (data : SmoothInitialData M) :
    letI : ChartedSpace (EuclideanHalfSpace 3) (S × Icc left right) := compactHalfSpaceAtlas
    letI : IsManifold (𝓡∂ 3) ∞ (S × Icc left right) := compactHalfSpace_isManifold
    SmoothInitialData (S × Icc left right) := by
  let : ChartedSpace (EuclideanHalfSpace 3) (S × Icc left right) := compactHalfSpaceAtlas
  let : IsManifold (𝓡∂ 3) ∞ (S × Icc left right) := compactHalfSpace_isManifold
  exact compactInitialData surface data (fun _ => 1) (fun _ => 0) (fun _ => 0) (fun _ => 0)
    (fun _ => 0) contMDiff_const contMDiff_const contMDiff_const contMDiff_const
    ((Bundle.contMDiff_zeroSection ℝ (SurfaceTangent : S → Type _)).comp contMDiff_fst)
    (by simp)

theorem referenceData_metric_apply (surface : EmbeddedSurface M S) (data : SmoothInitialData M)
    (point : S × Icc left right) :
    letI : ChartedSpace (EuclideanHalfSpace 3) (S × Icc left right) := compactHalfSpaceAtlas
    letI : IsManifold (𝓡∂ 3) ∞ (S × Icc left right) := compactHalfSpace_isManifold
    ∀ vector : SpatialTangent point,
      let coordinate := mfderiv (𝓡∂ 3) model rechartedInclusion point vector
      (referenceData (left := left) (right := right) surface data).metric.inner point vector vector =
        coordinate.2 ^ 2 + surface.inducedMetric data point.1 coordinate.1 coordinate.1 := by
  let : ChartedSpace (EuclideanHalfSpace 3) (S × Icc left right) := compactHalfSpaceAtlas
  let : IsManifold (𝓡∂ 3) ∞ (S × Icc left right) := compactHalfSpace_isManifold
  intro vector
  change metricForm surface data (fun _ => 1) (fun _ => 0) (rechartedInclusion point)
    (mfderiv (𝓡∂ 3) model rechartedInclusion point vector)
    (mfderiv (𝓡∂ 3) model rechartedInclusion point vector) = _
  rw [metricForm_apply]
  simp only [one_pow, one_mul, mul_zero, Real.exp_zero]
  rw [pow_two]
  rfl

end

end JSPPenrose.ProductCollar

namespace JSPPenrose.NormalCollarData

noncomputable section

open Bundle Manifold Set
open scoped ContDiff Manifold Topology

variable {M S : Type*} [TopologicalSpace M]
  [ChartedSpace (EuclideanHalfSpace 3) M] [IsManifold (𝓡∂ 3) ∞ M]
  [TopologicalSpace S] [ChartedSpace SurfacePoint S] [IsManifold (𝓡 2) ∞ S]
  [CompactSpace S] {left right : ℝ} [Fact (left < right)]

theorem compact_original_metric_zero
    {surface : EmbeddedSurface M S} {data : SmoothInitialData M}
    (normal : surface.UnitNormalField data)
    (collar : OpenPartialHomeomorph (ℝ × S) M)
    (hforward : ContMDiffOn (𝓘(ℝ, ℝ).prod (𝓡 2)) (𝓡∂ 3) ∞ collar collar.source)
    (hbackward : ContMDiffOn (𝓡∂ 3) (𝓘(ℝ, ℝ).prod (𝓡 2)) ∞ collar.symm collar.target)
    (hcontained : ∀ point : S × Icc left right, timeFirstInclusion point ∈ collar.source)
    (hzero : ∀ point, collar (0, point) = surface.map point)
    (hvelocity : ∀ point, HasMFDerivAt 𝓘(ℝ, ℝ) (𝓡∂ 3)
      (fun parameter => collar (parameter, point)) 0
      ((1 : ℝ →L[ℝ] ℝ).smulRight (normal.value point)))
    (hleft : left < 0) (hright : 0 < right) (point : S) :
    letI : ChartedSpace (EuclideanHalfSpace 3) (S × Icc left right) := ProductCollar.compactHalfSpaceAtlas
    letI : IsManifold (𝓡∂ 3) ∞ (S × Icc left right) := ProductCollar.compactHalfSpace_isManifold
    (compactInitialData data collar hforward hbackward hcontained).metric.inner
        (point, ⟨0, hleft.le, hright.le⟩) =
      (ProductCollar.referenceData (left := left) (right := right) surface data).metric.inner
        (point, ⟨0, hleft.le, hright.le⟩) := by
  let : ChartedSpace (EuclideanHalfSpace 3) (S × Icc left right) := ProductCollar.compactHalfSpaceAtlas
  let : IsManifold (𝓡∂ 3) ∞ (S × Icc left right) := ProductCollar.compactHalfSpace_isManifold
  let base : S × Icc left right := (point, ⟨0, hleft.le, hright.le⟩)
  have hswap : mfderiv ProductCollar.model (𝓘(ℝ, ℝ).prod (𝓡 2))
      (fun value : S × ℝ => (value.2, value.1)) (point, 0) =
        (ContinuousLinearMap.snd ℝ (SurfaceTangent point) ℝ).prod
          (ContinuousLinearMap.fst ℝ (SurfaceTangent point) ℝ) := by
    rw [mfderiv_prodMk mdifferentiableAt_snd mdifferentiableAt_fst, mfderiv_snd, mfderiv_fst]
    rfl
  have hvector (vector : SpatialTangent base) :
      mfderiv (𝓡∂ 3) (𝓡∂ 3) (compactMap collar) base vector =
        (mfderiv (𝓡∂ 3) ProductCollar.model ProductCollar.rechartedInclusion base vector).2 • normal.value point +
        surface.differential point (mfderiv (𝓡∂ 3) ProductCollar.model ProductCollar.rechartedInclusion base vector).1 := by
    have hsmooth := (hforward (0, point) (hcontained base)).contMDiffAt
      (collar.open_source.mem_nhds (hcontained base))
    change mfderiv (𝓡∂ 3) (𝓡∂ 3)
      (collar ∘ ((fun value : S × ℝ => (value.2, value.1)) ∘ ProductCollar.rechartedInclusion)) base vector = _
    erw [mfderiv_comp base (hsmooth.mdifferentiableAt (by simp))
      (timeFirstInclusion_smooth.contMDiffAt.mdifferentiableAt (by simp)),
      mfderiv_comp base (mdifferentiableAt_snd.prodMk mdifferentiableAt_fst)
        (ProductCollar.rechartedInclusion_smooth.contMDiffAt.mdifferentiableAt (by simp))]
    change mfderiv (𝓘(ℝ,ℝ).prod (𝓡 2)) (𝓡∂ 3) collar (0,point)
      (mfderiv ProductCollar.model (𝓘(ℝ,ℝ).prod (𝓡 2))
        (fun value : S × ℝ => (value.2,value.1)) (point,0)
        (mfderiv (𝓡∂ 3) ProductCollar.model ProductCollar.rechartedInclusion base vector)) = _
    rw [hswap]
    exact differential_zero normal collar hforward hzero hvelocity point (hcontained base)
      (Prod.swap (mfderiv (𝓡∂ 3) ProductCollar.model ProductCollar.rechartedInclusion base vector))
  ext first second
  change data.metric.inner (collar (0, point))
    (mfderiv (𝓡∂ 3) (𝓡∂ 3) (compactMap collar) base first)
    (mfderiv (𝓡∂ 3) (𝓡∂ 3) (compactMap collar) base second) = _
  rw [hvector first, hvector second, hzero]
  change _ = ProductCollar.metricForm surface data (fun _ => 1) (fun _ => 0) (point, 0)
    (mfderiv (𝓡∂ 3) ProductCollar.model ProductCollar.rechartedInclusion base first)
    (mfderiv (𝓡∂ 3) ProductCollar.model ProductCollar.rechartedInclusion base second)
  let a := mfderiv (𝓡∂ 3) ProductCollar.model ProductCollar.rechartedInclusion base first
  let b := mfderiv (𝓡∂ 3) ProductCollar.model ProductCollar.rechartedInclusion base second
  have hnormalRight : data.metric.inner (surface.map point) (normal.value point) (surface.differential point b.1) = 0 :=
    (normal.isUnitNormal point).2 b.1
  have hnormalLeft : data.metric.inner (surface.map point) (surface.differential point a.1) (normal.value point) = 0 := by
    rw [data.metric.symm]
    exact (normal.isUnitNormal point).2 a.1
  change data.metric.inner (surface.map point) (a.2 • normal.value point + surface.differential point a.1)
    (b.2 • normal.value point + surface.differential point b.1) = _
  simp only [map_add, map_smul, _root_.add_apply, _root_.smul_apply,
    smul_eq_mul, hnormalRight, hnormalLeft, (normal.isUnitNormal point).1, mul_zero, add_zero,
    zero_add, mul_one, ProductCollar.metricForm_apply, one_pow, one_mul, Real.exp_zero,
    EmbeddedSurface.inducedMetric_apply]
  rw [mul_comm b.2 a.2]

end

end JSPPenrose.NormalCollarData
