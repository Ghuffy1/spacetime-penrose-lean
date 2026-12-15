module

public import JSPPenrose.SmoothInitialDataPullback
public import JSPPenrose.ActualNormalCollar
public import JSPPenrose.CompactCollarInitialData

/-!
The original smooth initial data pulled back to an actual closed subcollar.
The subcollar carries the established three-dimensional half-space atlas.
-/

@[expose] public section

set_option backward.isDefEq.respectTransparency false

namespace JSPPenrose.NormalCollarData

noncomputable section

open Bundle Manifold Set
open scoped ContDiff Manifold Topology

variable {M S : Type*} [TopologicalSpace M]
  [ChartedSpace (EuclideanHalfSpace 3) M] [IsManifold (𝓡∂ 3) ∞ M]
  [TopologicalSpace S] [ChartedSpace SurfacePoint S] [IsManifold (𝓡 2) ∞ S]

def timeFirstInclusion {left right : ℝ} (point : S × Icc left right) : ℝ × S :=
  (point.2.val, point.1)

theorem timeFirstInclusion_smooth {left right : ℝ} [Fact (left < right)] :
    letI : ChartedSpace (EuclideanHalfSpace 3) (S × Icc left right) :=
      ProductCollar.compactHalfSpaceAtlas
    ContMDiff (𝓡∂ 3) (𝓘(ℝ, ℝ).prod (𝓡 2)) ∞
      (timeFirstInclusion (S := S) (left := left) (right := right)) := by
  letI : ChartedSpace (EuclideanHalfSpace 3) (S × Icc left right) :=
    ProductCollar.compactHalfSpaceAtlas
  exact (Diffeomorph.prodComm (𝓡 2) 𝓘(ℝ, ℝ) S ℝ ∞).contMDiff.comp
    ProductCollar.rechartedInclusion_smooth

theorem timeFirstInclusion_differential_injective {left right : ℝ}
    [Fact (left < right)] (point : S × Icc left right) :
    letI : ChartedSpace (EuclideanHalfSpace 3) (S × Icc left right) :=
      ProductCollar.compactHalfSpaceAtlas
    Function.Injective (mfderiv (𝓡∂ 3) (𝓘(ℝ, ℝ).prod (𝓡 2))
      timeFirstInclusion point) := by
  letI : ChartedSpace (EuclideanHalfSpace 3) (S × Icc left right) :=
    ProductCollar.compactHalfSpaceAtlas
  let swap := Diffeomorph.prodComm (𝓡 2) 𝓘(ℝ, ℝ) S ℝ ∞
  change Function.Injective (mfderiv (𝓡∂ 3) (𝓘(ℝ, ℝ).prod (𝓡 2))
    (swap ∘ ProductCollar.rechartedInclusion) point)
  rw [mfderiv_comp point (swap.contMDiffAt.mdifferentiableAt (by simp))
    (ProductCollar.rechartedInclusion_smooth.contMDiffAt.mdifferentiableAt (by simp))]
  exact (swap.isInvertible_mfderiv (by simp)).injective.comp
    (ProductCollar.rechartedInclusion_differential_injective point)

def compactTime {left right : ℝ} (point : S × Icc left right) : ℝ := point.2.val

theorem compactTime_smooth {left right : ℝ} [Fact (left < right)] :
    letI : ChartedSpace (EuclideanHalfSpace 3) (S × Icc left right) :=
      ProductCollar.compactHalfSpaceAtlas
    ContMDiff (𝓡∂ 3) 𝓘(ℝ, ℝ) ∞ (compactTime (S := S) (left := left) (right := right)) := by
  letI : ChartedSpace (EuclideanHalfSpace 3) (S × Icc left right) :=
    ProductCollar.compactHalfSpaceAtlas
  exact contMDiff_fst.comp timeFirstInclusion_smooth

def compactMap (collar : OpenPartialHomeomorph (ℝ × S) M)
    {left right : ℝ} (point : S × Icc left right) : M :=
  collar (timeFirstInclusion point)

theorem compactMap_smooth (collar : OpenPartialHomeomorph (ℝ × S) M)
    (hforward : ContMDiffOn (𝓘(ℝ, ℝ).prod (𝓡 2)) (𝓡∂ 3) ∞ collar collar.source)
    {left right : ℝ} [Fact (left < right)]
    (hsource : ∀ point : S × Icc left right, timeFirstInclusion point ∈ collar.source) :
    letI : ChartedSpace (EuclideanHalfSpace 3) (S × Icc left right) :=
      ProductCollar.compactHalfSpaceAtlas
    ContMDiff (𝓡∂ 3) (𝓡∂ 3) ∞ (compactMap collar (left := left) (right := right)) := by
  letI : ChartedSpace (EuclideanHalfSpace 3) (S × Icc left right) :=
    ProductCollar.compactHalfSpaceAtlas
  exact hforward.comp_contMDiff timeFirstInclusion_smooth hsource

theorem compactMap_differential_injective (collar : OpenPartialHomeomorph (ℝ × S) M)
    (hforward : ContMDiffOn (𝓘(ℝ, ℝ).prod (𝓡 2)) (𝓡∂ 3) ∞ collar collar.source)
    (hbackward : ContMDiffOn (𝓡∂ 3) (𝓘(ℝ, ℝ).prod (𝓡 2)) ∞ collar.symm collar.target)
    {left right : ℝ} [Fact (left < right)]
    (hsource : ∀ point : S × Icc left right, timeFirstInclusion point ∈ collar.source)
    (point : S × Icc left right) :
    letI : ChartedSpace (EuclideanHalfSpace 3) (S × Icc left right) :=
      ProductCollar.compactHalfSpaceAtlas
    Function.Injective (mfderiv (𝓡∂ 3) (𝓡∂ 3) (compactMap collar) point) := by
  letI : ChartedSpace (EuclideanHalfSpace 3) (S × Icc left right) :=
    ProductCollar.compactHalfSpaceAtlas
  have hcollar : collar.MDifferentiable (𝓘(ℝ, ℝ).prod (𝓡 2)) (𝓡∂ 3) :=
    ⟨hforward.mdifferentiableOn (by simp), hbackward.mdifferentiableOn (by simp)⟩
  change Function.Injective (mfderiv (𝓡∂ 3) (𝓡∂ 3) (collar ∘ timeFirstInclusion) point)
  rw [mfderiv_comp point (hcollar.mdifferentiableAt (hsource point))
    (timeFirstInclusion_smooth.contMDiffAt.mdifferentiableAt (by simp))]
  exact (hcollar.mfderiv_injective (hsource point)).comp
    (timeFirstInclusion_differential_injective point)

def compactInitialData (data : SmoothInitialData M)
    (collar : OpenPartialHomeomorph (ℝ × S) M)
    (hforward : ContMDiffOn (𝓘(ℝ, ℝ).prod (𝓡 2)) (𝓡∂ 3) ∞ collar collar.source)
    (hbackward : ContMDiffOn (𝓡∂ 3) (𝓘(ℝ, ℝ).prod (𝓡 2)) ∞ collar.symm collar.target)
    [CompactSpace S] {left right : ℝ} [Fact (left < right)]
    (hsource : ∀ point : S × Icc left right, timeFirstInclusion point ∈ collar.source) :
    letI : ChartedSpace (EuclideanHalfSpace 3) (S × Icc left right) :=
      ProductCollar.compactHalfSpaceAtlas
    letI : IsManifold (𝓡∂ 3) ∞ (S × Icc left right) := ProductCollar.compactHalfSpace_isManifold
    SmoothInitialData (S × Icc left right) := by
  letI : ChartedSpace (EuclideanHalfSpace 3) (S × Icc left right) :=
    ProductCollar.compactHalfSpaceAtlas
  letI : IsManifold (𝓡∂ 3) ∞ (S × Icc left right) := ProductCollar.compactHalfSpace_isManifold
  exact data.pullback (compactMap collar) (compactMap_smooth collar hforward hsource)
    (compactMap_differential_injective collar hforward hbackward hsource)
    ProductCollar.compactHalfSpace_boundary_compact

theorem compactInitialData_fields (data : SmoothInitialData M)
    (collar : OpenPartialHomeomorph (ℝ × S) M)
    (hforward : ContMDiffOn (𝓘(ℝ, ℝ).prod (𝓡 2)) (𝓡∂ 3) ∞ collar collar.source)
    (hbackward : ContMDiffOn (𝓡∂ 3) (𝓘(ℝ, ℝ).prod (𝓡 2)) ∞ collar.symm collar.target)
    [CompactSpace S] {left right : ℝ} [Fact (left < right)]
    (hsource : ∀ point : S × Icc left right, timeFirstInclusion point ∈ collar.source)
    (point : S × Icc left right) :
    letI : ChartedSpace (EuclideanHalfSpace 3) (S × Icc left right) :=
      ProductCollar.compactHalfSpaceAtlas
    letI : IsManifold (𝓡∂ 3) ∞ (S × Icc left right) := ProductCollar.compactHalfSpace_isManifold
    ∀ first second : SpatialTangent point,
      let pulled := compactInitialData data collar hforward hbackward hsource
      let differential := mfderiv (𝓡∂ 3) (𝓡∂ 3) (compactMap collar) point
      pulled.metric.inner point first second =
        data.metric.inner (compactMap collar point) (differential first) (differential second) ∧
      pulled.secondFundamentalForm point first second =
        data.secondFundamentalForm (compactMap collar point) (differential first) (differential second) := by
  intro first second
  exact ⟨rfl, rfl⟩

theorem closed_subcollar_mem_source (collar : OpenPartialHomeomorph (ℝ × S) M)
    {radius : ℝ} (hradius : 0 < radius)
    (hsource : collar.source = Ioo (-radius) radius ×ˢ (univ : Set S))
    (point : S × Icc (-(radius / 2)) (radius / 2)) :
    timeFirstInclusion point ∈ collar.source := by
  rw [hsource]
  refine ⟨?_, mem_univ _⟩
  change -radius < point.2.val ∧ point.2.val < radius
  constructor <;> linarith only [point.2.property.1, point.2.property.2, hradius]

theorem exists_compact_normal_pullback [T2Space M] [SigmaCompactSpace M]
    [CompactSpace S] [Nonempty S]
    (surface : EmbeddedSurface M S) (data : SmoothInitialData M)
    (normal : surface.UnitNormalField data)
    (hinterior : ∀ point, (𝓡∂ 3).IsInteriorPoint (surface.map point)) :
    ∃ radius, ∃ hradius : (0 : ℝ) < radius,
      letI : Fact (-(radius / 2) < radius / 2) := ⟨by linarith⟩
      letI : ChartedSpace (EuclideanHalfSpace 3) (S × Icc (-(radius / 2)) (radius / 2)) :=
        ProductCollar.compactHalfSpaceAtlas
      letI : IsManifold (𝓡∂ 3) ∞ (S × Icc (-(radius / 2)) (radius / 2)) :=
        ProductCollar.compactHalfSpace_isManifold
      ∃ collar : OpenPartialHomeomorph (ℝ × S) M,
      ∃ pulled : SmoothInitialData (S × Icc (-(radius / 2)) (radius / 2)),
        collar.source = Ioo (-radius) radius ×ˢ (univ : Set S) ∧
        (∀ point, collar (0, point) = surface.map point) ∧
        ContMDiff (𝓡∂ 3) (𝓡∂ 3) ∞
          (compactMap (left := -(radius / 2)) (right := radius / 2) collar) ∧
        (∀ point : S × Icc (-(radius / 2)) (radius / 2),
          Function.Injective (mfderiv (𝓡∂ 3) (𝓡∂ 3)
            (compactMap (left := -(radius / 2)) (right := radius / 2) collar) point)) ∧
        ∀ (point : S × Icc (-(radius / 2)) (radius / 2))
            (first second : SpatialTangent point),
          pulled.metric.inner point first second =
            data.metric.inner (compactMap collar point)
              (mfderiv (𝓡∂ 3) (𝓡∂ 3) (compactMap collar) point first)
              (mfderiv (𝓡∂ 3) (𝓡∂ 3) (compactMap collar) point second) ∧
          pulled.secondFundamentalForm point first second =
            data.secondFundamentalForm (compactMap collar point)
              (mfderiv (𝓡∂ 3) (𝓡∂ 3) (compactMap collar) point first)
              (mfderiv (𝓡∂ 3) (𝓡∂ 3) (compactMap collar) point second) := by
  obtain ⟨radius, hradius, collar, hsource, hzero, hforward, hbackward, _, _, _⟩ :=
    normal.exists_smooth_normal_collar hinterior (fun _ => 1) contMDiff_const (by simp)
  refine ⟨radius, hradius, ?_⟩
  letI : Fact (-(radius / 2) < radius / 2) := ⟨by linarith⟩
  letI : ChartedSpace (EuclideanHalfSpace 3) (S × Icc (-(radius / 2)) (radius / 2)) :=
    ProductCollar.compactHalfSpaceAtlas
  letI : IsManifold (𝓡∂ 3) ∞ (S × Icc (-(radius / 2)) (radius / 2)) :=
    ProductCollar.compactHalfSpace_isManifold
  have hcontained := closed_subcollar_mem_source collar hradius hsource
  refine ⟨collar, compactInitialData data collar hforward hbackward hcontained,
    hsource, hzero, compactMap_smooth collar hforward hcontained,
    compactMap_differential_injective collar hforward hbackward hcontained, ?_⟩
  exact compactInitialData_fields data collar hforward hbackward hcontained

end

end JSPPenrose.NormalCollarData
