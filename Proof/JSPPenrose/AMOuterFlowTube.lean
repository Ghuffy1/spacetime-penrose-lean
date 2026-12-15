import JSPPenrose.ActualNormalCollar
import JSPPenrose.FlowChartCurve

/-! A smooth transverse family has a uniform smooth collar carrying its actual parameter values. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 500000
namespace JSPPenrose.FixedProfileJet.ExhaustionData
open Bundle Manifold MeasureTheory Filter Set Metric
open scoped Topology ContDiff Manifold ENNReal NNReal

namespace AMOuter.Orthogonal
open Robinson.SmoothFlow

universe u
variable {M : Type u} [TopologicalSpace M]
  [ChartedSpace (EuclideanHalfSpace 3) M] [IsManifold (𝓡∂ 3) ∞ M]


open SmoothInitialData FiberBundle
open scoped RealInnerProductSpace Matrix.Norms.Elementwise

variable {V : SpatialVectorField M} {y : SpatialPoint} {p : M} {δ t r : ℝ}
    {f : M → ℝ} {D : SmoothInitialData M}
local notation "C∞" => ContMDiff (𝓡∂ 3) 𝓘(ℝ,ℝ) ∞
local notation "ι₁" => 𝓘(ℝ,ℝ)
local notation "ι₃" => 𝓡∂ 3
local notation "ι₂" => 𝓡 2
local notation "δ₃" => mvfderiv (I:=𝓡∂ 3)
variable [T2Space M] {S : Type*} [TopologicalSpace S] [CompactSpace S] [Nonempty S]
    [ChartedSpace SurfacePoint S] [IsManifold (𝓡 2) ∞ S] {surface : EmbeddedSurface M S}

theorem tube (normal : surface.UnitNormalField D)
    (hinterior : ∀ point, (ι₃).IsInteriorPoint (surface.map point))
    (speed : S → ℝ) (hspeedNonzero : ∀ point, speed point ≠ 0)
    (family : ℝ × S → M) (outerRadius : ℝ) (houterRadius : 0 < outerRadius)
    (hsmooth : ContMDiffOn (𝓘(ℝ,ℝ).prod ι₂) ι₃ ∞ family
      (Ioo (-outerRadius) outerRadius ×ˢ univ))
    (hzero : ∀ point, family (0,point) = surface.map point)
    (hvelocity : ∀ point, HasMFDerivAt ι₁ ι₃
        (fun parameter => family (parameter,point)) 0
        ((1:ℝ →L[ℝ] ℝ).smulRight (speed point • normal.value point))) :
    ∃ radius > (0:ℝ), ∃ c : OpenPartialHomeomorph (ℝ × S) M,
      c.source = Ioo (-radius) radius ×ˢ univ ∧
      c.source ⊆ Ioo (-outerRadius) outerRadius ×ˢ univ ∧
      (c : ℝ × S → M) = family ∧
      ContMDiffOn (𝓘(ℝ,ℝ).prod ι₂) ι₃ ∞ c c.source ∧
      ContMDiffOn ι₃ (𝓘(ℝ,ℝ).prod ι₂) ∞ c.symm c.target := by
  let domain : Set (ℝ × S) := Ioo (-outerRadius) outerRadius ×ˢ univ
  have hdomain : IsOpen domain := isOpen_Ioo.prod isOpen_univ
  have hzeroDomain (point : S) : ((0 : ℝ), point) ∈ domain :=
    ⟨⟨neg_lt_zero.mpr houterRadius, houterRadius⟩, mem_univ point⟩
  have hlocal (point : S) : ∃ chart : OpenPartialHomeomorph (ℝ × S) M,
      ((0 : ℝ), point) ∈ chart.source ∧ chart.source ⊆ domain ∧
      EqOn family chart chart.source ∧
      ContMDiffOn (𝓘(ℝ, ℝ).prod (𝓡 2)) (𝓡∂ 3) ∞ chart chart.source ∧
      ContMDiffOn (𝓡∂ 3) (𝓘(ℝ, ℝ).prod (𝓡 2)) ∞ chart.symm chart.target := by
    have hfamilyAt := (hsmooth (0, point) (hzeroDomain point)).contMDiffAt
      (hdomain.mem_nhds (hzeroDomain point))
    have hregular := normal.normal_family_differential_isInvertible family speed hzero point
      (hspeedNonzero point) (hfamilyAt.mdifferentiableAt (by simp)) (hvelocity point)
    apply exists_transverse_local_inverse family domain hdomain hsmooth point (hzeroDomain point)
      (by rw [hzero]; exact hinterior point) hregular
  choose localChart hlocalPoint hlocalDomain hlocalFormula hlocalForward hlocalBackward using hlocal
  have hinjectiveZero : Function.Injective (fun point => family (0, point)) := by
    intro first second hequal
    apply surface.smoothEmbedding.isEmbedding.injective
    simpa only [hzero] using hequal
  obtain ⟨radius, hradius, collar, hsource, hformula, hcovered, hforward, hbackward⟩ :=
    exists_smooth_compact_transverse_chart family localChart hinjectiveZero hlocalPoint
      hlocalFormula hlocalForward hlocalBackward
  have hsourceDomain : collar.source ⊆ domain := by
    intro pair hpair
    obtain ⟨point, hlocal⟩ := mem_iUnion.mp (hcovered hpair)
    exact hlocalDomain point hlocal
  exact ⟨radius,hradius,collar,hsource,hsourceDomain,hformula,hforward,hbackward⟩

end AMOuter.Orthogonal
end JSPPenrose.FixedProfileJet.ExhaustionData
