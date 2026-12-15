module

public import JSPPenrose.CompactDefiningCollar
public import JSPPenrose.CompactTensorBounds
public import JSPPenrose.Hessian

/-! Compact defining functions have uniform gradient and Hessian bounds on a small collar. -/

@[expose] public section

set_option backward.isDefEq.respectTransparency false

namespace JSPPenrose.SmoothInitialData

noncomputable section

open Bundle FiberBundle Filter Manifold Set
open scoped BigOperators ContDiff Manifold Topology

variable {M : Type*} [TopologicalSpace M] [T2Space M]
  [ChartedSpace (EuclideanHalfSpace 3) M] [IsManifold (𝓡∂ 3) ∞ M]

theorem defining_gradient_norm_continuous (data : SmoothInitialData M)
    (function : M → ℝ) (hfunction : ContMDiff (𝓡∂ 3) 𝓘(ℝ, ℝ) ∞ function) :
    Continuous (fun point => data.tangentNorm point (data.gradient function point)) := by
  letI : RiemannianBundle (SpatialTangent : M → Type _) := ⟨data.metric.toRiemannianMetric⟩
  letI : IsContMDiffRiemannianBundle (𝓡∂ 3) ∞ SpatialPoint (SpatialTangent : M → Type _) :=
    ⟨data.metric.inner, data.metric.contMDiff, fun _ _ _ => rfl⟩
  have hgradient : ContMDiff (𝓡∂ 3) (𝓡∂ 3).tangent ∞
      (fun point => TotalSpace.mk' SpatialPoint point (data.gradient function point)) :=
    fun point => data.gradient_smooth (hfunction point)
  exact (hgradient.inner_bundle hgradient).continuous.sqrt

theorem exists_compact_defining_gradient_bounds (data : SmoothInitialData M)
    (compact : Set M) (hcompact : IsCompact compact)
    (distance : M → ℝ) (hdistance : ContMDiff (𝓡∂ 3) 𝓘(ℝ, ℝ) ∞ distance)
    (hnonnegative : ∀ point ∈ compact, 0 ≤ distance point)
    (hregular : ∀ point ∈ compact, distance point = 0 →
      mvfderiv (I := 𝓡∂ 3) distance point ≠ 0) :
    ∃ width > (0 : ℝ), ∃ lower > (0 : ℝ), ∃ upper > (0 : ℝ), ∃ hessianBound > (0 : ℝ),
      (∀ point ∈ compact, data.tangentNorm point (data.gradient distance point) ≤ upper) ∧
      (∀ point ∈ compact, ∀ vector : SpatialTangent point,
        |data.hessianTensor distance point vector vector| ≤
          hessianBound * data.tangentNorm point vector ^ 2) ∧
      ∀ point ∈ compact, distance point ≤ width →
        lower ≤ data.tangentNorm point (data.gradient distance point) := by
  have hnorm := data.defining_gradient_norm_continuous distance hdistance
  let zeroSet := compact ∩ {point | distance point = 0}
  have hzeroCompact : IsCompact zeroSet :=
    hcompact.inter_right (isClosed_eq hdistance.continuous continuous_const)
  obtain ⟨minimum, hminimum, hminimumBound⟩ := hzeroCompact.exists_forall_le'
    (hnorm.continuousOn) (fun point hp => data.gradient_norm_pos (hregular point hp.1 hp.2))
  let lower := minimum / 2
  have hlower : 0 < lower := half_pos hminimum
  let neighborhood := {point | lower < data.tangentNorm point (data.gradient distance point)}
  have hneighborhood : IsOpen neighborhood := isOpen_lt continuous_const hnorm
  have hzeroIn (point : M) (hp : point ∈ compact) (hz : distance point = 0) :
      point ∈ neighborhood := by
    have hbound := hminimumBound point ⟨hp, hz⟩
    change minimum / 2 < _
    linarith
  obtain ⟨width, hwidth, hcollar⟩ := exists_defining_sublevel_subset compact neighborhood hcompact
    hneighborhood distance hdistance.continuous.continuousOn hnonnegative hzeroIn
  obtain ⟨rawUpper, hupperBound⟩ := hcompact.exists_bound_of_continuousOn hnorm.continuousOn
  let upper := max rawUpper 0 + 1
  have hupper : 0 < upper := by dsimp only [upper]; positivity
  have hupperAll (point : M) (hp : point ∈ compact) :
      data.tangentNorm point (data.gradient distance point) ≤ upper := by
    have hbound := hupperBound point hp
    rw [Real.norm_eq_abs, abs_of_nonneg (data.tangentNorm_nonneg _ _)] at hbound
    exact hbound.trans (le_trans (le_max_left _ _) (le_add_of_nonneg_right zero_le_one))
  have hentries (base : M) :
      let trivialization := trivializationAt SpatialPoint (SpatialTangent : M → Type _) base
      let basis := (EuclideanSpace.basisFun SpatialIndex ℝ).toBasis
      ∀ first second : SpatialIndex, ContinuousAt (fun other => data.hessianTensor distance other
        (trivialization.localFrame basis first other) (trivialization.localFrame basis second other)) base := by
    let trivialization := trivializationAt SpatialPoint (SpatialTangent : M → Type _) base
    let basis := (EuclideanSpace.basisFun SpatialIndex ℝ).toBasis
    have hframe := trivialization.isLocalFrameOn_localFrame_baseSet (𝓡∂ 3) ∞ basis
    have hbase := mem_baseSet_trivializationAt SpatialPoint (SpatialTangent : M → Type _) base
    dsimp only
    intro first second
    exact (data.hessianTensor_pairing_smooth (hdistance base)
      (hframe.contMDiffAt trivialization.open_baseSet hbase first)
      (hframe.contMDiffAt trivialization.open_baseSet hbase second)).continuousAt
  obtain ⟨hessianBound, hhessian, hhessianBound⟩ := data.exists_compact_bilinear_bound
    (data.hessianTensor distance) compact hcompact hentries
  exact ⟨width, hwidth, lower, hlower, upper, hupper, hessianBound, hhessian,
    hupperAll, hhessianBound, fun point hp hsmall => (hcollar point hp hsmall).le⟩

end

end JSPPenrose.SmoothInitialData
