module

public import JSPPenrose.FiniteScalarCalculus
public import JSPPenrose.ClosedTruncationUniqueMDiff
public import JSPPenrose.IntrinsicBochner

/-! Within gradients extend the intrinsic gradient energy to a closed truncation. -/

@[expose] public section

set_option backward.isDefEq.respectTransparency false

namespace JSPPenrose.SmoothInitialData

noncomputable section

open Bundle FiberBundle Filter Manifold Matrix Set
open scoped BigOperators ContDiff Manifold Topology

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [IsManifold (𝓡∂ 3) ∞ M]

def gradientWithin (data : SmoothInitialData M) (region : Set M)
    (function : M → ℝ) (point : M) : SpatialTangent point :=
  letI : RiemannianBundle (SpatialTangent : M → Type _) := ⟨data.metric.toRiemannianMetric⟩
  (InnerProductSpace.toDual ℝ (SpatialTangent point)).symm
    (mvfderivWithin (I := 𝓡∂ 3) function region point)

theorem gradientWithin_pairing (data : SmoothInitialData M) (region : Set M)
    (function : M → ℝ) (point : M) (vector : SpatialTangent point) :
    data.metric.inner point (data.gradientWithin region function point) vector =
      mvfderivWithin (I := 𝓡∂ 3) function region point vector := by
  let : RiemannianBundle (SpatialTangent : M → Type _) := ⟨data.metric.toRiemannianMetric⟩
  change inner ℝ (data.gradientWithin region function point) vector = _
  unfold gradientWithin
  exact InnerProductSpace.toDual_symm_apply

theorem gradientWithin_eq_gradient_of_mem_interior (data : SmoothInitialData M)
    (region : Set M) (function : M → ℝ) {point : M} (hpoint : point ∈ interior region) :
    data.gradientWithin region function point = data.gradient function point := by
  unfold gradientWithin gradient mvfderivWithin mvfderiv
  rw [mfderivWithin_of_mem_nhds (mem_interior_iff_mem_nhds.mp hpoint)]

theorem section_contMDiffWithinAt_of_metric_pairings (data : SmoothInitialData M)
    {frame : SpatialIndex → SpatialVectorField M} {domain region : Set M}
    (hframe : IsLocalFrameOn (𝓡∂ 3) SpatialPoint ∞ frame domain)
    (hdomain : IsOpen domain) {point : M} (hpoint : point ∈ domain) (hmember : point ∈ region)
    (sectionField : SpatialVectorField M) {order : ℕ∞ω} (horder : order ≤ ∞)
    (hpairing : ∀ index, ContMDiffWithinAt (𝓡∂ 3) 𝓘(ℝ, ℝ) order
      (fun other => data.metric.inner other (sectionField other) (frame index other)) region point) :
    ContMDiffWithinAt (𝓡∂ 3) (𝓡∂ 3).tangent order
      (fun other => TotalSpace.mk' SpatialPoint other (sectionField other)) region point := by
  let : ENat.LEInfty order := ⟨horder⟩
  let : RiemannianBundle (SpatialTangent : M → Type _) := ⟨data.metric.toRiemannianMetric⟩
  let : IsContMDiffRiemannianBundle (𝓡∂ 3) ∞ SpatialPoint (SpatialTangent : M → Type _) :=
    ⟨data.metric.inner, data.metric.contMDiff, fun _ _ _ => rfl⟩
  have hgram : ∀ i j, ContMDiffAt (𝓡∂ 3) 𝓘(ℝ, ℝ) ∞
      (fun other => data.frameGram frame other i j) point := by
    intro i j
    exact (hframe.contMDiffAt hdomain hpoint i).inner_bundle
      (hframe.contMDiffAt hdomain hpoint j)
  let weight (index : SpatialIndex) (other : M) := ∑ j,
    (data.frameGram frame other)⁻¹ index j *
      data.metric.inner other (sectionField other) (frame j other)
  have hweight (index : SpatialIndex) : ContMDiffWithinAt (𝓡∂ 3) 𝓘(ℝ, ℝ) order
      (weight index) region point := by
    apply ContMDiffWithinAt.sum
    intro j _
    exact ((contMDiffAt_matrix_inverse_entry hgram
      (data.frameGram_det_ne_zero hframe hpoint) index j).of_le horder).contMDiffWithinAt.mul
        (hpairing j)
  have hcombination : ContMDiffWithinAt (𝓡∂ 3) (𝓡∂ 3).tangent order
      (fun other => TotalSpace.mk' SpatialPoint other (∑ i, weight i other • frame i other))
        region point :=
    ContMDiffWithinAt.sum_section fun i _ => (hweight i).smul_section
      ((hframe.contMDiffAt hdomain hpoint i).of_le horder).contMDiffWithinAt
  apply hcombination.congr_of_eventuallyEq_of_mem ?_ hmember
  filter_upwards [mem_nhdsWithin_of_mem_nhds (hdomain.mem_nhds hpoint)] with other hother
  apply congrArg (TotalSpace.mk' SpatialPoint other)
  rw [hframe.coeff_sum_eq sectionField hother]
  apply Finset.sum_congr rfl
  intro i _
  congr 1
  simpa only [weight, Matrix.mulVec, dotProduct] using
    congrFun (data.frameCoefficients_eq_inverse_gram hframe hother sectionField) i

theorem gradientWithin_contMDiffOn (data : SmoothInitialData M)
    {region : Set M} (hregion : UniqueMDiffOn (𝓡∂ 3) region)
    {function : M → ℝ} {order regularity : ℕ∞ω}
    (horder : order ≤ ∞) (hregularity : order + 1 ≤ regularity)
    (hfunction : ContMDiffOn (𝓡∂ 3) 𝓘(ℝ, ℝ) regularity function region) :
    ContMDiffOn (𝓡∂ 3) (𝓡∂ 3).tangent order
      (fun point => TotalSpace.mk' SpatialPoint point (data.gradientWithin region function point)) region := by
  let : IsManifold (𝓡∂ 3) (minSmoothness ℝ 2) M := by
    simpa using (inferInstance : IsManifold (𝓡∂ 3) 2 M)
  intro point hpoint
  let trivialization := trivializationAt SpatialPoint (SpatialTangent : M → Type _) point
  let basis := (EuclideanSpace.basisFun SpatialIndex ℝ).toBasis
  have hframe := trivialization.isLocalFrameOn_localFrame_baseSet (𝓡∂ 3) ∞ basis
  have hbase : point ∈ trivialization.baseSet := mem_baseSet_trivializationAt SpatialPoint _ point
  apply data.section_contMDiffWithinAt_of_metric_pairings hframe
    trivialization.open_baseSet hbase hpoint _ horder
  intro index
  have hderivative := (hfunction point hpoint).mvfderivWithin
    ((hframe.contMDiffAt trivialization.open_baseSet hbase index).of_le horder).contMDiffWithinAt
    hregularity hregion hpoint
  simpa only [data.gradientWithin_pairing] using hderivative

theorem gradientWithin_contMDiffOn_one (data : SmoothInitialData M)
    {region : Set M} (hregion : UniqueMDiffOn (𝓡∂ 3) region)
    {function : M → ℝ} (hfunction : ContMDiffOn (𝓡∂ 3) 𝓘(ℝ, ℝ) 2 function region) :
    ContMDiffOn (𝓡∂ 3) (𝓡∂ 3).tangent 1
      (fun point => TotalSpace.mk' SpatialPoint point (data.gradientWithin region function point)) region :=
  data.gradientWithin_contMDiffOn hregion (by simp) (by norm_num) hfunction

theorem gradientWithin_contMDiffOn_zero (data : SmoothInitialData M)
    {region : Set M} (hregion : UniqueMDiffOn (𝓡∂ 3) region)
    {function : M → ℝ} (hfunction : ContMDiffOn (𝓡∂ 3) 𝓘(ℝ, ℝ) 1 function region) :
    ContMDiffOn (𝓡∂ 3) (𝓡∂ 3).tangent 0
      (fun point => TotalSpace.mk' SpatialPoint point (data.gradientWithin region function point)) region :=
  data.gradientWithin_contMDiffOn hregion (by simp) (by norm_num) hfunction

def gradientEnergyWithin (data : SmoothInitialData M) (region : Set M)
    (function : M → ℝ) (point : M) : ℝ :=
  (1 / 2 : ℝ) * data.metric.inner point
    (data.gradientWithin region function point) (data.gradientWithin region function point)

theorem gradientEnergyWithin_continuousOn (data : SmoothInitialData M)
    {region : Set M} (hregion : UniqueMDiffOn (𝓡∂ 3) region)
    {function : M → ℝ} (hfunction : ContMDiffOn (𝓡∂ 3) 𝓘(ℝ, ℝ) 1 function region) :
    ContinuousOn (data.gradientEnergyWithin region function) region := by
  let : RiemannianBundle (SpatialTangent : M → Type _) := ⟨data.metric.toRiemannianMetric⟩
  let : IsContMDiffRiemannianBundle (𝓡∂ 3) ∞ SpatialPoint (SpatialTangent : M → Type _) :=
    ⟨data.metric.inner, data.metric.contMDiff, fun _ _ _ => rfl⟩
  have hgradient := data.gradientWithin_contMDiffOn_zero hregion hfunction
  intro point hpoint
  exact (contMDiffWithinAt_const.mul
    ((hgradient point hpoint).inner_bundle (hgradient point hpoint))).continuousWithinAt

theorem gradientEnergyWithin_eq_gradientEnergy_of_mem_interior (data : SmoothInitialData M)
    (region : Set M) (function : M → ℝ) {point : M} (hpoint : point ∈ interior region) :
    data.gradientEnergyWithin region function point = data.gradientEnergy function point := by
  simp only [gradientEnergyWithin, gradientEnergy,
    data.gradientWithin_eq_gradient_of_mem_interior region function hpoint]

end

end JSPPenrose.SmoothInitialData
