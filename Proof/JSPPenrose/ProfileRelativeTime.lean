import JSPPenrose.FaceRetention
import JSPPenrose.FaceTubeLevels

/-! The depth may vary from one normal ray to another. Relative time is smooth even beyond the portion of the strip retained by the construction. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 310000
namespace JSPPenrose.FixedProfileJet.ExhaustionData
open Bundle Manifold MeasureTheory Filter Set Metric
open scoped Topology ContDiff Manifold ENNReal NNReal


open AsymptoticEnd Bornology Exterior
open scoped RealInnerProductSpace Matrix.Norms.Elementwise

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
    [IsManifold (𝓡∂ 3) ∞ M] {data : SmoothInitialData M}
    {e : AsymptoticEnd M}

variable {f : M → ℝ} {p : M} {s k : ℝ}

variable {S : Type*} [TopologicalSpace S]
    {c : OpenPartialHomeomorph (ℝ × S) M} {r t : ℝ}
    {σ : HorizonSign} {B : ConnectedComponents (BoundaryPoint M) → HorizonSign}
    {A H : Set M} {μ : ℝ}

variable [ChartedSpace SurfacePoint S] [IsManifold (𝓡 2) ∞ S]
  {Y : EmbeddedSurface M S} {N : Y.UnitNormalField (data.traceShift σ k)}

open EmbeddedSurface

variable {X : Y.UnitNormalField data} {D η : ℝ}

variable [CompactSpace S]

open NormalCollarData

variable {a b : ℝ} [Fact (a < b)]

attribute [local instance] faceStripAtlas faceStripSmooth


open RestCorrection

variable {T : FaceTube X} {P : FaceProfile X σ D η}
    {d l u scale m : ℝ} {ha : -T.width < a} {hb : b < T.width}

variable {ε C : ℝ}

variable {result : SmoothInitialData M}

open EmbeddedSurface.UnitNormalField

attribute [local instance] faceProfileInterval faceProfileAtlas faceProfileSmooth

variable (P : FaceProfile X σ D η)

open ProductCollar

omit [CompactSpace S] in
theorem FaceProfile.depth_smooth : ContMDiff (𝓡 2) 𝓘(ℝ, ℝ) ∞ P.depth :=
  (collarLapse_joint_smooth P.first P.second P.scale P.first_smooth P.second_smooth
    P.first_pos P.second_pos).comp (contMDiff_id.prodMk contMDiff_const)

def FaceProfile.weight (z : S) : ℝ := -(P.depth z)⁻¹

omit [CompactSpace S] in
theorem FaceProfile.weight_smooth : ContMDiff (𝓡 2) 𝓘(ℝ, ℝ) ∞ P.weight :=
  (P.depth_smooth.inv₀ (fun z => (P.depth_pos z).ne')).neg

omit [CompactSpace S] in
theorem FaceProfile.weight_ne (z : S) : P.weight z ≠ 0 :=
  neg_ne_zero.mpr (inv_ne_zero (P.depth_pos z).ne')

def FaceProfile.relativeTime (p : S × Icc a b) : ℝ := p.2.val / P.depth p.1

omit [CompactSpace S] in
theorem FaceProfile.relative_smooth :
    ContMDiff (𝓡∂ 3) 𝓘(ℝ, ℝ) ∞ (P.relativeTime (a:=a) (b:=b)) := by
  have hproj := contMDiff_fst.comp (rechartedInclusion_smooth (S:=S) (left:=a) (right:=b))
  have hf : ContMDiff (𝓡∂ 3) 𝓘(ℝ, ℝ) ∞ (fun p : S × Icc a b => P.depth p.1) :=
    P.depth_smooth.comp hproj
  change ContMDiff _ _ _ (fun p : S × Icc a b => NormalCollarData.compactTime p / P.depth p.1)
  simp only [div_eq_mul_inv]
  exact NormalCollarData.compactTime_smooth.mul (hf.inv₀ (fun p => (P.depth_pos p.1).ne'))

omit [IsManifold (𝓡 2) ∞ S] [IsManifold (𝓡∂ 3) ∞ M] [CompactSpace S] in
theorem time_map_front {V : Type*} [TopologicalSpace V] [ChartedSpace (EuclideanHalfSpace 3) V]
    (A : OpenPartialHomeomorph V (ℝ × S)) (B : OpenPartialHomeomorph (ℝ × S) M)
    (hA : ContMDiffOn (𝓡∂ 3) (𝓘(ℝ, ℝ).prod (𝓡 2)) ∞ A A.source)
    (hB : ContMDiffOn (𝓘(ℝ, ℝ).prod (𝓡 2)) (𝓡∂ 3) ∞ B B.source) :
    ContMDiffOn (𝓡∂ 3) (𝓡∂ 3) ∞ (A.trans B) (A.trans B).source :=
  hB.comp (hA.mono (fun _ h => h.1)) (fun _ h => h.2)

def FaceProfile.nativeChart : OpenPartialHomeomorph (ℝ × S) (S × Icc (0:ℝ) 1) :=
  scaledProductCollar P.weight P.weight_smooth P.weight_ne

def FaceProfile.toNative : OpenPartialHomeomorph (S × Icc a b) (S × Icc (0:ℝ) 1) :=
  compactTimeChart.trans P.nativeChart

omit [CompactSpace S] in
theorem FaceProfile.toNative_smooth : ContMDiffOn (𝓡∂ 3) (𝓡∂ 3) ∞
    (P.toNative (a:=a) (b:=b)) (P.toNative (a:=a) (b:=b)).source :=
  time_map_front compactTimeChart P.nativeChart compactTimeChart_smooth
    (scaledProductCollar_smooth P.weight P.weight_smooth P.weight_ne)

omit [CompactSpace S] in
theorem FaceProfile.fromNative_smooth : ContMDiffOn (𝓡∂ 3) (𝓡∂ 3) ∞
    (P.toNative (a:=a) (b:=b)).symm (P.toNative (a:=a) (b:=b)).target :=
  time_map_back compactTimeChart P.nativeChart compactTimeChart_inverse_smooth
    (scaledProductCollar_inverse_smooth P.weight P.weight_smooth P.weight_ne)

omit [CompactSpace S] in
theorem FaceProfile.toNative_mem (p : S × Icc a b)
    (h₁ : a < p.2.val) (h₂ : p.2.val < b) (hl : -P.depth p.1 < p.2.val) (hu : p.2.val < 0) :
    p ∈ (P.toNative (a:=a) (b:=b)).source := by
  refine ⟨?_,?_⟩
  · change p ∈ compactTimeChart.source
    rw [compactTimeChart_source]
    exact ⟨h₁,h₂⟩
  change (p.2.val,p.1) ∈ (scaledProductCollar (nativeLeft := 0) (nativeRight := 1)
    P.weight P.weight_smooth P.weight_ne).source
  rw [scaledProductCollar_source]
  change 0 < p.2.val * -(P.depth p.1)⁻¹ ∧ p.2.val * -(P.depth p.1)⁻¹ < 1
  rw [mul_neg,← div_eq_mul_inv,← neg_div]
  exact ⟨div_pos (neg_pos.mpr hu) (P.depth_pos _),(div_lt_one (P.depth_pos p.1)).mpr (neg_lt.mp hl)⟩

end JSPPenrose.FixedProfileJet.ExhaustionData
