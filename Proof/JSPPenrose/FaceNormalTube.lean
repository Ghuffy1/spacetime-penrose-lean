import JSPPenrose.FaceProfileLeaves
import JSPPenrose.NormalCollarCompactData

/-! Smooth outward coordinates for an interior search face, with arbitrary smaller closed strips. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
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

structure FaceTube (X : Y.UnitNormalField data) where
  width : ℝ
  positive : 0 < width
  chart : OpenPartialHomeomorph (ℝ × S) M
  source : chart.source = Ioo (-width) width ×ˢ (univ : Set S)
  zero : ∀ z, chart (0,z) = Y.map z
  forward : ContMDiffOn (𝓘(ℝ, ℝ).prod (𝓡 2)) (𝓡∂ 3) ∞ chart chart.source
  backward : ContMDiffOn (𝓡∂ 3) (𝓘(ℝ, ℝ).prod (𝓡 2)) ∞ chart.symm chart.target
  interior : chart.target ⊆ (𝓡∂ 3).interior M
  velocity : ∀ z, HasMFDerivAt 𝓘(ℝ, ℝ) (𝓡∂ 3)
    (fun u => chart (u,z)) 0 ((1 : ℝ →L[ℝ] ℝ).smulRight (X.value z))

theorem SearchFace.tube [T2Space M] [SigmaCompactSpace M] [Nonempty S]
    (h : SearchFace N H) (hs : SignedSearch data B σ k μ H) :
    Nonempty (FaceTube (unshift N)) := by
  obtain ⟨R,hR,c,hc,h₀,hf,hb,hi,_,hv⟩ := (unshift N).exists_smooth_normal_collar
    (fun z => hs.interior_point (h.frontier z)) (fun _ => 1) contMDiff_const (by simp)
  exact ⟨⟨R,hR,c,hc,h₀,hf,hb,hi,fun z => by simpa only [one_smul] using hv z⟩⟩

omit [CompactSpace S] in
theorem FaceTube.contains (T : FaceTube X) {a b : ℝ} (ha : -T.width < a)
    (hb : b < T.width) (p : S × Icc a b) :
    timeFirstInclusion p ∈ T.chart.source := by
  rw [T.source]
  exact ⟨⟨ha.trans_le p.2.property.1, p.2.property.2.trans_lt hb⟩,mem_univ _⟩

omit [CompactSpace S] in
theorem FaceTube.zero_mem (T : FaceTube X) (z : S) : (0,z) ∈ T.chart.source := by
  rw [T.source]
  exact ⟨⟨neg_lt_zero.mpr T.positive,T.positive⟩,mem_univ _⟩

end JSPPenrose.FixedProfileJet.ExhaustionData
