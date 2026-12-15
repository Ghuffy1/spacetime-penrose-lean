import JSPPenrose.RestDefiningFunction
import JSPPenrose.RestSearchCore

/-! Compact, disjoint sign classes of the original boundary and a common strict barrier interval. -/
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

variable {m : ℝ}

def assigned (σ : HorizonSign) (B : ConnectedComponents (BoundaryPoint M) → HorizonSign) : Set M :=
  Subtype.val '' {z : BoundaryPoint M | B (ConnectedComponents.mk z) = σ}

variable {B : ConnectedComponents (BoundaryPoint M) → HorizonSign} {σ : HorizonSign}

theorem assigned_compact (data : SmoothInitialData M) (σ : HorizonSign)
    (B : ConnectedComponents (BoundaryPoint M) → HorizonSign) : IsCompact (assigned σ B) := by
  let : LocallyConnectedSpace (BoundaryPoint M) :=
    ChartedSpace.locallyConnectedSpace SurfacePoint (BoundaryPoint M)
  let : CompactSpace (BoundaryPoint M) := isCompact_iff_compactSpace.mp data.compact_boundary
  have hh : IsClosed {z : BoundaryPoint M | B (ConnectedComponents.mk z) = σ} :=
    ((isClopen_discrete {k | B k = σ}).preimage ConnectedComponents.continuous_coe).isClosed
  exact hh.isCompact.image continuous_subtype_val

omit [IsManifold (𝓡∂ 3) ∞ M] in
theorem assigned_boundary (σ : HorizonSign) (B : ConnectedComponents (BoundaryPoint M) → HorizonSign) :
    assigned σ B ⊆ (𝓡∂ 3).boundary M := by
  rintro _ ⟨z,_,rfl⟩
  exact z.property

omit [IsManifold (𝓡∂ 3) ∞ M] in
theorem assigned_disjoint (σ : HorizonSign)
    (B : ConnectedComponents (BoundaryPoint M) → HorizonSign) :
    Disjoint (assigned σ B) (assigned σ.opposite B) := by
  apply Set.disjoint_left.mpr
  rintro _ ⟨z,hz,rfl⟩ ⟨y,hy,he⟩
  obtain rfl : y = z := Subtype.ext he
  have hh : σ = σ.opposite := Eq.trans (Eq.symm hz) hy
  cases σ <;> cases hh

omit [IsManifold (𝓡∂ 3) ∞ M] in
theorem assigned_cover (σ : HorizonSign) (B : ConnectedComponents (BoundaryPoint M) → HorizonSign) :
    (𝓡∂ 3).boundary M ⊆ assigned σ B ∪ assigned σ.opposite B := by
  intro p hp
  let z : BoundaryPoint M := ⟨p,hp⟩
  have he : B (ConnectedComponents.mk z) = σ ∨ B (ConnectedComponents.mk z) = σ.opposite := by
    cases B (ConnectedComponents.mk z) <;> cases σ <;> simp [HorizonSign.opposite]
  exact he.imp (fun h => ⟨z,h,rfl⟩) (fun h => ⟨z,h,rfl⟩)

def lev (data : SmoothInitialData M) (σ : HorizonSign) (f : M → ℝ) (z : M) :=
  data.levelMeanCurvature f z + σ.factor * data.levelTensorTrace f z

theorem BoundaryHeight.threshold (h : BoundaryHeight data f) (σ : HorizonSign)
    (hb : ∀ z : BoundaryPoint M,
      data.boundaryUnitNormal.nullExpansion (B (ConnectedComponents.mk z)) z < 0) :
    ∃ a > (0:ℝ), ∀ p ∈ assigned σ B, lev data σ f p < -a := by
  have he (p) (hp : p ∈ assigned σ B) :
      lev data σ f p < 0 ∧ ContinuousAt (lev data σ f) p := by
    obtain ⟨z,hz,rfl⟩ := hp
    have hv := hb z
    rw [show B (ConnectedComponents.mk z) = σ from hz,h.expansion z] at hv
    exact ⟨hv,(data.levelExpansion_smoothAt f h.smooth σ (h.regular z)).continuousAt⟩
  rcases (assigned σ B).eq_empty_or_nonempty with hz|hz
  · exact ⟨1,one_pos,by simp [hz]⟩
  obtain ⟨p,hp,hm⟩ := (assigned_compact data σ B).exists_isMaxOn hz
    (show ContinuousOn (lev data σ f) (assigned σ B) from
      fun _ hu => (he _ hu).2.continuousWithinAt)
  refine ⟨-lev data σ f p/2,by linarith [(he p hp).1],?_⟩
  intro z hz
  exact (hm hz).trans_lt (by linarith [(he p hp).1])

end JSPPenrose.FixedProfileJet.ExhaustionData
