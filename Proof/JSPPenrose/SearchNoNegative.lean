import JSPPenrose.SearchFace
import JSPPenrose.NegativeCollarExpansion

/-! Exclusion of a strictly negative first variation on an individual compact component. -/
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

variable [T2Space M] [SigmaCompactSpace M] [CompactSpace S] [Nonempty S]

theorem SearchFace.no_negative (h : SearchFace N H) (hs : SignedSearch data B σ k μ H)
    (speed : S → ℝ) (hspeed : ContMDiff (𝓡 2) 𝓘(ℝ, ℝ) ∞ speed)
    (hpos : ∀ z, 0 < speed z)
    (hneg : ∀ z, Y.surfaceDriftOperator (data.traceShift σ k) (N.stabilityPotential .future)
      (N.signedStabilityDrift .future) speed z < 0) : False := by
  obtain ⟨g,hg,r,hr,c,hc,h₀,_,_,_,_,hvel,hv,hl,_,he⟩ :=
    N.exists_negative_expansion_normal_family (fun z => hs.interior_point (h.frontier z))
      speed hspeed hpos .future (h.marginal hs) hneg
  have hbase : ∀ z, c (0,z) ∈ supportRegion data σ.factor k H := by
    intro z
    rw [h₀]
    exact (supportRegion_closed _ _ _ _).frontier_subset (h.frontier z)
  have hstrip : ∀ t, 0 < t → t < r → ∀ z, lev data σ g (c (t,z)) ≤ k := by
    intro t ht hu z
    have hz := he t ht hu z
    change lev (data.traceShift σ k) .future g _ < 0 at hz
    have ht' : |t| < r := by rwa [abs_of_pos ht]
    rw [shifted_level data σ k (hv _ (c.map_source (strip_source hc z ht')))] at hz
    exact (sub_neg.mp hz).le
  obtain ⟨d,hd,hi⟩ := hs.absorb hr hc hbase hg hv hl hstrip
  obtain ⟨z⟩ := ‹Nonempty S›
  have hx := h.exits z (hpos z) (γ := fun t => c (t,z)) (h₀ z) (hvel z)
  obtain ⟨t,ht,hlt,hgt⟩ := (hx.and ((eventually_lt_nhds hd).filter_mono
    nhdsWithin_le_nhds |>.and self_mem_nhdsWithin)).exists
  exact ht (hi t ⟨le_of_lt hgt,hlt.le⟩ z)

end JSPPenrose.FixedProfileJet.ExhaustionData
