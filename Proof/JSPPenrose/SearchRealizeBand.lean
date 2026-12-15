import JSPPenrose.SearchBandedInsertion

/-! Realization for a regular closed search set with a smooth embedded frontier. -/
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

variable {a b : ℝ} [Fact (a < b)]

attribute [local instance] faceStripAtlas faceStripSmooth


open RestCorrection

variable {T : FaceTube X} {P : FaceProfile X σ D η}
    {d l u scale m : ℝ} {ha : -T.width < a} {hb : b < T.width}

variable {ε C : ℝ}

variable {result : SmoothInitialData M}

open EmbeddedSurface.UnitNormalField

variable {W Δ : ℝ} {Ω : Set M}
set_option maxHeartbeats 390000

variable {R α cap : ℝ} {V : Set M}

open EmbeddedSurface



variable [T2Space M]

abbrev SignedSearch.frontNormal (hs : SignedSearch data B σ k μ H)
    (hr : closure (interior (supportRegion data σ.factor k H)) = supportRegion data σ.factor k H)
    (he : frontier (supportRegion data σ.factor k H) = Set.range Y.map) :=
  unshift (Y.outwardUnitNormal (data.traceShift σ k) _ hr he
    (fun z => hs.interior_point (he.symm ▸ mem_range_self z)))

variable [SigmaCompactSpace M] [Nonempty S]

theorem SignedSearch.realize_band (hs : SignedSearch data B σ k μ H)
    (hr : closure (interior (supportRegion data σ.factor k H)) = supportRegion data σ.factor k H)
    (he : frontier (supportRegion data σ.factor k H) = Set.range Y.map)
    (P : FaceProfile (hs.frontNormal hr he) σ D η)
    [Fact (-R < R)] (hD : 2*D < R)
    (ho : IsOpen V) (hv : Set.range Y.map ⊆ V) :
    ∃ T : FaceTube (hs.frontNormal hr he), ∃ hR : R < T.width,
      closedStrip T.chart R ⊆ V ∩ H ∧
      ∀ Δ α ε cap m C : ℝ, 0 < Δ → 0 < α → 0 < ε → 0 < cap →
        0 < m → m ≤ P.gap/4 → α*C ≤ m/32 →
        (∀ p ∈ H, m ≤ constraintMargin data p) →
        (∀ p ∈ H, |traceValue data p| < C) →
        (∀ z, |traceValue P.actual z| < C) →
        Nonempty (BandedInsertion T P hR k Δ α m C ε cap H) := by
  have hfr := hs.face hr he
  have hD₀ := P.scale_pos.trans P.scale_lt
  have hV : Set.range Y.map ⊆ V ∩ interior H := by
    intro p hp
    have hf := he.symm.subset hp
    exact ⟨hv hp,hs.free ((supportRegion_closed _ _ _ _).frontier_subset hf)⟩
  obtain ⟨T,ht,hsub⟩ := hfr.adapted_tube hs (show 0 < R by linarith)
    (ho.inter isOpen_interior) hV
  have hH : closedStrip T.chart R ⊆ H := fun _ h => interior_subset (hsub h).2
  refine ⟨T,ht,fun _ h => ⟨(hsub h).1,hH h⟩,?_⟩
  intro Δ α ε cap m C hΔ hα hε hcap hm hgap hc hmarg htr hpr
  exact hfr.banded_insertion hs T P ht hD (hs.tube_sides hr he T) hH
    hΔ hα hε hcap hm hgap hc (fun p h => hmarg p (hH h)) (fun p h => htr p (hH h)) hpr

end JSPPenrose.FixedProfileJet.ExhaustionData
