import JSPPenrose.SearchProtectedInsertion
import JSPPenrose.SearchSurface
import JSPPenrose.CollarRegionSide

/-! The positive and negative parts of a tube around a full smooth search boundary lie on the prescribed sides. -/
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

structure FaceTube.Represents (T : FaceTube X) (A : Set M) : Prop where
  frontier : _root_.frontier A = Set.range Y.map
  side : ∀ p ∈ T.chart.target, p ∈ A ↔ (T.chart.symm p).1 ≤ 0
  inward : ∀ p ∈ T.chart.target, (T.chart.symm p).1 < 0 → p ∈ _root_.interior A

variable [T2Space M]

omit [CompactSpace S] in
theorem SignedSearch.tube_sides (hs : SignedSearch data B σ k μ H)
    (hr : closure (interior (supportRegion data σ.factor k H)) = supportRegion data σ.factor k H)
    (he : frontier (supportRegion data σ.factor k H) = Set.range Y.map)
    (T : FaceTube (unshift (Y.outwardUnitNormal (data.traceShift σ k) _ hr he
      (fun z => hs.interior_point (he.symm ▸ mem_range_self z))))) :
    T.Represents (supportRegion data σ.factor k H) := by
  have hi : ∀ z, (𝓡∂ 3).IsInteriorPoint (Y.map z) :=
    fun z => hs.interior_point (he.symm ▸ mem_range_self z)
  let L := Y.outwardUnitNormal (data.traceShift σ k) _ hr he hi
  have hv (z : S) : HasMFDerivAt 𝓘(ℝ, ℝ) (𝓡∂ 3)
      (fun t => T.chart (t,z)) 0 ((1 : ℝ →L[ℝ] ℝ).smulRight ((1:ℝ) • L.value z)) := by
    rw [one_smul]
    exact T.velocity z
  have hx := Y.collar_positive_side (data.traceShift σ k) _ hr he hi T.chart T.width T.positive
    T.source T.zero (fun _ => 1) (fun _ => one_pos) hv
  have hn := Y.collar_negative_side (data.traceShift σ k) _ hr he hi T.chart T.width T.positive
    T.source T.zero (fun _ => 1) (fun _ => one_pos) hv
  have ha (p : M) (hp : p ∈ T.chart.target) : (T.chart.symm p).1 ∈ Ioo (-T.width) T.width := by
    have h := T.chart.map_target hp
    rw [T.source] at h
    exact h.1
  have hin (p : M) (hp : p ∈ T.chart.target) (h : (T.chart.symm p).1 < 0) :
      p ∈ interior (supportRegion data σ.factor k H) := by
    have hh := hn (T.chart.symm p).2 _ (ha p hp).1 h
    rwa [Prod.mk.eta,T.chart.right_inv hp] at hh
  refine ⟨he,?_,hin⟩
  intro p hp
  constructor
  · intro h
    by_contra! hz
    have hh := hx (T.chart.symm p).2 _ hz (ha p hp).2
    rw [Prod.mk.eta,T.chart.right_inv hp] at hh
    exact hh h
  intro ht
  rcases ht.eq_or_lt with he'|ht'
  · apply (supportRegion_closed _ _ _ _).frontier_subset
    rw [he]
    exact ⟨(T.chart.symm p).2,by rw [← T.zero,← he',Prod.mk.eta,T.chart.right_inv hp]⟩
  exact interior_subset (hin p hp ht')

end JSPPenrose.FixedProfileJet.ExhaustionData
