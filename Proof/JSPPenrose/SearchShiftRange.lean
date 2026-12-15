import JSPPenrose.SearchShiftedInsertion
import JSPPenrose.RestSearchCore

/-! The initial threshold interval is chosen from the original compact core before either signed search. Only the final enlargement may depend on the particular face. -/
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



variable {β L a₀ : ℝ} [Fact (-R < R)] {hw : R < T.width}
attribute [local instance] faceProfileInterval faceProfileAtlas faceProfileSmooth

variable {K : Set M} {χ : ℝ}

structure ShiftRange (data : SmoothInitialData M) (K : Set M) (μ χ : ℝ) : Prop where
  positive : 0 < χ
  small : χ ≤ 1
  margin : ∀ σ, ∀ r ∈ Icc (-χ) 0, ∀ p ∈ K, μ ≤ constraintMargin (translateData data σ r) p
  budget : ∃ L, CompactTraceCap data K L ∧ χ*(3*(L+1)+2) ≤ (μ/4)/64

theorem SearchCore.shift_range (hc : SearchCore data K α μ) :
    ∃ χ ≤ α, ShiftRange data K μ χ := by
  obtain ⟨L,hL⟩ := compact_trace_cap data hc.compact
  have hp : 0 < 3*(L+1)+2 := by linarith only [hL.one]
  obtain ⟨χ,hχ,h⟩ := exists_between (lt_min hc.width
    (lt_min zero_lt_one (div_pos (by have := hc.margin; positivity : (0:ℝ)<(μ/4)/64) hp)))
  obtain ⟨hα,h'⟩ := lt_min_iff.mp h
  obtain ⟨h₁,hμ⟩ := lt_min_iff.mp h'
  refine ⟨χ,hα.le,hχ,h₁.le,?_,L,hL,((lt_div_iff₀ hp).mp hμ).le⟩
  intro σ r hr
  apply hc.shifted .future
  rw [abs_mul,show |σ.factor| = 1 by cases σ <;> norm_num [HorizonSign.factor],one_mul]
  exact abs_le.mpr ⟨(neg_le_neg hα.le).trans hr.1,hr.2.trans hc.width.le⟩

variable [T2Space M] [SigmaCompactSpace M] [Nonempty S] [T2Space S]

theorem ShiftRange.realize (h : ShiftRange data K μ χ) (hh : H ⊆ K)
    (hs : SignedSearch data B σ k μ H) (hk : -χ < k)
    (hr : closure (interior (supportRegion data σ.factor k H)) = supportRegion data σ.factor k H)
    (he : frontier (supportRegion data σ.factor k H) = Set.range Y.map)
    (hR : 2*D < R) (hD : 0 < D) (hη : 0 < η)
    (ho : IsOpen V) (hv : Set.range Y.map ⊆ V) :
    ∃ T : FaceTube (hs.frontNormal hr he), ∃ hw : R < T.width,
      closedStrip T.chart R ⊆ V ∩ H ∧
      ∃ τ > (0:ℝ), ∀ a₀ Δ ε cap : ℝ, -k ≤ a₀ → a₀ < -k+τ →
        0 < Δ → 0 < ε → 0 < cap →
        Nonempty (ShiftedInsertion T σ D η hw k Δ a₀ (μ/4) ε cap H) := by
  have hfr := hs.face hr he
  have hV : Set.range Y.map ⊆ V ∩ interior H := by
    intro p hp
    exact ⟨hv hp,hs.free ((supportRegion_closed _ _ _ _).frontier_subset (he.symm.subset hp))⟩
  obtain ⟨T,ht,hsub⟩ := hfr.adapted_tube hs (show 0 < R by linarith)
    (ho.inter isOpen_interior) hV
  have hH : closedStrip T.chart R ⊆ H := fun _ h' => interior_subset (hsub h').2
  obtain ⟨L,hL,hcost⟩ := h.budget
  have hL' : CompactTraceCap data H L :=
    ⟨hL.one,fun p hp => hL.trace p (hh hp),fun p hp => hL.normal p (hh hp)⟩
  obtain ⟨d,hd,hins⟩ := hfr.shifted_insertion hs T ht hR hD hη (hs.tube_sides hr he T) hH hL'
    (fun r hr' p hp => h.margin σ r ⟨hk.le.trans hr'.1,hr'.2⟩ p (hh hp))
    ((neg_le_neg h.small).trans hk.le)
  refine ⟨T,ht,fun _ h' => ⟨(hsub h').1,hH h'⟩,min d (χ+k),lt_min hd (by linarith),?_⟩
  intro a₀ Δ ε cap ha ha'
  have ham : a₀ ≤ χ := by linarith only [ha',min_le_right d (χ+k)]
  exact hins a₀ Δ ε cap ha (by linarith only [ha',min_le_left d (χ+k)]) (ham.trans h.small)
    ((mul_le_mul_of_nonneg_right ham (by linarith only [hL.one])).trans hcost)

end JSPPenrose.FixedProfileJet.ExhaustionData
