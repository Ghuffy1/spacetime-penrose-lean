import JSPPenrose.ShiftedInsertion

/-! Control the trace cost at and beyond the original negative threshold without a uniform absolute bound on the traces of all attached profiles. -/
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

variable [T2Space M] [SigmaCompactSpace M] [Nonempty S] [T2Space S]

/-- The threshold need only be small relative to a compact bound on the original tensor.
The width of the *subsequent* permitted increase in its absolute value may depend on the front. -/
theorem SearchFace.shifted_insertion (h : SearchFace N H) (hs : SignedSearch data B σ k μ H)
    (T : FaceTube (unshift N)) (hw : R < T.width) (hR : 2*D < R)
    (hD : 0 < D) (hη : 0 < η)
    (ht : T.Represents (supportRegion data σ.factor k H)) (hh : closedStrip T.chart R ⊆ H)
    (hL : CompactTraceCap data H L)
    (hmarg : ∀ r ∈ Icc k 0, ∀ p ∈ H, μ ≤ constraintMargin (translateData data σ r) p)
    (hk : -1 ≤ k) :
    ∃ τ > (0:ℝ), ∀ a₀ Δ ε cap : ℝ, -k ≤ a₀ → a₀ < -k+τ → a₀ ≤ 1 →
      a₀*(3*(L+1)+2) ≤ (μ/4)/64 → 0 < Δ → 0 < ε → 0 < cap →
      Nonempty (ShiftedInsertion T σ D η hw k Δ a₀ (μ/4) ε cap H) := by
  have hf : Set.range Y.map ⊆ H := by
    rintro _ ⟨z,rfl⟩
    exact interior_subset (hs.free ((supportRegion_closed _ _ _ _).frontier_subset (h.frontier z)))
  obtain ⟨C₀,hC₀,hprof⟩ :=
    (h.interpolating_lapse hs).profile_traces hs.margin hD hη hL hf hk
  let L₀ := 3*(L+1)+1
  have hl := hL.one
  have hL₀ : 0 < L₀ := by unfold L₀; linarith
  let C := max C₀ L₀
  have hC : 0 < C := hC₀.trans_le (le_max_left _ _)
  have hm : 0 < μ/4 := div_pos hs.margin (by norm_num)
  obtain ⟨τ,hτ,htau⟩ := exists_between (lt_min (neg_pos.mpr hs.negative)
    (div_pos (div_pos hm (by norm_num : (0:ℝ)<64)) hC))
  let r := k+τ
  have hr : k < r := lt_add_of_pos_right _ hτ
  have hr' : r < 0 := by unfold r; linarith only [htau.trans_le (min_le_left _ _)]
  have hmem : r ∈ Icc k 0 := ⟨hr.le,hr'.le⟩
  obtain ⟨P,hgap,hp,hupper,hseam⟩ := hprof r hmem
  have hbase (p : M) (hp : p ∈ closedStrip T.chart R) :
      |traceValue (translateData data σ r) p| < L₀ := by
    have hr₀ : |r| ≤ 1 := abs_le.mpr ⟨hk.trans hr.le,hr'.le.trans zero_le_one⟩
    exact (hL.translated σ hr₀ (hh hp)).trans_lt (by unfold L₀; linarith)
  refine ⟨τ,hτ,?_⟩
  intro a₀ Δ ε cap ha' hat ha hsmall hΔ hε hcap
  have hα : 0 < a₀- -r := by linarith
  have hd : (a₀- -r)*C ≤ (μ/4)/32 := by
    have hs' := (lt_div_iff₀ hC).mp (htau.trans_le (min_le_right _ _))
    have hh' := mul_lt_mul_of_pos_right (show a₀- -r < 2*τ by unfold r; linarith) hC
    linarith only [hs',hh']
  have hh' : L₀ ≤ C := le_max_right _ _
  obtain ⟨I,hI⟩ := (h.translate r).one_sided_band (hs.translate hr)
    (T.translate σ r) P (R:=R) hw hR (ht.translate r) hh
    hΔ hα hε hcap hm (by rw [hgap]) hd
    (fun p h' => (show μ/4 ≤ μ by linarith).trans (hmarg r hmem p (hh h')))
    (fun p h' => (hbase p h').trans_le hh')
    (fun p => (hp p).trans_le (le_max_left _ _)) L₀ hbase
    (fun p => (hupper p).trans (le_add_of_nonneg_right zero_le_one))
    (fun p h' => (hseam p h').trans_lt (lt_add_one _))
  have hcost : a₀*(L₀+1) ≤ (μ/4)/64 := by
    rw [show L₀+1 = 3*(L+1)+2 by unfold L₀; ring]
    exact hsmall
  exact ⟨⟨r,⟨hr,hr'⟩,P,C,I,fun _ h' => I.slack hL₀.le (neg_nonneg.mpr hr'.le)
    (sub_pos.mp hα).le ha hm hcost hI h'⟩⟩

end JSPPenrose.FixedProfileJet.ExhaustionData
