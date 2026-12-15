import JSPPenrose.OrderedFrontBand

/-! Choose one threshold range before selecting the front, then insert a collar with a taper and ordered outer levels. -/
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

structure TaperedInsertion (T : FaceTube X) (σ : HorizonSign) (D η : ℝ)
    {R : ℝ} [Fact (-R < R)] (hw : R < T.width)
    (k Δ a₀ m ε cap : ℝ) (H : Set M) where
  shift : ShiftedInsertion T σ D η hw k Δ a₀ m ε cap H
  B₀ : ℝ
  margin : 0 < m
  width : 0 < Δ
  cost : a₀ ∈ Icc (0:ℝ) ((m/8)/4)
  range : -shift.r ∈ Icc (0:ℝ) 1
  large : ∀ z : S, 4 ≤ m/8 * (B₀ * shift.P.exitLapse z)
  outer : shift.localData.signed.OuterLevels

variable [T2Space M] [SigmaCompactSpace M] [Nonempty S] [T2Space S]

theorem SearchFace.tapered_insertion (h : SearchFace N H) (hs : SignedSearch data B σ k μ H)
    (T : FaceTube (unshift N)) (hw : R < T.width) (hR : 2*D < R)
    (hD : 0 < D) (hη : 0 < η)
    (ht : T.Represents (supportRegion data σ.factor k H)) (hh : closedStrip T.chart R ⊆ H)
    (hL : CompactTraceCap data H L)
    (hmarg : ∀ r ∈ Icc k 0, ∀ p ∈ H, μ ≤ constraintMargin (translateData data σ r) p)
    (hk : -1 ≤ k) :
    ∃ τ > (0:ℝ), ∀ a₀ Δ ε cap : ℝ, -k ≤ a₀ → a₀ < -k+τ → a₀ ≤ 1 →
      a₀*(3*(L+1)+2) ≤ (μ/4)/64 → 0 < Δ → 0 < ε → 0 < cap →
      Nonempty (TaperedInsertion T σ D η hw k Δ a₀ (μ/4) ε cap H) := by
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
  obtain ⟨I,hlevels,hI⟩ := (h.translate r).ordered_band (hs.translate hr)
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

  let S₀ : ShiftedInsertion T σ D η hw k Δ a₀ (μ/4) ε cap H :=
    ⟨r,⟨hr,hr'⟩,P,C,I,fun _ h' => I.slack hL₀.le (neg_nonneg.mpr hr'.le)
      (sub_pos.mp hα).le ha hm hcost hI h'⟩
  have ha₀ : 0 < a₀ := (neg_pos.mpr hs.negative).trans_le ha'
  have ha₁ : a₀ ≤ (μ/4/8)/4 := by
    linarith only [hcost,hm,mul_nonneg ha₀.le hL₀.le]
  obtain ⟨B₀,hB₀⟩ := P.exit_scale hm
  refine ⟨⟨S₀,B₀,hm,hΔ,⟨ha₀.le,ha₁⟩,?_,hB₀,hlevels⟩⟩
  change -r ∈ Icc (0:ℝ) 1
  exact ⟨neg_nonneg.mpr hr'.le,by linarith only [hr,hk]⟩

variable {K : Set M} {χ : ℝ}

theorem ShiftRange.tapered (h : ShiftRange data K μ χ) (hh : H ⊆ K)
    (hs : SignedSearch data B σ k μ H) (hk : -χ < k)
    (hr : closure (interior (supportRegion data σ.factor k H)) = supportRegion data σ.factor k H)
    (he : frontier (supportRegion data σ.factor k H) = Set.range Y.map)
    (hR : 2*D < R) (hD : 0 < D) (hη : 0 < η)
    (ho : IsOpen V) (hv : Set.range Y.map ⊆ V) :
    ∃ T : FaceTube (hs.frontNormal hr he), ∃ hw : R < T.width,
      closedStrip T.chart R ⊆ V ∩ H ∧
      ∃ τ > (0:ℝ), ∀ a₀ Δ ε cap : ℝ, -k ≤ a₀ → a₀ < -k+τ →
        0 < Δ → 0 < ε → 0 < cap →
        Nonempty (TaperedInsertion T σ D η hw k Δ a₀ (μ/4) ε cap H) := by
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
  obtain ⟨d,hd,hins⟩ := hfr.tapered_insertion hs T ht hR hD hη (hs.tube_sides hr he T) hH hL'
    (fun r hr' p hp => h.margin σ r ⟨hk.le.trans hr'.1,hr'.2⟩ p (hh hp))
    ((neg_le_neg h.small).trans hk.le)
  refine ⟨T,ht,fun _ h' => ⟨(hsub h').1,hH h'⟩,min d (χ+k),lt_min hd (by linarith),?_⟩
  intro a₀ Δ ε cap ha ha'
  have ham : a₀ ≤ χ := by linarith only [ha',min_le_right d (χ+k)]
  exact hins a₀ Δ ε cap ha (by linarith only [ha',min_le_left d (χ+k)]) (ham.trans h.small)
    ((mul_le_mul_of_nonneg_right ham (by linarith only [hL.one])).trans hcost)

end JSPPenrose.FixedProfileJet.ExhaustionData
