import JSPPenrose.AMOuterRelease
import JSPPenrose.GapAllTransfers

/-! Regular approximation of any strictly trapped compact set in a free shell. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
namespace JSPPenrose.FixedProfileJet.ExhaustionData
open Bundle Manifold MeasureTheory Filter Set Metric
open scoped Topology ContDiff Manifold ENNReal NNReal


open Exterior
open scoped RealInnerProductSpace Matrix.Norms.Elementwise
namespace AMOuter
open SupportGap

variable {A V K : Set SpatialPoint} {w : SpatialPoint → ℝ}
    {x y a u : SpatialPoint} {t d R r s k l : ℝ}

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
    [IsManifold (𝓡∂ 3) ∞ M] {data : SmoothInitialData M}
    {c : SmoothCoordinateChart M} {D E Z : Set M} {p : M}


variable [T2Space M] {I O H : Set M} {f : M → ℝ} {v : ℝ}
 {F : M → ℝ} {T : Set M}
    {ν m z L ε δ : ℝ} {n : ℕ}

open JSPPenrose.AMOuter.Chart

variable [SigmaCompactSpace M]

theorem Shell.front (h : Shell I O D H) (hd : IsCompact D) :
    frontier D ⊆ (𝓡∂ 3).interior M :=
  fun _ hp => h.free ⟨interior_subset (h.wall (hd.isClosed.frontier_subset hp)),
    fun hx => hp.2 (interior_mono h.seed hx)⟩

theorem Shell.rim (h : Shell I O D H) : frontier O ⊆ band I O :=
  fun _ hp => ⟨h.outer.isClosed.frontier_subset hp,fun hx =>
    hp.2 (h.wall (h.seed (interior_subset hx)))⟩

theorem Shell.approx (h : Shell I O D H) (e : AsymptoticEnd M)
    (hd : IsCompact D) (hb : ExpansionBound data s t D)
    (hk : supportRegion data s k H ⊆ interior O) (L : ℝ)
    (hε : 0 < ε) (hε' : ε ≤ 1/8) (hl : t < k-6*ε) (hδ : 0 < δ) (n : ℕ) :
    ∃ f ν m z, Layer data s k I O D H f ν m z L ε δ n := by
  let : LocallyCompactSpace M := Manifold.locallyCompact_of_finiteDimensional (𝓡∂ 3)
  have ho : IsOpen ((𝓡∂ 3).interior M) := (𝓡∂ 3).isOpen_interior (n:=∞) (by simp)
  obtain ⟨T,hT,hbt,hti⟩ := exists_compact_between h.compact ho h.free
  obtain ⟨S,hS,hts,hsi⟩ := exists_compact_between hT ho hti
  let E := supportRegion data s k H
  have hc : D ⊆ interior E :=
    strict_inside (by linarith : t < k) hd.isClosed hb (h.wall.trans (interior_mono h.fits))
      (h.front hd)
  obtain ⟨U,hU,hdu,hu⟩ := support_clearance data _ _ _ _ _ hl hd hb (h.front hd) hc
  let V := U ∩ interior E
  have hv : Disjoint V Eᶜ := Set.disjoint_left.mpr fun _ hv hq => hq (interior_subset hv.2)
  have ha : band I O ∩ D ⊆ V ∩ interior T :=
    fun _ hp => ⟨⟨hdu hp.2,hc hp.2⟩,hbt hp.1⟩
  have hr : frontier O ⊆ Eᶜ ∩ interior T :=
    fun _ hp => ⟨fun he => hp.2 (hk he),hbt (h.rim hp)⟩
  obtain ⟨f,F,ν,m,z,hh,hi,hp,hF,hF'⟩ :=
    pinned_belt (data.affineSecondFundamental (-s) (k/2)) e hS hsi hT hts
      (h.compact.inter hd) (h.outer.of_isClosed_subset isClosed_frontier h.outer.isClosed.frontier_subset) (hU.inter isOpen_interior)
      (supportRegion_closed _ _ _ _).isOpen_compl ha hr hv (-4*ε) L hε hδ n
  exact ⟨f,ν,m,z,release h hε hε' hh (hbt.trans interior_subset) hi hp
    (fun p he => hF p (not_not.mpr he)) hF'
    (fun K hK hdk hlk => inter_subset_left.trans (hu K hK hdk hlk))⟩

end AMOuter
end JSPPenrose.FixedProfileJet.ExhaustionData
