import JSPPenrose.TwinTruncation

/-! Properness of the fold and a compact truncation with room around the common core. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
namespace JSPPenrose.FixedProfileJet.ExhaustionData
open Bundle Manifold MeasureTheory Filter Set Metric
open scoped Topology ContDiff Manifold ENNReal NNReal


open Exterior RestCorrection
variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
    [IsManifold (𝓡∂ 3) ∞ M] {data : SmoothInitialData M}
    {U F V K : Set M} {p q : M}

open SheetDouble
namespace MirrorCollar
variable (D : MirrorCollar data U) {s t : Bool} {z : D.Double} {x : closure U}

local notation "I₃" => (𝓡∂ 3)

open AsymptoticEnd OuterAtlas
variable {e : AsymptoticEnd M} {r b m : ℝ} {y : SpatialPoint}

theorem folded_compact [T2Space M] (hK : IsCompact K) :
    IsCompact (D.folded ⁻¹' K) := by
  let T := K ∩ closure U
  have ht : IsCompact T := hK.inter_right isClosed_closure
  have hi (s : Bool) : IsCompact (D.sectionMap s '' T) :=
    ht.image_of_continuousOn ((D.section_continuous s).mono inter_subset_right)
  have he : D.folded ⁻¹' K = D.sectionMap false '' T ∪ D.sectionMap true '' T := by
    ext z
    constructor
    · intro hz
      have hv : D.folded z ∈ T := ⟨hz,D.fold_mem z⟩
      have hh : z ∈ closedSide U false ∪ closedSide U true :=
        (side_closed_union U false).symm.subset (mem_univ z)
      exact hh.imp (fun h => ⟨_,hv,D.place_project h⟩) (fun h => ⟨_,hv,D.place_project h⟩)
    rintro (⟨p,hp,rfl⟩|⟨p,hp,rfl⟩)
    · change project U (D.place false p) ∈ K
      rw [D.project_place _ hp.2]
      exact hp.1
    change project U (D.place true p) ∈ K
    rw [D.project_place _ hp.2]
    exact hp.1
  rw [he]
  exact (hi false).union (hi true)

variable [T2Space M] (hr : e.radius ≤ r) (ht : e.outerTail r ⊆ U)

include ht in
theorem twin_room [ConnectedSpace M] {base : SmoothInitialData M} (h : RestExterior base e m) :
    ∃ b > r, ((D.twin hr false).chart.source ∪ (D.twin hr true).chart.source)ᶜ ⊆
      _root_.interior (twoEndTruncation (D.twin hr false) (D.twin hr true) b b) ∧
      IsCompact (twoEndTruncation (D.twin hr false) (D.twin hr true) b b) := by
  let : LocallyCompactSpace M := Manifold.locallyCompact_of_finiteDimensional (𝓡∂ 3)
  have hc (a : ℝ) (ha : r ≤ a) : IsCompact (e.outerTail a)ᶜ :=
    e.isCompact_compl_outerTail base h.decay (h.boundary.mono e.boundary_subset) (hr.trans ha)
  obtain ⟨T,hT,hcT,_⟩ := exists_compact_between (hc r le_rfl) isOpen_univ (subset_univ _)
  obtain ⟨t,_,he⟩ := e.exists_radius_avoiding_compact base h.decay hT
  obtain ⟨b,hb⟩ := exists_gt (max r t)
  have hrb := (le_max_left _ _).trans_lt hb
  have htb := (le_max_right _ _).trans_lt hb
  have hu : T ⊆ (e.outerTail b)ᶜ := by
    rintro _ hp ⟨y,hy,rfl⟩
    exact he _ (htb.trans hy) hp
  refine ⟨b,hrb,?_⟩
  rw [D.twin_core hr ht,D.twin_truncation hr ht hrb.le]
  refine ⟨?_,D.folded_compact (hc b hrb.le)⟩
  exact (preimage_mono hcT).trans ((isOpen_interior.preimage D.folded.continuous).subset_interior_iff.mpr
    (preimage_mono (interior_subset.trans hu)))

end MirrorCollar

end JSPPenrose.FixedProfileJet.ExhaustionData
