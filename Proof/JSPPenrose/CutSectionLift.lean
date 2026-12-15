import JSPPenrose.CutRecordsAE
import JSPPenrose.CutSectionDistance

/-! Pulling a minimizing sequence back into the ambient problem and recovering its precise volume record. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
namespace JSPPenrose.FixedProfileJet.ExhaustionData
open Bundle Manifold MeasureTheory Filter Set Metric
open scoped Topology ContDiff Manifold ENNReal NNReal

namespace Robinson.Cuts
open AMOuter.Minimum WallExterior
open scoped Classical
variable {X : Type*} [TopologicalSpace X] [T2Space X]
    [ChartedSpace (EuclideanHalfSpace 3) X] [IsManifold (𝓡∂ 3) ∞ X]
    {d D : SmoothInitialData X} {e : AsymptoticEnd X}
attribute [local instance] AMOuter.Minimum.minMeasurable AMOuter.Minimum.minBorel
local notation "C∞" => ContMDiff (𝓡∂ 3) 𝓘(ℝ, ℝ) ∞

namespace Section
variable (P : Section X)
variable {e' : AsymptoticEnd P.Outside} {a : Set P.Outside}
  {x : X} {y : P.Outside}

attribute [local instance 3000] outsideMeasurable outsideBorel

variable {W : CompactExhaustion X} {Z : CompactExhaustion P.Outside}
    [ConnectedSpace X] [ConnectedSpace P.Outside]
    {hb : ((𝓡∂ 3).boundary X).Nonempty} {hk : ((𝓡∂ 3).boundary P.Outside).Nonempty}
    {t : joint d e W} {s : joint (P.data d) e' Z}
open Moments

omit [ConnectedSpace X] in
lemma footprint_transfer (W : CompactExhaustion X) (hd : e.HasRequiredDecay d)
    (hk : ((𝓡∂ 3).boundary P.Outside).Nonempty) (s : joint (P.data d) e' Z) :
    Tendsto (fun p => footprint d W (P.extend hd p)) (Joint.along s)
      (𝓝 (record d W (P.fill (Joint.region hk s)) (P.meas_fill (Joint.measurable hk s)))) := by
  rw [tendsto_pi_nhds]
  intro n
  rw [tendsto_iff_dist_tendsto_zero]
  have hc : IsCompact ((Subtype.val : P.Outside → X) ⁻¹' W n) :=
    P.emb.isCompact_preimage (W.isCompact n)
  refine (Joint.near_region hk s _ hc).congr' (Eventually.of_forall fun p => ?_)
  dsimp only [footprint]
  rw [record_distance]
  exact (P.local_cost d e' p.domain.isCompact.measurableSet (Joint.measurable hk s)
    (W.isCompact n).measurableSet).symm

theorem lift (W : CompactExhaustion X) (hd : e.HasRequiredDecay d)
    (h : (P.data d).minimumSmoothEnclosingArea = d.minimumSmoothEnclosingArea)
    (hb : ((𝓡∂ 3).boundary X).Nonempty) (hk : ((𝓡∂ 3).boundary P.Outside).Nonempty)
    (s : joint (P.data d) e' Z) :
    ∃ u : joint d e W, Joint.region hb u =ᵐ[d.volume] P.fill (Joint.region hk s) := by
  have ha : Tendsto (fun p => (P.extend hd p).area d) (Joint.along s)
      (𝓝 d.minimumSmoothEnclosingArea) := by
    simp_rw [P.extend_area]
    rw [← h]
    exact Joint.area_limit s
  obtain ⟨p,hp⟩ := Joint.sample s (ha.prodMk_nhds (P.footprint_transfer W hd hk s))
  obtain ⟨u,hu,-⟩ := Joint.lift (P := fun n => P.extend hd (p n)) hp.fst_nhds hp.snd_nhds
  refine ⟨u,record_ae W (Joint.measurable hb u) (P.meas_fill (Joint.measurable hk s)) ?_⟩
  exact (Index.eq_record (JointIndex hb u)).trans hu

end Section
end Robinson.Cuts

end JSPPenrose.FixedProfileJet.ExhaustionData
