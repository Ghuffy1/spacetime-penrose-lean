import JSPPenrose.BrayExamplePolar
import JSPPenrose.BrayExampleNullRank
import JSPPenrose.KruskalOriginalRigidity

/-! The local exterior metric in a Schwarzschild realization agrees
with the double-null quadratic form. Thus the null-coordinate rank
obstruction applies to any compact component in the interior. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1300000
set_option synthInstance.maxHeartbeats 120000
namespace JSPPenrose.FixedProfileJet.ExhaustionData.SchwarzExample
open Bundle Manifold MeasureTheory Filter Set Metric
open scoped Topology ContDiff Manifold ENNReal NNReal RealInnerProductSpace
local notation "V" => SpatialPoint
local notation "W" => EuclideanSpace ℝ (Fin 2)
local notation "I₃" => 𝓡∂ 3
local notation "δ" => mvfderiv (I:=𝓡∂ 3)


open Robinson SchwarzschildGraph
variable {X : Type*} [TopologicalSpace X] [ChartedSpace (EuclideanHalfSpace 3) X]
    [IsManifold (𝓡∂ 3) ∞ X]

namespace Polar
variable {m : ℝ} {z : V} {H : V → ℝ}

def event (m : ℝ) (H : V → ℝ) (y : V) :=
  Kruskal.event m (lapse m y) (H y) (direction y)

theorem graph_event (hm : 0 < m) (hz : z ∈ exterior m) (H : V → ℝ) :
    Patch.graphPoint m H z = event m H z := by
  rw [Patch.graphPoint,lapse_sq hm hz]
  exact Kruskal.event_eq hm (lapse_pos hm hz) (lapse_lt hm hz) _ _

theorem event_reg (hm : 0 < m) (hz : z ∈ exterior m) (hh : DifferentiableAt ℝ H z) :
    DifferentiableAt ℝ (event m H) z := by
  have hw := ((Kruskal.weight_smooth (lapse_lt hm hz)).differentiableAt (by simp)).comp z
    (lapse_reg hm hz)
  have ha := (smooth_direction (norm_pos_iff.mp (exterior_pos hm hz))).differentiableAt (by simp)
  exact ((hw.mul (hh.const_mul (-kappa m)).exp).neg.prodMk
    (hw.mul (hh.const_mul (kappa m)).exp)).prodMk ha

theorem null_metric (hm : 0 < m) (hz : z ∈ exterior m) (hh : DifferentiableAt ℝ H z)
    (v : V) :
    Kruskal.square m (lapse m z ^ 2) (fderiv ℝ (event m H) z v) =
      SchwarzschildGraph.metric m z (fderiv ℝ (SchwarzschildGraph.graph H) z v)
        (fderiv ℝ (SchwarzschildGraph.graph H) z v) := by
  have ha := (smooth_direction (norm_pos_iff.mp (exterior_pos hm hz))).differentiableAt (by simp)
  rw [Kruskal.square_curve hm (lapse_pos hm hz) (lapse_lt hm hz) (lapse_reg hm hz)
    hh ha (event_reg hm hz hh) EventuallyEq.rfl v, SchwarzschildGraph.graph_metric hh,
    real_inner_self_eq_norm_sq, metric_coeff hm hz, lapse_sq hm hz]
  ring

theorem exterior_spacelike {d : SmoothInitialData X} {A : X → Kruskal.Space} {p : X}
    (hm : 0 < m) (hp : Patch.AtExterior d m A p) :
    ∃ N, ∀ v : SpatialTangent p, d.metric.inner p v v = Kruskal.square m N (δ A p v) := by
  obtain ⟨c,H,hc,hz,hs,_,he,hg⟩ := hp
  have hh := hs.differentiableAt (by simp)
  have ht : A =ᶠ[𝓝 p] event m H ∘ c := by
    have ho : IsOpen (exterior m) := isOpen_lt continuous_const continuous_norm
    filter_upwards [he,hc.reg.continuousAt (ho.mem_nhds hz)] with q hq hq'
    exact hq.trans (graph_event hm hq' H)
  refine ⟨lapse m (c p)^2,fun v => ?_⟩
  have hv : δ A p v = fderiv ℝ (event m H) (c p) (Patch.diff c p v) := by
    have h : δ A p v = δ (event m H ∘ c) p v := by
      rw [mvfderiv,mvfderiv,ht.mfderiv_eq]
      rfl
    exact h.trans (NullRank.rate (hc.reg.mdifferentiableAt (by simp))
      (event_reg hm hz hh).hasFDerivAt v)
  rw [hv,null_metric hm hz hh]
  exact (hg v v).1

theorem no_compact_realization {K : Set X} (hk : IsCompact K) (ho : IsOpen K)
    (hn : K.Nonempty) (hi : K ⊆ (I₃).interior X)
    {d : SmoothInitialData X} {A : X → Kruskal.Space} (ha : Patch.Realizes d m A) : False := by
  refine NullRank.no_compact_spacelike hk ho hn hi (A:=A)
    (fun p _ => (ha.regular p).mdifferentiableAt (by simp))
    (fun p hp => (ha.region p (hi hp)).2.2) ?_
  intro p hp
  obtain ⟨N,hN⟩ := exterior_spacelike ha.mass (ha.interior p (hi hp))
  refine ⟨16*m^2 / horizonFactor N ^ 2, radiusOfNorm m N, fun v hv => ?_⟩
  exact (d.metric.pos p v hv).trans_eq (hN v)

end Polar

namespace Base

theorem no_kruskal (B : Base X) (h : B.Cᶜ.Nonempty) (m : ℝ) :
    ¬ ∃ A, Robinson.Patch.Realizes B.d m A := by
  rintro ⟨A,ha⟩
  have hk : IsCompact B.Cᶜ := B.e.compactSet_isCompact.of_isClosed_subset
    B.clopen.isOpen.isClosed_compl (by rw [B.core]; exact subset_union_right)
  have hi : B.Cᶜ ⊆ (I₃).interior X := by
    intro p hp
    by_contra hn
    have hb : p ∈ (I₃).boundary X := ((I₃).isBoundaryPoint_iff_not_isInteriorPoint p).mpr hn
    rw [B.boundary] at hb
    exact hp hb.1
  exact Polar.no_compact_realization hk B.clopen.isClosed.isOpen_compl h hi ha

end Base

end JSPPenrose.FixedProfileJet.ExhaustionData.SchwarzExample
