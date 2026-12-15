import JSPPenrose.EndRepairSupport
import JSPPenrose.EndRepairGlobal
import JSPPenrose.PreparedRestLimit

/-! Rest replacement from the original strict timelike hypotheses, with no gluing or rest replacement assumption. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 360000
namespace JSPPenrose.RestCorrection
open MeasureTheory Filter Set Metric Asymptotics
open scoped RealInnerProductSpace Matrix.Norms.Elementwise
open scoped Topology ContDiff ENNReal NNReal

universe u
local notation "E" => SpatialPoint
local notation "∂ₑ" => partialDerivative

open scoped Manifold
open AsymptoticEnd

variable {M : Type u} [TopologicalSpace M]
  [ChartedSpace (EuclideanHalfSpace 3) M] [IsManifold (𝓡∂ 3) (⊤ : ℕ∞) M]
  {data : SmoothInitialData M} {e : AsymptoticEnd M}

open Bundle Manifold
variable {u : M → ℝ} {x : E}

open CoordinateInitialData
variable {p : M} {g k : TensorField}

variable {R : ℝ} {G K : Field}

variable {a : IntrinsicTensorField M} {v : E → ℝ}

variable {m A ε c : ℝ}
  (h : EndBand e R)
  (d : ChartRepair (e.metricInCoordinates data) (e.tensorInCoordinates data)
    m A R ε c G K v)

open FixedProfileJet.ExhaustionData

variable [T2Space M] [ConnectedSpace M]
  {Q : ADMCharges (e.metricInCoordinates data) (e.tensorInCoordinates data)}

theorem EndBand.rest (hs : StrictTimelike data e Q)
    (hc : 0 < c) (hc' : c ≤ 1) (hm : 0 < m) (he : 0 < ε) :
    RestExterior (h.repaired d) e (m+2*ε) := by
  have ht := h.repaired_model d hm he
  have hn := hs.boundary.mono e.boundary_subset
  have hi := h.strict d (fun p => sub_pos.mpr (hs.strict p))
  have hd : (h.repaired d).SatisfiesDominantEnergyCondition :=
    fun p => (sub_pos.mp (hi p)).le
  refine ⟨hs.boundary,h.complete d hc hc' hs.complete,ht.end_decay,⟨1,by norm_num,ht.decay 3⟩,
    ht.integrable hn hd,ht.support hn,hi,h.far_margin d he,?_,ht.energy⟩
  obtain ⟨s,hst⟩ := hs.trapped
  exact ⟨s,fun z => h.trapped d (hst z)⟩

theorem rest_replacement (hs : StrictTimelike data e Q) : RestReplacement data e Q.mass := by
  have hd : data.SatisfiesDominantEnergyCondition := fun z => (hs.strict z).le
  obtain ⟨A,c,_,hc,hc',hf⟩ := chart_repair Q hs.decay hs.integrable hd hs.timelike
  obtain ⟨b,_,_,hbm⟩ := plane_realizes Q hs.timelike
  have hm : 0 < Q.mass := hbm ▸ b.positive
  refine ⟨c,hc,?_⟩
  intro l hl L hL η hη
  have he : 0 < η/2 := by positivity
  obtain ⟨R,⟨G,K,v,hr⟩,hb,hi⟩ := ((hf (η/2) he).and (eventual_band hs.decay hL)).exists
  refine ⟨hb.repaired hr,Q.mass+2*(η/2),by linarith,hb.rest hr hs hc hc' hm he,
    hb.repaired_lower hr hc',?_⟩
  intro z hz y
  exact (hb.repaired_core hr (interior_subset (hi hz)) y).trans
    (le_mul_of_one_le_left ((hb.repaired hr).metric_nonneg z y) hl.le)

theorem replaces_strict_ends (e : AsymptoticEnd M) : ReplacesStrictEnds e :=
  fun _ _ hs => rest_replacement hs

theorem after_replacement (hs : MarginalData data e)
    (q : ADMCharges (e.metricInCoordinates data) (e.tensorInCoordinates data))
    (preparation : PreparesRestEnds e) (riemannian : HalfInequality.{u}) :
    penroseAreaRadius data.minimumSmoothEnclosingArea ≤ q.mass ∧
      (0 < penroseAreaRadius data.minimumSmoothEnclosingArea → ‖q.momentum‖ < q.energy) :=
  hs.numerical_reduction q (replaces_strict_ends e) preparation riemannian

end JSPPenrose.RestCorrection
