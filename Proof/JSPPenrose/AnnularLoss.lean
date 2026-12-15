import JSPPenrose.BlendLossLimit

/-! The full nonlinear constraint deficit on the rescaled annulus is uniformly smaller than inverse radius under the stated matching and smallness hypotheses. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 360000
namespace JSPPenrose.RestCorrection
open MeasureTheory Filter Set Metric Asymptotics
open scoped RealInnerProductSpace Matrix.Norms.Elementwise
open scoped Topology ContDiff ENNReal NNReal

local notation "E" => SpatialPoint
local notation "I" => SpatialIndex
local notation "∂ₑ" => partialDerivative

variable {T : Type*} {B : T → ℝ}

variable {R : T → ℝ} {A G H L : Field}

variable {l : Filter T}

variable (d : LinearRepair R B (A-G) (H-L))

def LinearRepair.cost (d : LinearRepair R B (A-G) (H-L)) (t : T) : E → ℝ :=
  loss (zoom (R t) 1 A) (zoom (R t) 1 G) (d.blendedMetric t)
    (zoom (R t) (R t) H) (zoom (R t) (R t) L) (d.blendedTensor t)

theorem LinearRepair.sym_metric (sa : Symmetric A) (sg : Symmetric G) (t : T) :
    Symmetric (d.blendedMetric t) :=
  combine_symmetric (sa.zoomed _ _) (sg.zoomed _ _) (d.metric.symmetric t)

theorem LinearRepair.sym_tensor (sh : Symmetric H) (sl : Symmetric L) (t : T) :
    Symmetric (d.blendedTensor t) :=
  combine_symmetric (sh.zoomed _ _) (sl.zoomed _ _) (d.tensor.symmetric t)

theorem ScaledPair.loss_limit (p : ScaledPair R B A G H L)
    (sa : Symmetric A) (sg : Symmetric G) (sh : Symmetric H) (sl : Symmetric L)
    (hr : Tendsto R l atTop) (hb : Tendsto B l (𝓝 0))
    (hs : Tendsto (fun t => R t * sqScale B t) l (𝓝 0)) :
    Tendsto (fun t : T × E => R t.1 * d.cost t.1 t.2) (windowFilter l) (𝓝 0) := by
  have hi := deviation_limit p.innerMetric p.innerTensor
    (fun _ => sa.zoomed _ _) (fun _ => sh.zoomed _ _) hb hs
  have ho := deviation_limit p.outerMetric p.outerTensor
    (fun _ => sg.zoomed _ _) (fun _ => sl.zoomed _ _) hb hs
  have hd := deviation_limit (p.metric_bounds d) (p.tensor_bounds d)
    (d.sym_metric sa sg) (d.sym_tensor sh sl) hb hs
  have ht := ((((hi.add ho).add hd).add ((p.scalar_loss d hr).div_const 2)).add
    (p.vector_loss d hr))
  simpa only [LinearRepair.cost,loss,mul_add,mul_div_assoc,zero_div,add_zero] using ht

theorem deficit_of_cost {cost : T → E → ℝ} (hr : Tendsto R l atTop)
    (he : Tendsto (fun t : T × E => R t.1 * cost t.1 t.2) (windowFilter l) (𝓝 0))
    {η : ℝ} (hη : 0 < η) :
    ∀ᶠ t in l, ∀ x ∈ window, ∀ v : ℝ, -cost t x ≤ v → -η ≤ R t * v := by
  have ht : ∀ᶠ t : T × E in windowFilter l, R t.1 * cost t.1 t.2 < η :=
    he.eventually (gt_mem_nhds hη)
  filter_upwards [eventually_prod_principal_iff.mp ht,hr.eventually (eventually_ge_atTop 0)]
    with t hu ht0
  intro x hx v hv
  have hl : R t * cost t x < η := hu x hx
  have hm := mul_le_mul_of_nonneg_left hv ht0
  rw [mul_neg] at hm
  exact (neg_le_neg hl.le).trans hm

theorem ScaledPair.deficit (p : ScaledPair R B A G H L)
    (sa : Symmetric A) (sg : Symmetric G) (sh : Symmetric H) (sl : Symmetric L)
    (hr : Tendsto R l atTop) (hb : Tendsto B l (𝓝 0))
    (hs : Tendsto (fun t => R t * sqScale B t) l (𝓝 0)) {η : ℝ} (hη : 0 < η) :
    ∀ᶠ t in l, ∀ x ∈ window,
      0 ≤ margin (restore (zoom (R t) 1 A)) (zoom (R t) (R t) H) x →
      0 ≤ margin (restore (zoom (R t) 1 G)) (zoom (R t) (R t) L) x →
      -η ≤ R t * margin (restore (d.blendedMetric t)) (d.blendedTensor t) x := by
  have ht := deficit_of_cost (cost := d.cost) hr (p.loss_limit d sa sg sh sl hr hb hs) hη
  filter_upwards [ht] with t he
  intro x hx hi ho
  apply he x hx
  unfold LinearRepair.cost
  exact loss_controls (d.blendedMetric t) (d.blendedTensor t) x hi ho

end JSPPenrose.RestCorrection
