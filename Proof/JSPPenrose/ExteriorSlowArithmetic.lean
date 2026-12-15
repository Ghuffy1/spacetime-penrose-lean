import JSPPenrose.ExteriorSlowScaling
import JSPPenrose.ExteriorSlowProducts

/-! Addition of decay orders for products, with a normalized derivative at the same scale. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000
namespace JSPPenrose.FixedProfileJet.Exterior
open Set Filter Metric Matrix Elliptic CoupledWarp AsymptoticEnd
open scoped Topology ContDiff RealInnerProductSpace Matrix.Norms.Elementwise

open EllipticPdes.Sobolev CompactFlatHessian Bornology

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  {d : SpatialPoint → ℝ} {p q : ℝ}
variable {f : SpatialPoint → E} {g : SpatialPoint → F}
  {a : E} {b : F}

theorem SlowRate.lower (h : SlowRate d p f) (hs : q < p) : SlowRate d q f := by
  have hw : Tendsto (fun x : SpatialPoint => ‖x‖^(q-p)) (cocompact SpatialPoint) (𝓝 0) := by
    rw [show q-p = -(p-q) by ring]
    exact radial_zero (sub_pos.mpr hs)
  have hh := (SlowJet.center hw).smul h.jet
  rw [smul_zero] at hh
  apply hh.congr
  filter_upwards [tendsto_norm_cocompact_atTop.eventually_gt_atTop 0] with x hx
  exact Eventually.of_forall fun y => by dsimp only; rw [smul_smul,← Real.rpow_add hx,sub_add_cancel]

theorem SlowRate.plus {u : SpatialPoint → E} (h : SlowRate d p f) (k : SlowRate d p u) :
    SlowRate d p (fun x => f x + u x) := by
  simpa only [SlowRate,smul_add,add_zero] using h.jet.add k.jet

theorem SlowRate.minus {u : SpatialPoint → E} (h : SlowRate d p f) (k : SlowRate d p u) :
    SlowRate d p (fun x => f x - u x) := by
  simpa only [SlowRate,smul_sub,sub_zero] using h.jet.sub k.jet

theorem SlowRate.scale {s : SpatialPoint → ℝ} {t : ℝ} (k : SlowRate d p f)
    (h : SlowJet d (fun _ => s) t) : SlowRate d p (fun x => s x • f x) := by
  have hh := h.smul k.jet
  rw [smul_zero] at hh
  apply hh.congr
  exact Eventually.of_forall fun x => Eventually.of_forall fun y => smul_comm _ _ _

theorem SlowRate.multiply {s : SpatialPoint → ℝ}
    (h : SlowRate d p s) (k : SlowRate d q f) : SlowRate d (p+q) (fun x => s x • f x) := by
  have hh := h.jet.smul k.jet
  rw [smul_zero] at hh
  apply hh.congr
  filter_upwards [tendsto_norm_cocompact_atTop.eventually_gt_atTop 0] with x hx
  exact Eventually.of_forall fun y => by
    simp only [smul_eq_mul,smul_smul,Real.rpow_add hx]
    rw [mul_right_comm]

theorem SlowRate.mul {s t : SpatialPoint → ℝ} (h : SlowRate d p s) (k : SlowRate d q t) :
    SlowRate d (p+q) (fun x => s x * t x) := h.multiply k

theorem SlowRate.left {s t : SpatialPoint → ℝ} {z : ℝ} (k : SlowRate d p t)
    (h : SlowJet d (fun _ => s) z) : SlowRate d p (fun x => s x * t x) := k.scale h

theorem SlowRate.right {s t : SpatialPoint → ℝ} {z : ℝ} (k : SlowRate d p t)
    (h : SlowJet d (fun _ => s) z) : SlowRate d p (fun x => t x * s x) := by
  exact (k.left h).congr (Eventually.of_forall fun _ => mul_comm _ _)

theorem SlowRate.div {s t : SpatialPoint → ℝ} {z : ℝ} (k : SlowRate d p t)
    (h : SlowJet d (fun _ => s) z) (hz : z ≠ 0) : SlowRate d p (fun x => t x / s x) := by
  simpa only [div_eq_mul_inv] using k.right
    (h.map (u:=fun x => x⁻¹) (contDiffAt_id.inv hz))

theorem slow_sum {ι : Type*} [Fintype ι] {u : ι → SpatialPoint → E}
    (h : ∀ i, SlowRate d p (u i)) : SlowRate d p (fun x => ∑ i, u i x) := by
  have hh := SlowJet.pi (t:=fun _ => (0:E)) (fun i => (h i).jet)
  have hf : ContDiff ℝ 1 (fun z : ι → E => ∑ i, z i) :=
    ContDiff.sum fun i _ => contDiff_apply ℝ (fun _ : ι => E) i
  simpa only [SlowRate,Finset.smul_sum,Finset.sum_const_zero] using hh.map hf.contDiffAt

theorem slow_pi {ι : Type*} [Fintype ι] {u : ι → SpatialPoint → E}
    (h : ∀ i, SlowRate d p (u i)) : SlowRate d p (fun x i => u i x) :=
  SlowJet.pi (t:=fun _ => (0:E)) (fun i => (h i).jet)

end JSPPenrose.FixedProfileJet.Exterior
