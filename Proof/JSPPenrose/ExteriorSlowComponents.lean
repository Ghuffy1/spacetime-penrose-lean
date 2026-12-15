import JSPPenrose.ExteriorSlowArithmetic
import JSPPenrose.ExteriorStateRate
import JSPPenrose.ExteriorSmallProducts

/-! Projection and chain rules for scalar components and matrix-valued coefficients. -/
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

theorem SlowRate.component {ι : Type*} [Fintype ι] {v : SpatialPoint → ι → E}
    (h : SlowRate d p v) (i : ι) : SlowRate d p (fun x => v x i) :=
  h.map (ContinuousLinearMap.proj i)

theorem SlowRate.entry {v : TensorField} (h : SlowRate d p v) (i j : SpatialIndex) :
    SlowRate d p (fun x => v x i j) := h.map (tensorEntryMap i j)

theorem SlowRate.slow (h : SlowRate d p f) (hp : 0 < p) :
    SlowJet d (fun _ => f) 0 := zero_rate.mp (h.lower hp)

theorem SlowRate.diff (h : SlowRate d p f) :
    ∀ᶠ x in cocompact SpatialPoint, DifferentiableAt ℝ f x := by
  filter_upwards [h.jet.diff,tendsto_norm_cocompact_atTop.eventually_gt_atTop 0] with x hx ha
  have hd := hx.const_smul (‖x‖^p)⁻¹
  change DifferentiableAt ℝ ((‖x‖^p)⁻¹ • ‖x‖^p • f) x at hd
  rwa [inv_smul_smul₀ (by positivity : ‖x‖^p ≠ 0)] at hd

structure CoefficientRate (d : SpatialPoint → ℝ) (f : SpatialPoint → E) (a : E) : Prop where
  value : SlowJet d (fun _ => f) a
  slope : ∀ i, SlowRate d (3/2) (fun x => fderiv ℝ f x (spatialDirection i))

theorem CoefficientRate.map (h : CoefficientRate d f a) {T : E → F} (ht : ContDiffAt ℝ 2 T a) :
    CoefficientRate d (T ∘ f) (T a) :=
  ⟨h.value.map (ht.of_le (by norm_num)),
    fun i => SlowRate.chain h.value h.value.diff (h.slope i) ht⟩

theorem CoefficientRate.const (d : SpatialPoint → ℝ) (a : E) :
    CoefficientRate d (fun _ => a) a := by
  refine ⟨SlowJet.constant _ _,fun i => ?_⟩
  unfold SlowRate
  simpa using (SlowJet.constant d (0:E))

theorem CoefficientRate.entry {u : TensorField} {A : CovariantTensor} (h : CoefficientRate d u A)
    (i j : SpatialIndex) : CoefficientRate d (fun x => u x i j) (A i j) :=
  h.map (T:=tensorEntryMap i j) (tensorEntryMap i j).contDiff.contDiffAt

theorem CoefficientRate.scalar {v : SpatialPoint → ℝ} {l : ℝ}
    (h : CoefficientRate d v l) (i : SpatialIndex) : SlowRate d (3/2) (partialD i v) :=
  h.slope i

end JSPPenrose.FixedProfileJet.Exterior
