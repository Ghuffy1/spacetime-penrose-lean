import JSPPenrose.ExteriorSlowComponents

/-! At the critical half-order background decay, connection terms and their first derivatives have vanishing normalized jets. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000
namespace JSPPenrose.FixedProfileJet.Exterior
open Set Filter Metric Matrix Elliptic CoupledWarp AsymptoticEnd
open scoped Topology ContDiff RealInnerProductSpace Matrix.Norms.Elementwise

open EllipticPdes.Sobolev CompactFlatHessian

open Bornology
variable {d f g : SpatialPoint → ℝ} {a : ℝ}

structure ConnectionRate (d f : SpatialPoint → ℝ) : Prop where
  value : SlowRate d (3/2) f
  slope : ∀ i, SlowRate d (3/2) (partialD i f)

theorem ConnectionRate.add (h : ConnectionRate d f) (k : ConnectionRate d g) :
    ConnectionRate d (fun x => f x + g x) := by
  refine ⟨h.value.plus k.value,fun i => ((h.slope i).plus (k.slope i)).congr ?_⟩
  filter_upwards [h.value.diff,k.value.diff] with x hf hg using (grad_add hf hg i).symm

theorem ConnectionRate.sub (h : ConnectionRate d f) (k : ConnectionRate d g) :
    ConnectionRate d (fun x => f x - g x) := by
  refine ⟨h.value.minus k.value,fun i => ((h.slope i).minus (k.slope i)).congr ?_⟩
  filter_upwards [h.value.diff,k.value.diff] with x hf hg
  unfold partialD
  rw [fderiv_fun_sub hf hg]
  rfl

theorem ConnectionRate.multiply (h : CoefficientRate d f a) (k : ConnectionRate d g) :
    ConnectionRate d (fun x => f x * g x) := by
  refine ⟨k.value.left h.value,fun i => ?_⟩
  apply (((h.scalar i).right (k.value.slow (by norm_num))).plus
    ((k.slope i).left h.value)).congr
  filter_upwards [h.value.diff,k.value.diff] with x hf hg using (grad_mul hf hg i).symm

theorem connection_sum {ι : Type*} [Fintype ι] {u : ι → SpatialPoint → ℝ}
    (h : ∀ i, ConnectionRate d (u i)) : ConnectionRate d (fun x => ∑ i, u i x) := by
  refine ⟨slow_sum (fun i => (h i).value),fun j => ?_⟩
  apply (slow_sum (fun i => (h i).slope j)).congr
  filter_upwards [eventually_all.mpr (fun i => (h i).value.diff)] with x hx
  exact (grad_sum hx j).symm

variable {G A : TensorField} {C : CovariantTensor}

theorem gamma_rate (h : CoefficientRate d (fun x => (G x)⁻¹) C)
    (hg : ∀ i j k, ConnectionRate d (partialD i (fun y => G y j k))) (a i j : SpatialIndex) :
    ConnectionRate d (fun x => gamma G x a i j) := by
  have k := connection_sum fun l => ConnectionRate.multiply (h.entry a l)
    (((hg i l j).add (hg j i l)).sub (hg l i j))
  have r := ConnectionRate.multiply (CoefficientRate.const d (2:ℝ)⁻¹) k
  convert r using 1
  ext x
  unfold gamma coordinateChristoffel
  rw [div_eq_inv_mul]
  rfl

theorem connection_rate {B : CovariantTensor} (ha : CoefficientRate d A B)
    (h : CoefficientRate d (fun x => (G x)⁻¹) C)
    (hg : ∀ i j k, ConnectionRate d (partialD i (fun y => G y j k))) (a : SpatialIndex) :
    ConnectionRate d (fun x => connection A G x a) :=
  connection_sum fun i => connection_sum fun j =>
    ConnectionRate.multiply (ha.entry i j) (gamma_rate h hg a i j)

end JSPPenrose.FixedProfileJet.Exterior
