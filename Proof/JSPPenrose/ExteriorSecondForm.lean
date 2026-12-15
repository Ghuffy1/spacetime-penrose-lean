import JSPPenrose.ExteriorTwoPoint

/-! Elementary three-dimensional estimates for symmetric bilinear forms in the Euclidean frame. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000
namespace JSPPenrose.FixedProfileJet.Exterior
open Set Filter Metric Matrix Elliptic CoupledWarp AsymptoticEnd
open scoped Topology ContDiff RealInnerProductSpace Matrix.Norms.Elementwise

open EllipticPdes.Sobolev CompactFlatHessian

def formEntry (H : SecondForm) (i j : SpatialIndex) :=
  H (spatialDirection i) (spatialDirection j)

def diagSum (H : SecondForm) := ∑ i, formEntry H i i

def contract (A : CovariantTensor) (H : SecondForm) :=
  ∑ i, ∑ j, A i j * formEntry H i j

theorem grid_bound {f : SpatialIndex → SpatialIndex → ℝ} {a : ℝ}
    (h : ∀ i j, |f i j| ≤ a) : |∑ i, ∑ j, f i j| ≤ 9*a := by
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  have hb (i : SpatialIndex) : |∑ j, f i j| ≤ ∑ _j : SpatialIndex, a :=
    (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ => h i j)
  refine (Finset.sum_le_sum (s:=Finset.univ) (fun i _ => hb i)).trans_eq ?_
  simp [SpatialIndex]
  ring

theorem unit_direction (i : SpatialIndex) : ‖spatialDirection i‖ = 1 := by
  simp [spatialDirection,PiLp.norm_single]

theorem form_entries {X : SecondForm} {k b : ℝ}
    (hs : ∀ u v, X u v = X v u) (hk : 0 ≤ k)
    (hu : ∀ v, X v v ≤ k * ‖v‖^2) (hl : ∀ i, -b ≤ formEntry X i i) (i j : SpatialIndex) :
    |formEntry X i j| ≤ 2*k+b := by
  let u := spatialDirection i
  let v := spatialDirection j
  have h1 : ‖u‖ = 1 := unit_direction _
  have h2 : ‖v‖ = 1 := unit_direction _
  have hp : X (u+v) (u+v) ≤ k*2^2 := (hu _).trans
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _)
      ((norm_add_le u v).trans (by rw [h1,h2]; norm_num)) _) hk)
  have hm : X (u-v) (u-v) ≤ k*2^2 := (hu _).trans
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _)
      ((norm_sub_le u v).trans (by rw [h1,h2]; norm_num)) _) hk)
  simp only [map_add,map_sub,add_apply,sub_apply,hs v u] at hp hm
  have a : -b ≤ X u u := hl i
  have c : -b ≤ X v v := hl j
  change |X u v| ≤ _
  exact abs_le.mpr ⟨by linarith only [a,c,hm],by linarith only [a,c,hp]⟩

theorem contract_bound {A : CovariantTensor} {X : SecondForm} {k b : ℝ}
    (ha : ∀ i j, |A i j| ≤ k) (hx : ∀ i j, |formEntry X i j| ≤ b) :
    |contract A X| ≤ 9 * (k*b) := by
  apply grid_bound
  intro i j
  rw [abs_mul]
  exact mul_le_mul (ha i j) (hx i j) (abs_nonneg _) ((abs_nonneg _).trans (ha i j))

theorem decompose_direction (v : SpatialPoint) : v = ∑ i, v i • spatialDirection i := by
  simpa only [EuclideanSpace.basisFun_apply,EuclideanSpace.basisFun_repr,spatialDirection]
    using ((EuclideanSpace.basisFun SpatialIndex ℝ).sum_repr v).symm

theorem form_unit {X : SecondForm} {b : ℝ} (hx : ∀ i j, |formEntry X i j| ≤ b)
    {v : SpatialPoint} (hv : ‖v‖ = 1) : |X v v| ≤ 9*b := by
  have eq : X v v = ∑ i, ∑ j, v i * (v j * formEntry X i j) := by
    conv_lhs => rw [decompose_direction v]
    simp only [map_sum,map_smul,sum_apply,smul_apply,smul_eq_mul,
      Finset.mul_sum,formEntry]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => mul_left_comm _ _ _
  rw [eq]
  apply grid_bound
  intro i j
  have h (a : SpatialIndex) : |v a| ≤ 1 := (PiLp.norm_apply_le v a).trans_eq hv
  rw [abs_mul,abs_mul]
  exact (mul_le_of_le_one_left (by positivity) (h i)).trans
    ((mul_le_of_le_one_left (by positivity) (h j)).trans (hx i j))

end JSPPenrose.FixedProfileJet.Exterior
