import JSPPenrose.ConformalLinear
import JSPPenrose.CoupledClassicalEquation

/-! Polarization of the coordinate constraint pairing and the trace reversal term. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000
namespace JSPPenrose.Deformation
open Set Filter Matrix WarpedGraph CoupledWarp CoordinateConformal
open scoped Topology ContDiff Matrix.Norms.Elementwise

def pairing (g A B : CovariantTensor) : ℝ :=
  ∑ i, ∑ j, ∑ k, ∑ l, g⁻¹ i k * g⁻¹ j l * A i j * B k l

def defect (g A : CovariantTensor) : ℝ := pairing g A A - contract g A ^ 2

theorem pairing_comm {g : CovariantTensor} (hg : g.PosDef) (A B : CovariantTensor) :
    pairing g A B = pairing g B A := by
  let f := fun i j k l => g⁻¹ i k * g⁻¹ j l * A i j * B k l
  have he : (∑ i, ∑ j, ∑ k, ∑ l, f i j k l) = ∑ k, ∑ l, ∑ i, ∑ j, f i j k l := by
    calc
      _ = ∑ i, ∑ k, ∑ j, ∑ l, f i j k l := Finset.sum_congr rfl fun _ _ => Finset.sum_comm
      _ = ∑ k, ∑ i, ∑ j, ∑ l, f i j k l := Finset.sum_comm
      _ = ∑ k, ∑ i, ∑ l, ∑ j, f i j k l :=
        Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => Finset.sum_comm
      _ = _ := Finset.sum_congr rfl fun _ _ => Finset.sum_comm
  apply he.trans
  unfold pairing f
  refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ =>
    Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rw [hg.inv.isHermitian.isSymm.apply i k,hg.inv.isHermitian.isSymm.apply j l]
  ring

theorem pairing_sub (g A B C : CovariantTensor) :
    pairing g (A-B) C = pairing g A C - pairing g B C := by
  simp only [pairing,Matrix.sub_apply,mul_sub,sub_mul,Finset.sum_sub_distrib]

theorem pairing_smul (g A B : CovariantTensor) (r : ℝ) :
    pairing g (r • A) B = r * pairing g A B := by
  unfold pairing
  simp only [Matrix.smul_apply,smul_eq_mul,Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ =>
    Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

theorem contract_sub (g A B : CovariantTensor) :
    contract g (A-B) = contract g A - contract g B := by
  simp only [contract,Matrix.sub_apply,mul_sub,Finset.sum_sub_distrib]

theorem metric_tensor_pairing (base tensor : CovariantTensor) (hpositive : base.PosDef) :
    (∑ first, ∑ second, ∑ row, ∑ column,
      base⁻¹ first row * base⁻¹ second column * base first second * tensor row column) =
      ∑ row, ∑ column, base⁻¹ row column * tensor row column := by
  let inverse := base⁻¹
  have hsym := hpositive.inv.isHermitian.isSymm
  have hcancel (row column : SpatialIndex) :
      (∑ first, ∑ second, inverse first row * inverse second column * base first second) =
        inverse row column := by
    calc
      _ = ∑ first, inverse first row * (∑ second, base first second * inverse second column) := by
        simp only [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro first _
        apply Finset.sum_congr rfl
        intro second _
        ring
      _ = ∑ first, inverse first row * (1 : CovariantTensor) first column := by
        apply Finset.sum_congr rfl
        intro first _
        rw [show (∑ second, base first second * inverse second column) =
          (1 : CovariantTensor) first column from
            congrArg (fun matrix : CovariantTensor => matrix first column)
              (Matrix.mul_nonsing_inv base ((Matrix.isUnit_iff_isUnit_det _).mp hpositive.isUnit))]
      _ = inverse column row := by simp [Matrix.one_apply]
      _ = inverse row column := hsym.apply row column
  calc
    _ = ∑ row, ∑ column, (∑ first, ∑ second,
        inverse first row * inverse second column * base first second) * tensor row column := by
      simp only [Finset.sum_mul]
      calc
        _ = ∑ first, ∑ row, ∑ second, ∑ column,
            inverse first row * inverse second column * base first second * tensor row column := by
          apply Finset.sum_congr rfl
          intro first _
          rw [Finset.sum_comm]
        _ = ∑ row, ∑ first, ∑ second, ∑ column,
            inverse first row * inverse second column * base first second * tensor row column :=
          Finset.sum_comm
        _ = _ := by
          apply Finset.sum_congr rfl
          intro row _
          calc
            _ = ∑ first, ∑ column, ∑ second,
                inverse first row * inverse second column * base first second * tensor row column := by
              apply Finset.sum_congr rfl
              intro first _
              rw [Finset.sum_comm]
            _ = _ := Finset.sum_comm
    _ = _ := by simp only [hcancel]; rfl

theorem pairing_metric {g : CovariantTensor} (hg : g.PosDef) (A : CovariantTensor) :
    pairing g g A = contract g A := metric_tensor_pairing g A hg

theorem polarization {g : CovariantTensor} (hg : g.PosDef) (K A : CovariantTensor) :
    defect g (K-A) =
      defect g K + defect g A - 2 * pairing g (K - contract g K • g) A := by
  unfold defect
  rw [pairing_sub,pairing_comm hg K (K-A),pairing_comm hg A (K-A),
    pairing_sub,pairing_sub,pairing_sub,pairing_smul,pairing_metric hg,
    pairing_comm hg A K,contract_sub]
  ring

end JSPPenrose.Deformation
