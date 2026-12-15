/-
Copyright (c) 2026 Alejandro Soto Franco. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alejandro Soto Franco

Adapted from Regularity/Local/InteriorH2.lean at EllipticPDE commit
c47acceaf985f59e1cf3257ffea077a73ea99dae. The coefficient hypothesis is
weakened to IsLipCoeff, using the weak derivative constructed by
Regularity/CoeffLipWeakGrad.lean from the same commit.
-/

module

public import EllipticPdes.Regularity.Local.InteriorH2
public import EllipticPdes.Regularity.CoeffLipWeakGrad

/-!
Local H2 regularity holds for uniformly elliptic Lipschitz principal
coefficients. The cutoff reduction consumes their bounded weak gradient.
The estimate has one constant before the solution and the datum.
-/

@[expose] public section

open MeasureTheory Filter Topology
open scoped RealInnerProductSpace

noncomputable section

namespace EllipticPdes.Regularity

open EllipticPdes.Sobolev EllipticPdes.Embedding EllipticPdes.Extension

theorem interior_H2_estimate_W12_of_isLipCoeff {n : ℕ} (Op : FullEllipticOp (n + 1))
    {Ω : Set (EuclideanSpace ℝ (Fin (n + 1)))} (hΩo : IsOpen Ω)
    (hA : IsLipCoeff Op.toEllipticCoeff)
    {V : Set (EuclideanSpace ℝ (Fin (n + 1)))} (hVc : IsCompact V) (hVΩ : V ⊆ Ω) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (U : H1amb Ω) (f : L2D Ω), IsLocalWeakSolution Op Ω U f →
      ∀ k i : Fin (n + 1), ∃ wki : Lp ℝ 2 (volume.restrict V),
        HasWeakDerivOn V k
            (restrictL2 (Ω := V) (extendL2 hΩo.measurableSet (U i.succ))) wki ∧
          ‖wki‖ ≤ C * (‖f‖ + ‖U 0‖) := by
  classical
  let D : CoeffWeakGrad Op.toEllipticCoeff := hA.toIsWkInftyCoeff.coeffWeakGrad
  have hΩm : MeasurableSet Ω := hΩo.measurableSet
  have hVm : MeasurableSet V := hVc.isClosed.measurableSet
  obtain ⟨η, hη, hη1, -⟩ := exists_isTestFn_one_nhdsSet_of_isCompact hVc hΩo hVΩ
  obtain ⟨ζ, hζ, hζ1, -⟩ := exists_isTestFn_one_nhdsSet_of_isCompact hη.2.1 hΩo hη.2.2
  have hζη : Set.EqOn ζ 1 (tsupport η) := fun x hx => hζ1.self_of_nhdsSet x hx
  obtain ⟨C, hC0, hC⟩ := interior_H2_estimate Op hΩm hΩo hA hVc hVΩ
  obtain ⟨K, hK0, hK⟩ := exists_norm_redDatum_le Op D hη
  obtain ⟨Cg, hCg0, hCg⟩ := exists_norm_mulTest_grad_le Op hΩo hζ
  set Mη : ℝ := hη.supNorm
  have hMη : 0 ≤ Mη := hη.supNorm_nonneg
  refine ⟨C * (K * (1 + (n + 1) * Cg) + Mη),
    mul_nonneg hC0 (add_nonneg (mul_nonneg hK0 (by positivity)) hMη),
    fun U f hsol k i => ?_⟩
  set W : H01 Ω := ⟨cutoffMul hη U, cutoffMul_mem_H01_of_mem_W12 hΩo hη hsol.1⟩ with hWdef
  obtain ⟨wki, hwd, hbd⟩ := hC W (redDatum Op D hη U f)
    (reduction_weakForm Op D hη hΩo hsol) k i
  have hid := restrictL2_extendL2_cutoffMul hΩm hVm hVΩ hη hη1 U i.succ
  refine ⟨wki, hid ▸ hwd, ?_⟩
  have hW0 : ‖(W : H1amb Ω) 0‖ ≤ Mη * ‖U 0‖ := by
    change ‖(cutoffMul hη U) 0‖ ≤ _
    rw [cutoffMulOn_apply_zero]
    exact norm_mulTest_le_supNorm hη _
  have hf0 := norm_nonneg f
  have hU0 := norm_nonneg (U 0)
  have hG : ∑ j : Fin (n + 1), ‖mulTest hζ (U j.succ)‖ ≤ (n + 1) * Cg * (‖f‖ + ‖U 0‖) := by
    calc ∑ j : Fin (n + 1), ‖mulTest hζ (U j.succ)‖
        ≤ ∑ _j : Fin (n + 1), Cg * (‖f‖ + ‖U 0‖) :=
          Finset.sum_le_sum fun j _ => hCg U f hsol j
      _ = (n + 1) * Cg * (‖f‖ + ‖U 0‖) := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
          push_cast; ring
  have hF : ‖redDatum Op D hη U f‖
      ≤ K * (1 + (n + 1) * Cg) * (‖f‖ + ‖U 0‖) := by
    refine (hK hζ hζη U f).trans ?_
    have h := mul_le_mul_of_nonneg_left hG hK0
    nlinarith [h, mul_nonneg hK0 hU0]
  have h1 := norm_nonneg (restrictL2 (Ω := V) (extendL2 hΩm ((W : H1amb Ω) i.succ)))
  have h2 := norm_nonneg (restrictL2 (Ω := V) (extendL2 hΩm ((W : H1amb Ω) 0)))
  calc ‖wki‖ ≤ C * (‖redDatum Op D hη U f‖ + ‖(W : H1amb Ω) 0‖) := by linarith
    _ ≤ C * (K * (1 + (n + 1) * Cg) * (‖f‖ + ‖U 0‖) + Mη * ‖U 0‖) :=
        mul_le_mul_of_nonneg_left (add_le_add hF hW0) hC0
    _ ≤ C * ((K * (1 + (n + 1) * Cg) + Mη) * (‖f‖ + ‖U 0‖)) :=
        mul_le_mul_of_nonneg_left (by nlinarith [mul_nonneg hMη hf0]) hC0
    _ = C * (K * (1 + (n + 1) * Cg) + Mη) * (‖f‖ + ‖U 0‖) := by ring

end EllipticPdes.Regularity
