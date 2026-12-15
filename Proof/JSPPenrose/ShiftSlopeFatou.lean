import JSPPenrose.ShiftEnergyMorrey
import JSPPenrose.WeakCompactHessian
import Mathlib.Analysis.Calculus.LineDeriv.Basic

/-! Pass from uniform difference quotient energy to classical second derivatives on any open side of the chart. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1300000
namespace JSPPenrose.CompactFlatHessian
open MeasureTheory Metric Filter Set
open EllipticPdes.Sobolev EllipticPdes.Regularity JSPPenrose.NonlinearEvans
open scoped Topology ContDiff RealInnerProductSpace ENNReal NNReal Matrix.Norms.Elementwise

theorem component_fatou (D : Set SpatialPoint) (V : ℕ → SpatialPoint → SpatialPoint)
    (j : SpatialIndex) (f : SpatialPoint → ℝ) (B : ℝ) (hb : 0 ≤ B)
    (hm : AEStronglyMeasurable f (volume.restrict D))
    (mem : ∀ n, MemLp (V n) 2 (volume.restrict D))
    (en : ∀ n, (∫ x in D, ‖V n x‖^2) ≤ B)
    (lim : ∀ᵐ x ∂volume.restrict D, Tendsto (fun n => V n x j) atTop (𝓝 (f x))) :
    IntegrableOn (fun x => (f x)^2) D volume ∧ (∫ x in D, (f x)^2) ≤ B := by
  have hv (n : ℕ) : AEStronglyMeasurable (fun x => (V n x j)^2) (volume.restrict D) :=
    ((PiLp.continuous_apply 2 (fun _ : SpatialIndex => ℝ) j).comp_aestronglyMeasurable
      (mem n).aestronglyMeasurable).pow 2
  have b : (∫⁻ x in D, ENNReal.ofReal ((f x)^2)) ≤ ENNReal.ofReal B := by
    calc
      _ = ∫⁻ x in D, liminf (fun n => ENNReal.ofReal ((V n x j)^2)) atTop := by
        apply lintegral_congr_ae
        exact lim.mono fun x hx => ((ENNReal.continuous_ofReal.tendsto _).comp (hx.pow 2)).liminf_eq.symm
      _ ≤ _ := lintegral_liminf_le' fun n => (hv n).aemeasurable.ennreal_ofReal
      _ ≤ _ := by
        apply liminf_le_of_frequently_le'
        apply Filter.Eventually.frequently
        apply Eventually.of_forall
        intro n
        have m := (memLp_two_iff_integrable_sq_norm (mem n).aestronglyMeasurable).mp (mem n)
        refine le_trans ?_ (ENNReal.ofReal_le_ofReal (en n))
        rw [ofReal_integral_eq_lintegral_ofReal m (Eventually.of_forall fun x => sq_nonneg _)]
        apply lintegral_mono
        intro x
        apply ENNReal.ofReal_le_ofReal
        rw [← sq_abs,← Real.norm_eq_abs]
        exact pow_le_pow_left₀ (norm_nonneg _) (PiLp.norm_apply_le _ _) 2
  have nn : 0 ≤ᵐ[volume.restrict D] (fun x => (f x)^2) :=
    Eventually.of_forall fun x => sq_nonneg _
  have hi : Integrable (fun x => (f x)^2) (volume.restrict D) := (lintegral_ofReal_ne_top_iff_integrable (hm.pow 2) nn).mp
    (ne_of_lt (lt_of_le_of_lt b ENNReal.ofReal_lt_top))
  rw [← ofReal_integral_eq_lintegral_ofReal hi nn] at b
  exact ⟨hi,(ENNReal.ofReal_le_ofReal_iff hb).mp b⟩

def classicalSecond (u : SpatialPoint → ℝ) (j i : SpatialIndex) : SpatialPoint → ℝ :=
  partialD i (partialD j u)

theorem second_shift_limit {D : Set SpatialPoint} (hd : IsOpen D) {u : SpatialPoint → ℝ}
    (hu : ContDiffOn ℝ 2 u D) (j i : SpatialIndex) :
    ContinuousOn (classicalSecond u j i) D ∧
    ∀ x ∈ D, Tendsto (fun t : ℝ => shiftSlope u i t x j) (𝓝[≠] 0) (𝓝 (classicalSecond u j i x)) := by
  have hp : ContDiffOn ℝ 1 (partialD j u) D :=
    (hu.fderiv_of_isOpen hd (by norm_num : (1 : ℕ∞ω) + 1 ≤ 2)).clm_apply
      (contDiffOn_const : ContDiffOn ℝ 1 (fun _ : SpatialPoint => EuclideanSpace.single j (1:ℝ)) D)
  refine ⟨(hp.continuousOn_fderiv_of_isOpen hd le_rfl).clm_apply
    (continuousOn_const : ContinuousOn (fun _ : SpatialPoint => EuclideanSpace.single i (1:ℝ)) D),?_⟩
  intro x hx
  have h := (((hp.contDiffAt (hd.mem_nhds hx)).differentiableAt one_ne_zero).hasFDerivAt.hasLineDerivAt
    (EuclideanSpace.single i (1:ℝ))).tendsto_slope_zero
  have he (t : ℝ) : shiftSlope u i t x j =
      t⁻¹ • (partialD j u (x + t • EuclideanSpace.single i (1:ℝ)) - partialD j u x) := by
    simp only [shiftSlope,PiLp.smul_apply,PiLp.sub_apply,gradient_coordinate_apply,partialD_eq_partialDerivative,hshift]
  simp_rw [he]
  exact h

end JSPPenrose.CompactFlatHessian
