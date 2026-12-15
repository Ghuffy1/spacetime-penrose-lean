module

public import ProfileEstimates.InteriorHeightComparison
public import JSPPenrose.WeakBoundaryNeumann
public import JSPPenrose.CompactNondivergenceCalculus

/-! Recovering the pointwise signed divergence, then the nondivergence operator,
from the original scalar test identity. -/
@[expose] public section
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace JSPPenrose.FixedProfileJet
open Filter Set MeasureTheory Matrix CompactFlatHessian
open EllipticPdes.Sobolev
open scoped Topology ContDiff Matrix.Norms.Elementwise

theorem divergence_from_scalar_tests {U : Set SpatialPoint} (ho : IsOpen U)
    (Q : SpatialPoint → CartesianPoint) (S : SpatialPoint → ℝ)
    (hQ : ContDiffOn ℝ 1 Q U) (hS : ContinuousOn S U)
    (htest : ∀ test : SpatialPoint → ℝ, ContDiff ℝ (⊤ : ℕ∞) test → HasCompactSupport test → tsupport test ⊆ U →
      (∑ k, ∫ y in U, Q y k * partialDerivative k test y) = ∫ y in U, -S y * test y) :
    ∀ y ∈ U, spatialDivergence Q y = S y := by
  have h := HalfSpaceClassicalWeakForm.divergence_eq_of_local_weak_residual ho Q (fun y => -S y) hQ hS.neg
  apply (fun h' y hy => (h h' y hy).trans (neg_neg _))
  intro t ht
  obtain ⟨hd,hc,hs⟩ := ht
  let g := fun (k : SpatialIndex) (y : SpatialPoint) => partialDerivative k t y*Q y k
  have hgi (k : SpatialIndex) : IntegrableOn (g k) U := by
    apply Integrable.integrableOn
    apply integrable_of_tsupport_subset_compact _ (tsupport t) hc
    · exact ((hd.continuous_fderiv (by simp)).clm_apply continuous_const).continuousOn.mul
        (((continuous_apply k).comp_continuousOn hQ.continuousOn).mono hs)
    · intro y hy
      by_contra ho'
      apply hy
      simp [g,partialDerivative,fderiv_of_notMem_tsupport ℝ ho']
  have hsi : IntegrableOn (fun y => t y*(-S y)) U := by
    apply Integrable.integrableOn
    exact (hS.neg.locallyIntegrableOn ho.measurableSet).integrable_smul_of_tsupport_subset hd.continuous hc hs
  have he := htest t hd hc hs
  change (∫ y in U, (∑ k, g k y) - t y * -S y) = 0
  rw [integral_sub (integrable_finsetSum _ (fun k _ => hgi k)) hsi,integral_finsetSum _ (fun k _ => hgi k)]
  apply sub_eq_zero.mpr
  simpa only [g,mul_comm] using he

/-- The second order operator in this convention is the negative trace. The
derivatives of its principal entries and its inhomogeneous drift appear with
positive sign. No bound on either field's derivatives is involved here. -/
theorem weighted_principal_from_divergence
    {A : TensorField} {P : SpatialPoint → CovariantTensor × CartesianPoint}
    {w z : SpatialPoint → ℝ} (b : ℝ) (y : SpatialPoint)
    (hz : ContDiffAt ℝ 2 z y) (hP : ContDiffAt ℝ 1 P y)
    (hA : ∀ i k, (P y).1 i k = w y*A y i k)
    (Q : SpatialPoint → CartesianPoint)
    (hQ : Q =ᶠ[𝓝 y] fun x k => (∑ i, (P x).1 i k*partialDerivative i z x)+b*(P x).2 k) :
    w y*principalValue A z y =
      (∑ k, ((∑ i, partialDerivative k (fun x => (P x).1 i k) y * partialDerivative i z y) +
        b*partialDerivative k (fun x => (P x).2 k) y)) - spatialDivergence Q y := by
  let F := fun (x : SpatialPoint) (k : SpatialIndex) => (∑ i, (P x).1 i k*partialDerivative i z x)+b*(P x).2 k
  have hp (i k : SpatialIndex) := (contDiffAt_pi.mp (contDiffAt_pi.mp hP.fst i) k).differentiableAt one_ne_zero
  have hd (k : SpatialIndex) := (contDiffAt_pi.mp hP.snd k).differentiableAt one_ne_zero
  have hz' (i : SpatialIndex) : DifferentiableAt ℝ (partialDerivative i z) y :=
    ((hz.fderiv_right (m:=1) (by norm_num)).clm_apply contDiffAt_const).differentiableAt one_ne_zero
  have ht (k i : SpatialIndex) := (hp i k).mul (hz' i)
  have hf (k : SpatialIndex) := (DifferentiableAt.fun_sum (u:=Finset.univ) (fun i _ => ht k i)).add
    ((differentiableAt_const b).mul (hd k))
  have hf' : DifferentiableAt ℝ F y := differentiableAt_pi.mpr hf
  have hdiv : spatialDivergence Q y = spatialDivergence F y := by
    unfold spatialDivergence
    rw [hQ.fderiv_eq]
  have hdF (k : SpatialIndex) : partialDerivative k (fun x => F x k) y =
      (∑ i, (partialDerivative k (fun x => (P x).1 i k) y * partialDerivative i z y +
        (P y).1 i k*partialDerivative k (partialDerivative i z) y)) +
        b*partialDerivative k (fun x => (P x).2 k) y := by
    let a := fun (i : SpatialIndex) (x : SpatialPoint) => (P x).1 i k * partialDerivative i z x
    let d := fun x : SpatialPoint => b*(P x).2 k
    have ha (i : SpatialIndex) (_ : i ∈ Finset.univ) : DifferentiableAt ℝ (a i) y := ht k i
    have hasum : DifferentiableAt ℝ (fun x => ∑ i, a i x) y := DifferentiableAt.fun_sum ha
    have hdd : DifferentiableAt ℝ d y := (differentiableAt_const b).mul (hd k)
    have hsum := partialDerivative_sum Finset.univ ha k
    have hadd := congrArg (fun L : SpatialPoint →L[ℝ] ℝ => L (spatialDirection k)) (fderiv_fun_add hasum hdd)
    change partialDerivative k (fun x => (∑ i, a i x)+d x) y =
      partialDerivative k (fun x => ∑ i, a i x) y + partialDerivative k d y at hadd
    change partialDerivative k (fun x => (∑ i, a i x)+d x) y = _
    rw [hadd,hsum]
    apply congrArg₂ (·+·)
    · apply Finset.sum_congr rfl
      intro i _
      exact partialDerivative_mul (hp i k) (hz' i) k
    · have hmul := partialDerivative_mul (differentiableAt_const b) (hd k) k
      simpa only [d,partialDerivative,fderiv_const_apply,zero_apply,zero_mul,zero_add] using hmul
  rw [hdiv,spatialDivergence_eq_sum_partial hf']
  simp_rw [hdF,Finset.sum_add_distrib]
  have htrace : (∑ k, ∑ i, (P y).1 i k*partialDerivative k (partialDerivative i z) y) =
      -(w y*principalValue A z y) := by
    rw [Finset.sum_comm]
    simp only [principalValue,mul_neg,neg_neg,Finset.mul_sum,hA,mul_assoc]
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro k _
    rw [show partialDerivative k (partialDerivative i z) y = partialD i (partialD k z) y from partialD_commute_at hz k i]
  linarith only [htrace]

end JSPPenrose.FixedProfileJet
