module
public import PhysicalSecondGradientInputs
public import EllipticPdes.Regularity.MollifyWkInfty
public import Mathlib.MeasureTheory.Measure.Haar.NormedSpace

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace JSPPenrose.FixedProfileJet
open Set Filter Metric MeasureTheory Finset CompactFlatHessian
open EllipticPdes.Sobolev
open scoped Topology ContDiff Convolution

/-- Scaled test kernels with a uniform first-derivative cost. -/
structure LocalTestKernel (r L : ℝ) where
  toFun : SpatialPoint → ℝ
  smooth : ContDiff ℝ (⊤:ℕ∞) toFun
  support : tsupport toFun⊆closedBall 0 r
  nonneg : ∀ y, 0≤toFun y
  mass : ∫ y, toFun y = 1
  derivativeCost : ∀ k : SpatialIndex, r*(∫ y, |partialD k toFun y|)≤L

theorem exists_scaled_test_kernel :
    ∃ L≥(0:ℝ), ∀ r> (0:ℝ), Nonempty (LocalTestKernel r L) := by
  let b : ContDiffBump (0:SpatialPoint) := ⟨1/2,1,by norm_num,by norm_num⟩
  let φ := b.normed volume
  let N := fun k : SpatialIndex => ∫ y, |partialD k φ y|
  have npos (k) : 0≤N k := integral_nonneg (fun _ => abs_nonneg _)
  refine ⟨∑ k, N k,Finset.sum_nonneg (fun i _ => npos i),?_⟩
  intro r hr
  let a := r⁻¹
  let k := fun x : SpatialPoint => a^3 * φ (a • x)
  have ha : 0<a := inv_pos.mpr hr
  have hlin : ContDiff ℝ (⊤:ℕ∞) (fun x : SpatialPoint => a • x) := (a • ContinuousLinearMap.id ℝ SpatialPoint).contDiff
  have hs : ContDiff ℝ (⊤:ℕ∞) k := contDiff_const.mul (b.contDiff_normed.comp hlin)
  have hsupport : tsupport k⊆closedBall 0 r := by
    apply closure_minimal _ isClosed_closedBall
    intro x hx
    have hx' : φ (a • x)≠0 := fun h => hx (by simp [k,h])
    have hy : a • x ∈ closedBall (0:SpatialPoint) 1 := by
      simpa [φ,b.tsupport_normed_eq] using (subset_tsupport φ (show a • x∈Function.support φ from hx'))
    rw [mem_closedBall,dist_zero_right,norm_smul,Real.norm_eq_abs,abs_of_pos ha] at hy
    rw [mem_closedBall,dist_zero_right]
    exact (le_of_mul_le_mul_left (show a*‖x‖≤a*r by simpa [a,hr.ne'] using hy) ha)
  have hdim : Module.finrank ℝ SpatialPoint=3 := by simp [SpatialPoint]
  have hmass : ∫ x, k x=1 := by
    change (∫ x : SpatialPoint, a^3*φ (r⁻¹ • x))=1
    rw [integral_const_mul,Measure.integral_comp_inv_smul_of_nonneg volume φ hr.le,hdim,b.integral_normed]
    simp [a,smul_eq_mul,hr.ne']
  have hp (i : SpatialIndex) (x : SpatialPoint) : partialD i k x=a^4*partialD i φ (a • x) := by
    have h₀ := (b.contDiff_normed (n:=1) (μ:=volume)).differentiable one_ne_zero (a • x)
    have hf := (h₀.hasFDerivAt.comp x ((hasFDerivAt_id x).const_smul a)).const_mul (a^3)
    change fderiv ℝ (fun y => a^3*((b.normed volume) ∘ (fun x : SpatialPoint => a • x)) y) x (spatialDirection i)=_
    rw [hf.fderiv]
    simp [partialD,spatialDirection,φ,pow_succ,mul_assoc]
  refine ⟨⟨k,hs,hsupport,fun x => mul_nonneg (pow_nonneg ha.le _) (b.nonneg_normed _),hmass,?_⟩⟩
  intro i
  have he : r*(∫ x, |partialD i k x|)=N i := by
    simp_rw [hp,abs_mul,abs_of_nonneg (pow_nonneg ha.le 4)]
    rw [integral_const_mul,Measure.integral_comp_inv_smul_of_nonneg volume (fun x => |partialD i φ x|) hr.le,hdim]
    dsimp only [a,N]; rw [smul_eq_mul]; field_simp [hr.ne']
  rw [he]
  exact Finset.single_le_sum (fun k _ => npos k) (Finset.mem_univ i)

end JSPPenrose.FixedProfileJet
#print axioms JSPPenrose.FixedProfileJet.exists_scaled_test_kernel

