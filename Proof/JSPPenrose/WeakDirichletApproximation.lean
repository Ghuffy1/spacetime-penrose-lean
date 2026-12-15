module
public import JSPPenrose.OddSourceEnvelope
public import WeakGradientReflectedApprox
public import JSPPenrose.DirichletPatchGradient
import all WeakGradientOriginalLoad

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 600000
namespace JSPPenrose.FixedAxisFreezing
open Metric MeasureTheory Set Filter NeumannReflection OuterFace FixedProfileJet FlatDirichlet LocalLpFreezing
open EllipticPdes.Sobolev EllipticPdes.Regularity
open scoped Topology ContDiff

/-- Smooth approximants of the C¹ odd solution obey the same natural-growth
inequality with a single coefficient depending only on the physical load and
ellipticity weight. Individual Lipschitz constants of the reflected coefficients
and individual moduli affect only the smoothing radius. -/
theorem smooth_odd_approximation_with_quadratic_load
    (C w₀ : ℝ) (hC : 0≤C) (hw₀ : 0<w₀) :
    ∃ Q≥(0:ℝ), ∀ (R : ℝ), 0<R →
    ∀ (a da : CoefficientEntries) (z q w : SpatialPoint → ℝ) (A : TensorField)
      (f : SpatialPoint → ℝ) (U : Set SpatialPoint), closedBall (0:SpatialPoint) (2*R)⊆U →
    centeredWeakTraceOn a da z (signedExtension 0 (-1) q) U →
    (∀ i k, ContinuousOn (a i k) (closedBall 0 (2*R))) →
    (∀ i k, AEStronglyMeasurable (da i k) volume) → ContDiff ℝ 1 z →
    (∀ x, z (reflection 0 x)=(-1)*z x) →
    ∀ N≥(0:ℝ), (∀ x∈closedBall (0:SpatialPoint) (2*R), ∀ y∈closedBall (0:SpatialPoint) (2*R),
        ∀ i k, |a i k x-a i k y|≤N*dist x y) →
    (∀ i k, ∀ᵐ y ∂volume, y∈closedBall (0:SpatialPoint) (2*R) → |da i k y|≤N) →
    ContinuousOn (iteratedFDeriv ℝ 2 f) (upperClosedBall (2*R)) →
    (∀ x∈upperClosedBall (2*R), 0<x 0 →
      |q x|≤C*(1+‖_root_.gradient z x‖^2+‖iteratedFDeriv ℝ 2 f x‖^2)) →
    (∀ x∈upperClosedBall R, 0<x 0 → w₀≤w x) →
    (∀ (u : SpatialPoint → ℝ), ContDiff ℝ (⊤:ℕ∞) u → ∀ x∈upperClosedBall R, 0<x 0 →
      weightedSecondTrace a u x=w x*classicalPrincipal A u x) →
    ∀ ε>(0:ℝ), ∃ u : SpatialPoint → ℝ, ContDiff ℝ (⊤:ℕ∞) u ∧
      (∀ x : SpatialPoint, x 0=0 → u x=0) ∧
      (∀ x∈upperClosedBall R, |u x-z x|≤ε ∧ ∀ i, |partialD i u x-partialD i z x|≤ε) ∧
      ∀ x∈upperClosedBall R, 0<x 0 → |classicalPrincipal A u x|≤
        Q*(1+‖iteratedFDeriv ℝ 2 f x‖^2)+Q*∑ i : Fin 3, (partialD i u x)^2 := by
  let Q := (7*C+2)/w₀
  refine ⟨Q,by dsimp [Q]; positivity,?_⟩
  intro R hR a da z q w A f U hsub hw ha hda hz hodd N hN hlip hdb hf hq hwmin htrace ε hε
  let G := fun y : SpatialPoint => C*(1+‖_root_.gradient z y‖^2+‖iteratedFDeriv ℝ 2 f y‖^2)
  have hgrad : Continuous (_root_.gradient z) := 
    (InnerProductSpace.toDual ℝ SpatialPoint).symm.continuous.comp (hz.continuous_fderiv one_ne_zero)
  have hG : ContinuousOn G (upperClosedBall (2*R)) := continuousOn_const.mul
    ((continuousOn_const.add (hgrad.norm.continuousOn.pow 2)).add (hf.norm.pow 2))
  obtain ⟨d,hd,havg⟩ := radius_for_odd_source R hR G hG 1 zero_lt_one
  obtain ⟨r,hr,hrd,L,_,K,hK,hclose⟩ := compact_reflected_weak_trace_approximation 0 a da z
    (signedExtension 0 (-1) q) 0 R hR hsub hw ha hda hz N hN hlip hdb d (min ε 1) hd (lt_min hε zero_lt_one)
  let u := K.avg z
  have hu := K.smooth_avg hz.continuous
  refine ⟨u,hu,?_,?_,?_⟩
  · intro x hx
    have he := K.avg_reflection_parity 0 hK z (-1) hodd x
    rw [reflection_fix_of_normal_zero 0 x hx] at he
    dsimp only [u]; linarith only [he]
  · intro x hx
    have hh := hclose x hx.1
    exact ⟨hh.1.trans (min_le_left _ _),fun i => (hh.2.1 i).trans (min_le_left _ _)⟩
  · intro x hx hxp
    let H := ‖iteratedFDeriv ℝ 2 f x‖^2
    let S := ∑ i : Fin 3, (partialD i u x)^2
    let p := classicalPrincipal A u x
    have hH : 0≤H := sq_nonneg _
    have hS : 0≤S := Finset.sum_nonneg (fun i hi => sq_nonneg _)
    have herr := (hclose x hx.1).2.2.trans (min_le_right _ _)
    have hmajor := havg hrd K q (fun y hy hyp => hq y ⟨hy,hyp.le⟩ hyp) x hx.1 hx.2
    rw [htrace u hu x hx hxp] at herr
    have hraw : |w x*p|≤1+(C*(1+‖_root_.gradient z x‖^2+H)+1) :=
      (abs_le_sub_add_abs _ _).trans (add_le_add herr hmajor)
    have hcompare := compare_squared_jets u z x (fun i => ((hclose x hx.1).2.1 i).trans (min_le_right _ _))
    have hww := hwmin x hx hxp
    have hnum : w₀*|p|≤(7*C+2)*(1+H+S) := by
      apply (mul_le_mul_of_nonneg_right hww (abs_nonneg _)).trans
      rw [←abs_of_pos (hw₀.trans_le hww),←abs_mul]
      apply hraw.trans
      change ‖_root_.gradient z x‖^2≤2*S+6 at hcompare
      nlinarith only [mul_nonneg hC (sub_nonneg.mpr hcompare),mul_nonneg hC hS,mul_nonneg hC hH,hS,hH]
    change |p|≤Q*(1+H)+Q*S
    rw [←mul_add]
    have heq : Q*(1+H+S)=(7*C+2)*(1+H+S)/w₀ := by dsimp only [Q]; ring
    rw [heq]
    exact (le_div_iff₀ hw₀).mpr (by simpa only [mul_comm w₀] using hnum)

end JSPPenrose.FixedAxisFreezing
#print axioms JSPPenrose.FixedAxisFreezing.smooth_odd_approximation_with_quadratic_load

