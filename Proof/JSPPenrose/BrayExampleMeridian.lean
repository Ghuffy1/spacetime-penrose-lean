import JSPPenrose.BrayExampleSphere
import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

/-! The only omissions from the open Archimedes strip are the poles
and a meridian, which lies in the antipodal chart over a null set. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1300000
set_option synthInstance.maxHeartbeats 120000
namespace JSPPenrose.FixedProfileJet.ExhaustionData.SchwarzExample
open Bundle Manifold MeasureTheory Filter Set Metric
open scoped Topology ContDiff Manifold ENNReal NNReal RealInnerProductSpace
local notation "V" => SpatialPoint
local notation "W" => EuclideanSpace ℝ (Fin 2)
local notation "I₃" => 𝓡∂ 3
local notation "δ" => mvfderiv (I:=𝓡∂ 3)


namespace Archimedes

def meridian : Set W := strip ∩ {z | z 0 = 0}

theorem meridian_measurable : MeasurableSet meridian :=
  strip_open.measurableSet.inter (isClosed_eq
    (EuclideanSpace.proj (ι:=Fin 2) (𝕜:=ℝ) 0).continuous continuous_const).measurableSet

theorem meridian_zero : volume meridian = 0 := by
  let K := LinearMap.ker (EuclideanSpace.proj (ι:=Fin 2) (𝕜:=ℝ) 0).toLinearMap
  have hk : K ≠ ⊤ := by
    intro h
    have h₁ : (WithLp.toLp 2 ![(1:ℝ),0] : W) ∈ K := by rw [h]; exact Submodule.mem_top
    exact one_ne_zero (show (1:ℝ) = 0 from h₁)
  exact measure_mono_null (fun _ h => h.2) (Measure.addHaar_submodule volume K hk)

def pole (h : ℝ) : V := WithLp.toLp 2 ![0,0,h]

theorem cover {z : V} (hz : ‖z‖ = 1) :
    (∃ t ∈ strip, z = chart t) ∨ (∃ t ∈ meridian, z = -chart t) ∨
      z = pole 1 ∨ z = pole (-1) := by
  let w : ℂ := ⟨z 0,z 1⟩
  have hs : ‖w‖^2 = 1 - (z 2)^2 := by
    have he := EuclideanSpace.norm_sq_eq z
    rw [hz,Fin.sum_univ_three] at he
    simp only [Real.norm_eq_abs,sq_abs] at he
    rw [Complex.sq_norm,Complex.normSq_apply]
    change z 0 * z 0 + z 1 * z 1 = _
    linarith only [he]
  by_cases hw : w = 0
  · right; right
    have h₀ : z 0 = 0 := congrArg Complex.re hw
    have h₁ : z 1 = 0 := congrArg Complex.im hw
    have h₂ : z 2 = 1 ∨ z 2 = -1 := by
      rw [hw,norm_zero] at hs
      exact sq_eq_one_iff.mp (by linarith only [hs])
    have hp : z = pole (z 2) := by
      ext i
      fin_cases i
      · exact h₀
      · exact h₁
      · rfl
    exact h₂.imp (fun h => hp.trans (congrArg pole h)) (fun h => hp.trans (congrArg pole h))
  have hw' := sq_pos_of_pos (norm_pos_iff.mpr hw)
  have ht : -1 < z 2 ∧ z 2 < 1 := by
    constructor
    · nlinarith only [hs,hw',sq_nonneg (z 2 + 1)]
    · nlinarith only [hs,hw',sq_nonneg (z 2 - 1)]
  have hcos : ‖w‖ * Real.cos (Complex.arg w) = z 0 := Complex.norm_mul_cos_arg w
  have hsin : ‖w‖ * Real.sin (Complex.arg w) = z 1 := Complex.norm_mul_sin_arg w
  rcases (Complex.arg_le_pi w).lt_or_eq with hl|he
  · left
    let t : W := WithLp.toLp 2 ![Complex.arg w,z 2]
    have h : width t = ‖w‖ := by
      change Real.sqrt (1-(z 2)^2) = _
      rw [← hs,Real.sqrt_sq (norm_nonneg w)]
    refine ⟨t,⟨⟨Complex.neg_pi_lt_arg w,hl⟩,ht⟩,?_⟩
    ext i
    fin_cases i
    · change z 0 = width t * Real.cos (Complex.arg w)
      rw [h,hcos]
    · change z 1 = width t * Real.sin (Complex.arg w)
      rw [h,hsin]
    · rfl
  right; left
  let t : W := WithLp.toLp 2 ![(0:ℝ),-z 2]
  have h : width t = ‖w‖ := by
    change Real.sqrt (1-(-z 2)^2) = _
    rw [neg_sq,← hs,Real.sqrt_sq (norm_nonneg w)]
  have ht' : -1 < -z 2 ∧ -z 2 < 1 := by constructor <;> linarith [ht.1,ht.2]
  refine ⟨t,⟨⟨⟨neg_lt_zero.mpr Real.pi_pos,Real.pi_pos⟩,ht'⟩,rfl⟩,?_⟩
  rw [he,Real.cos_pi] at hcos
  rw [he,Real.sin_pi] at hsin
  ext i
  fin_cases i
  · change z 0 = -(width t * Real.cos 0)
    rw [h,Real.cos_zero,← hcos]
    ring
  · change z 1 = -(width t * Real.sin 0)
    rw [h,Real.sin_zero,← hsin]
    ring
  · exact (neg_neg _).symm

end Archimedes

end JSPPenrose.FixedProfileJet.ExhaustionData.SchwarzExample
