import JSPPenrose.AMOuterMinConormal
import JSPPenrose.AMOuterMinRegular

/-! Choosing secants against a normalized differential, with the scale fixed before sampling. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000
namespace JSPPenrose.FixedProfileJet.ExhaustionData
open Bundle Manifold MeasureTheory Filter Set Metric
open scoped Topology ContDiff Manifold ENNReal NNReal


open Exterior
open scoped RealInnerProductSpace Matrix.Norms.Elementwise
namespace AMOuter
open SupportGap

namespace Minimum
variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
    [IsManifold (𝓡∂ 3) ∞ M] [T2Space M]
    {D : SmoothInitialData M} {c : SmoothCoordinateChart M} {E T S K : Set M} {p : M}
    {u v f g F a b η ψ : M → ℝ} {α β ν m δ ε L C B : ℝ}
attribute [local instance] minMeasurable minBorel
local notation "C∞" => ContMDiff (𝓡∂ 3) 𝓘(ℝ,ℝ) ∞
open JSPPenrose.AMOuter SmoothInitialData

open Curvature Curvature.Sheets
variable {x : SpatialPoint} {d b₀ : Co} {v : SpatialPoint}

def unitCo (d : Co) : Co := ‖d‖⁻¹ • d

theorem unitCo_norm (hd : d ≠ 0) : ‖unitCo d‖ = 1 := by
  rw [unitCo,norm_smul,norm_inv,Real.norm_of_nonneg (norm_nonneg _),
    inv_mul_cancel₀ (norm_ne_zero_iff.mpr hd)]

theorem RegularInterface.coord_nonzero (h : RegularInterface D E (c.chart.symm x) f)
    (hx : x ∈ c.chart.target) : fderiv ℝ (f ∘ c.chart.symm) x ≠ 0 := by
  intro hh
  apply level_covector hx (h.smooth.mdifferentiable (by simp) _) h.regular
  funext i
  exact congrArg (fun d : Co => d (spatialDirection i)) hh

def Hits (D : SmoothInitialData M) (c : SmoothCoordinateChart M) (E : Set M)
    (x : SpatialPoint) (d : Co) (t ε : ℝ) : Prop :=
  ∀ v : SpatialPoint, ‖v‖ ≤ 1 → d v < -ε → c.chart.symm (x + t • v) ∈ phase D E

theorem RegularInterface.hit (h : RegularInterface D E (c.chart.symm x) f)
    (hx : x ∈ c.chart.target) (he : 0 < ε) :
    ∃ t > (0:ℝ), t ≤ ε ∧ Hits D c E x (unitCo (fderiv ℝ (f ∘ c.chart.symm) x)) t ε := by
  let g := f ∘ c.chart.symm
  let d := fderiv ℝ g x
  have hd : 0 < ‖d‖ := norm_pos_iff.mpr (h.coord_nonzero hx)
  have hg : HasFDerivAt g d x := ((c.scalar_contDiffAt _ h.smooth hx).differentiableAt
    (by simp)).hasFDerivAt
  obtain ⟨R,hR,hb⟩ := near_linear hg h.zero (mul_pos hd he)
  obtain ⟨S,hS,hs⟩ := nhds_basis_closedBall.mem_iff.mp ((c.chart.continuousAt_symm hx).eventually
    h.sides)
  let t := min ε (min R S)
  have ht : 0 < t := by unfold t; positivity
  have hu : t ≤ ε ∧ t ≤ R ∧ t ≤ S := by simp only [← le_min_iff]; exact le_rfl
  refine ⟨t,ht,hu.1,?_⟩
  intro v hv ha
  have he' : dist (x + t • v) x ≤ t := by
    rw [dist_eq_norm,add_sub_cancel_left,norm_smul,Real.norm_eq_abs,abs_of_pos ht]
    exact mul_le_of_le_one_right ht.le hv
  apply (hs (mem_closedBall.mpr (he'.trans hu.2.2))).1.mpr
  have hb' := (abs_le.mp (hb _ (mem_closedBall.mpr (he'.trans hu.2.1)))).2
  rw [add_sub_cancel_left,map_smul,smul_eq_mul] at hb'
  have ha' : ‖d‖⁻¹ * d v < -ε := ha
  rw [inv_mul_lt_iff₀ hd,mul_neg] at ha'
  change g _ ≤ 0
  linarith only [hb',mul_lt_mul_of_pos_left ha' ht,
    mul_le_mul_of_nonneg_left he' (mul_pos hd he).le]

theorem ray_multiplier (hd : d ≠ 0) (hb : b₀ ≠ 0)
    (h : ∀ v : SpatialPoint, ‖v‖ ≤ 1 → d v < 0 → b₀ v ≤ 0) :
    ∃ k : ℝ, k ≠ 0 ∧ b₀ = k • d := by
  have h₁ (u : SpatialPoint) (hu : d u < 0) : b₀ u ≤ 0 := by
    have hp : 0 < ‖u‖ := norm_pos_iff.mpr (by intro hh; rw [hh,map_zero] at hu; exact lt_irrefl _ hu)
    have hh := h (‖u‖⁻¹ • u) (by
      rw [norm_smul,norm_inv,Real.norm_of_nonneg hp.le,inv_mul_cancel₀ hp.ne'])
      (by rw [map_smul,smul_eq_mul]; exact mul_neg_of_pos_of_neg (inv_pos.mpr hp) hu)
    rw [map_smul,smul_eq_mul] at hh
    exact nonpos_of_mul_nonpos_right hh (inv_pos.mpr hp)
  obtain ⟨w,hw⟩ : ∃ w, d w ≠ 0 := by
    by_contra! h
    exact hd (ContinuousLinearMap.ext h)
  let z := (d w)⁻¹ • w
  have hz : d z = 1 := by unfold z; rw [map_smul,smul_eq_mul,inv_mul_cancel₀ hw]
  have h₂ (v : SpatialPoint) : b₀ v ≤ d v * b₀ z := by
    have hh : ∀ᶠ t in 𝓝[>] (0:ℝ), b₀ v ≤ (d v+t) * b₀ z := by
      filter_upwards [self_mem_nhdsWithin] with t ht
      have ht' : 0 < t := ht
      have h' := h₁ (v - (d v+t) • z) (by rw [map_sub,map_smul,smul_eq_mul,hz]; linarith)
      rwa [map_sub,map_smul,smul_eq_mul,sub_nonpos] at h'
    have hh' := ge_of_tendsto (((tendsto_const_nhds (x:=d v)).add
      (tendsto_id.mono_left nhdsWithin_le_nhds)).mul (tendsto_const_nhds (x:=b₀ z))) hh
    simpa only [add_zero] using hh'
  have he : b₀ = b₀ z • d := by
    ext v
    rw [_root_.smul_apply,smul_eq_mul,mul_comm]
    exact le_antisymm (h₂ v) (by simpa only [map_neg,neg_mul,neg_le_neg_iff] using h₂ (-v))
  exact ⟨_,fun hz => hb (by rw [he,hz,zero_smul]),he⟩

end Minimum
end AMOuter
end JSPPenrose.FixedProfileJet.ExhaustionData
