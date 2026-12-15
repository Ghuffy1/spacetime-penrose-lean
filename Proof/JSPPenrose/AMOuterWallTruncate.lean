import JSPPenrose.AMOuterWallFade

/-! Convergence of the truncated binary transitions after a diagonal selection. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 450000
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

namespace Wall
open Robinson.Cuts
local notation "V" => SpatialPoint
local notation "dV" => (volume : Measure SpatialPoint)
variable {z : BoundaryPoint M} {x y : SpatialPoint} {R r t s : ℝ} {U W : Set SpatialPoint}
    {A : ℝ} {χ : SpatialPoint → ℝ} {G : ℕ → M → ℝ} {κ : ℕ → ℝ}

theorem Height.to_one (h : Height z u) (e : AsymptoticEnd M) (D : SmoothInitialData M)
    (hK : IsCompact K) (ht : ∀ n, 0 < κ n) (hl : Tendsto κ atTop (𝓝 0)) :
    Tendsto (fun n => ∫ p in K, 1 - fade u (κ n) p ∂D.volume) atTop (𝓝 0) := by
  let : IsLocallyFiniteMeasure D.volume := D.volume_isLocallyFinite
  have hb : IntegrableOn (fun _ : M => (1:ℝ)) K D.volume := integrableOn_const hK.measure_lt_top.ne
  have ht' (n) := smooth_compl (h.unit (κ n))
  have hn (n) : ∀ᵐ p ∂D.volume.restrict K, ‖1 - fade u (κ n) p‖ ≤ (1:ℝ) :=
    Eventually.of_forall fun p => by
      rw [Real.norm_of_nonneg ((ht' n).2 p).1]
      exact ((ht' n).2 p).2
  have ha : ∀ᵐ p ∂D.volume.restrict K,
      Tendsto (fun n => 1 - fade u (κ n) p) atTop (𝓝 0) := by
    filter_upwards [ae_restrict_of_ae (measure_eq_zero_iff_ae_notMem.mp (D.volume_boundary e))]
      with y hy
    have hp := h.pos y (((𝓡∂ 3).isInteriorPoint_iff_not_isBoundaryPoint _).mpr hy)
    apply tendsto_const_nhds.congr'
    filter_upwards [hl.eventually_lt_const (half_pos hp)] with n hn
    rw [fade_one (ht n) (by linarith : 2*κ n ≤ u y),sub_self]
  have ht'' := tendsto_integral_of_dominated_convergence
    (F:=fun n p => 1 - fade u (κ n) p) (f:=fun _ => 0) _
    (fun n => (ht' n).1.continuous.aestronglyMeasurable) hb hn ha
  rwa [integral_zero] at ht''

theorem Height.truncated (h : Height z u) (e : AsymptoticEnd M)
    (ha : Approaches D E G) (ht : ∀ n, 0 < κ n) (hl : Tendsto κ atTop (𝓝 0))
    {i : ℕ → ℕ} (hi : Tendsto i atTop atTop) :
    LocalL1 D E (fun n p => fade u (κ n) p * G (i n) p) := by
  intro T hT
  have hb := (h.to_one e D hT ht hl).add ((ha.converge _ hT).comp hi)
  rw [zero_add] at hb
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hb
    (fun _ => integral_nonneg fun _ => abs_nonneg _) ?_
  intro n
  have hf := h.unit (κ n)
  have hg := (ha.adm (i n)).unit
  have h₁ := int_error D hT ha.meas (smooth_prod hf hg).1
  have h₂ := D.continuous_integrableOn_compact (smooth_compl hf).1.continuous hT
  have h₃ := int_error D hT ha.meas hg.1
  dsimp only [Function.comp_apply]
  unfold flag at h₃
  rw [← integral_add h₂ h₃]
  apply integral_mono h₁ (h₂.add h₃)
  intro p
  change |fade u (κ n) p * G (i n) p - flag E p| ≤
    1-fade u (κ n) p + |G (i n) p-flag E p|
  apply (abs_sub_le _ (G (i n) p) _).trans
  apply add_le_add_left
  rw [← sub_one_mul,abs_mul,abs_of_nonneg (hg.2 p).1,
    abs_of_nonpos (sub_nonpos.mpr (hf.2 p).2),neg_sub]
  exact mul_le_of_le_one_right (sub_nonneg.mpr (hf.2 p).2) (hg.2 p).2

end Wall

end Minimum
end AMOuter
end JSPPenrose.FixedProfileJet.ExhaustionData
