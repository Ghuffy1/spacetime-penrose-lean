import JSPPenrose.PhysicalEndLimit
import JSPPenrose.ExhaustionEndDecay

/-! The global trace bound is fixed by the background tensor. For each parameter choice the first field vanishes at infinity. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
namespace JSPPenrose.FixedProfileJet.ExhaustionData
open MeasureTheory Metric Filter Set
open EllipticPdes.Sobolev EllipticPdes.Regularity JSPPenrose.NonlinearEvans
open scoped Topology ContDiff RealInnerProductSpace ENNReal NNReal Matrix.Norms.Elementwise

open Bundle Manifold CoupledWarp ProfileHomotopy SmoothCoordinateChart
open scoped Manifold

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [IsManifold (𝓡∂ 3) ∞ M] {data : SmoothInitialData M}

open OuterAtlas ManifoldMixedGraph FixedAxisFreezing ChartComparison
variable [T2Space M]
variable (P : ExhaustionData data)

open CompactFlatHessian IntrinsicFixedProfileSecondMap PreparedHolderProblem


open Bornology Exterior

variable {P} {e : SmoothCoordinateChart M} {u : ℕ → P.Solution} {x : ℕ → SpatialPoint}


theorem LocalLimit.scaled_trace_bound (G : P.LocalLimit) {C : ℝ} (hC : 0 ≤ C)
    (hb : ∀ y, |data.intrinsicTrace data.secondFundamentalForm y| ≤ C) (y : M) :
    |P.τ * G.F y| ≤ C := by
  apply le_of_tendsto (((G.at_point y).1.const_mul P.τ).abs)
  filter_upwards [G.inside (isCompact_singleton (x:=y))] with i hi
  let u := G.u i
  have h := classical_capillary_bound (P.cut u.r) data u.F u.Z 1 P.n P.τ C P.positive P.hτ hC
    (fun q _ => hb q) (P.cut_compact _) u.equations.first_regular.continuousOn
    (fun q hq hn => (u.equations.zero q ⟨hq,fun ha => hn ⟨ha,P.geom.interior q⟩⟩).1)
    (P.first_trace u) y (interior_subset (hi (mem_singleton y)))
  rwa [abs_one,one_mul] at h

theorem LocalLimit.first_vanishes (G : P.LocalLimit)
    (he : e ∈ ({P.c,P.b}:Set (SmoothCoordinateChart M))) :
    Tendsto (G.F ∘ e.chart.symm) (cocompact SpatialPoint) (𝓝 0) := by
  obtain ⟨C,_,d,hd,r,_,bound⟩ := G.end_decay e he
  have h := ((tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero 0 d hd).comp
    (tendsto_norm_cocompact_atTop (E:=SpatialPoint))).const_mul C
  simp only [Function.comp_apply,Real.rpow_zero,one_mul,mul_zero,neg_mul] at h
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ h
  exact (tendsto_norm_cocompact_atTop.eventually_gt_atTop r).mono fun x hx => bound x hx

end JSPPenrose.FixedProfileJet.ExhaustionData
