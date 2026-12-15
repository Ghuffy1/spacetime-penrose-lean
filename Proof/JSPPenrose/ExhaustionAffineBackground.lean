import JSPPenrose.ExhaustionEndRegular
import JSPPenrose.EndCutCoordinates

/-! All assumptions for the local affine estimates on a common exterior neighborhood. The distortion may be chosen after the uniform bounds. -/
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


open Bornology

theorem exterior_trace_bounds (e : SmoothCoordinateChart M)
    (he : e ∈ ({P.c,P.b} : Set (SmoothCoordinateChart M))) :
    ∃ A h : ℝ, 0 < h ∧ ∃ L : ℝ, ∀ a > (0:ℝ), ∃ r > (0:ℝ),
      ∀ y : SpatialPoint, r < ‖y‖ → ∀ u : P.Solution, L ≤ u.r → ‖y‖ < u.r →
        y ∈ e.chart.target ∧
        e.chart.symm y ∈ interior (P.cut u.r) ∩ (𝓡∂ 3).interior M ∧
        ContMDiffAt (𝓡∂ 3) 𝓘(ℝ,ℝ) 2 u.F (e.chart.symm y) ∧
        ContDiffAt ℝ 1 (u.Z ∘ e.chart.symm) y ∧
        interiorTraceBoundsAt e data P.n (-P.ε) A 2 2 (1/2) 2 h a P.τ P.positive
          (u.Z ∘ e.chart.symm) (u.F ∘ e.chart.symm) y := by
  obtain ⟨A,_,L,high⟩ := P.ceiling
  obtain ⟨C,hC,cap⟩ := P.cap_bound
  obtain ⟨r,hr,ext⟩ := P.exterior_region e he
  refine ⟨A,C+9,by positivity,L,?_⟩
  intro a ha
  obtain ⟨K,hK,out⟩ := mem_cocompact.mp ((P.end_normalization e he ha).and (P.end_ricci_bound e he))
  obtain ⟨R,_,bnd⟩ := hK.isBounded.exists_pos_norm_le
  refine ⟨max r R,hr.trans_le (le_max_left _ _),?_⟩
  intro y hy u hu hy'
  obtain ⟨ht,zero,inv,dg⟩ := ext y ((le_max_left ..).trans_lt hy)
  have hs := hr.trans ((le_max_left ..).trans_lt hy)
  have inside : e.chart.symm y ∈ interior (P.cut u.r) ∩ (𝓡∂ 3).interior M :=
    ⟨(P.cut_end_inside e he (hs.trans hy') ht).mpr hy',P.geom.interior _⟩
  obtain ⟨⟨close,diag,vlo,vhi⟩,ric⟩ := out (show y ∉ K from
    fun h => (bnd y h).not_gt ((le_max_right ..).trans_lt hy))
  have pair := P.trace_pair_on u (Subset.refl _) (high u hu) (cap u)
  have reg := pair.first_regular _ inside
  have eq := e.profileHeightInChart_eq_intrinsic_height data P.n P.positive u.Z u.F
    ht (reg.mdifferentiableAt (by norm_num))
  refine ⟨ht,inside,reg,e.scalar_contDiffAt_of_contMDiffAt_one u.Z ht
    (pair.second_regular _ inside),close,?_,diag,vlo,vhi,eq.symm ▸ pair.height _ inside,
    pair.value _ inside,?_,(pair.capillarity _ inside).trans (by linarith),?_,?_⟩
  · intro i
    exact (le_abs_self _).trans ((Matrix.norm_apply_le_norm _).trans inv)
  · intro i j
    rw [zero,Matrix.zero_apply,abs_zero]
    positivity
  · intro k i j
    have diff := (e.metricInCoordinates_contDiffAt data ht).differentiableAt (by simp)
    refine (norm_coordinateChristoffel_le diff k i j).trans ?_
    calc
      _ ≤ 9/2 * 2 * (1:ℝ) := by gcongr
      _ ≤ C+9 := by linarith
  intro i j
  exact (ric i j).trans (one_le_pow₀ (by linarith))

end JSPPenrose.FixedProfileJet.ExhaustionData
