import JSPPenrose.ReflectedFormEnergy
import JSPPenrose.EnergyReflection

/-! Invariance of both parts of the load and uniqueness in the coercive energy problem imply symmetry of the solution. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
namespace JSPPenrose.FixedProfileJet.SheetReflection
open MeasureTheory Metric Filter Set
open EllipticPdes.Sobolev EllipticPdes.Regularity JSPPenrose.NonlinearEvans
open scoped Topology ContDiff RealInnerProductSpace ENNReal NNReal Matrix.Norms.Elementwise

open Bundle Manifold CoupledWarp ProfileHomotopy SmoothCoordinateChart
open scoped Manifold

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [IsManifold (𝓡∂ 3) ∞ M] {data : SmoothInitialData M}
variable (R : SheetReflection data)

variable [T2Space M]
local instance refLoadMeas : MeasurableSpace M := borel M
local instance refLoadBorel : BorelSpace M := ⟨rfl⟩
open OuterAtlas

open ManifoldMixedGraph IntrinsicH1
variable {U : Set M} (hc : IsCompact (closure U)) (hu : R.map ⁻¹' U = U)

def InvariantLoad (L : ContinuousIntrinsicMixedLoad data U) : Prop :=
  (∀ x, L.bulk (R.map x) = L.bulk x) ∧
    ∀ x ∈ U, ∀ v : SpatialTangent x,
      data.metric.inner (R.map x) (L.drift (R.map x)) (R.push x v) =
        data.metric.inner x (L.drift x) v

theorem invariant_functional (hm : MeasurePreserving R.map data.volume data.volume)
    (L : ContinuousIntrinsicMixedLoad data U) (hi : R.InvariantLoad L)
    (u : IntrinsicH1 data U hc) :
    L.functional hc (R.pullEnergy hc hu u) = L.functional hc u := by
  refine UniformSpace.Completion.induction_on u ?_ ?_
  · have c := (L.functional hc).continuous
    exact isClosed_eq (c.comp (R.pullEnergy_continuous hc hu)) c
  intro a
  rw [R.pullEnergy_coe hc hu hm,ContinuousIntrinsicMixedLoad.functional_coe,
    ContinuousIntrinsicMixedLoad.functional_coe]
  congr 1
  · rw [← R.integral_pull hm (fun x => L.bulk x * (EnergyGenerator.toSmooth data hc a).val x)]
    simp only [hi.1,pullGen_val,Function.comp_apply]
  rw [← R.integral_pull hm (L.driftDensity (EnergyGenerator.toSmooth data hc a))]
  apply integral_congr_ae
  refine Eventually.of_forall fun x => ?_
  simp only [ContinuousIntrinsicMixedLoad.driftDensity,← R.pullGen_gradient hc hu a x]
  by_cases hx : x ∈ U
  · exact (hi.2 _ hx _).symm
  rw [off_gradient hc (R.pullGen hc hu a) hx,map_zero,map_zero,map_zero]

theorem solution_fixed (hm : MeasurePreserving R.map data.volume data.volume)
    (E : ContinuousIntrinsicWeightedCoefficient data U) (he : R.InvariantForm E)
    (L : ContinuousIntrinsicMixedLoad data U) (hl : R.InvariantLoad L)
    (c : ℝ) (pos : 0 < c) (coerc : ∀ v, c*‖v‖^2 ≤ E.form hc v v)
    (u : IntrinsicH1 data U hc) (weak : ∀ v, E.form hc u v = L.functional hc v) :
    R.pullEnergy hc hu u = u := by
  have also (v : IntrinsicH1 data U hc) : E.form hc (R.pullEnergy hc hu u) v = L.functional hc v := by
    have balance := R.invariant_form hc hu hm E he u (R.pullEnergy hc hu v)
    rwa [R.energy_involution hc hu hm,weak,R.invariant_functional hc hu hm L hl] at balance
  have h := coerc (R.pullEnergy hc hu u - u)
  rw [map_sub (E.form hc),sub_apply,also,weak,sub_self] at h
  by_contra hn
  have nz := norm_pos_iff.mpr (sub_ne_zero.mpr hn)
  exact h.not_gt (mul_pos pos (pow_pos nz 2))

end JSPPenrose.FixedProfileJet.SheetReflection
