import JSPPenrose.ExteriorSlowCoefficients
import JSPPenrose.ExteriorSlowRadius

/-! Recover the metric and field components of the scaled estimates from full coordinate derivatives. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000
namespace JSPPenrose.FixedProfileJet.Exterior
open Set Filter Metric Matrix Elliptic CoupledWarp AsymptoticEnd
open scoped Topology ContDiff RealInnerProductSpace Matrix.Norms.Elementwise

open EllipticPdes.Sobolev CompactFlatHessian

open Bornology
variable {d : SpatialPoint → ℝ} {D : Parameters} {U : Fields}

theorem SlowRate.at_axis {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {v : SpatialPoint → SpatialPoint →L[ℝ] E} {p : ℝ}
    (h : SlowRate d p v) (i : SpatialIndex) :
    SlowRate d p (fun x => v x (spatialDirection i)) :=
  h.map (ContinuousLinearMap.apply ℝ E (spatialDirection i))

theorem scaled_base (h : RegularEnd U D (1/2))
    (hg : SlowRate d (3/2) (fderiv ℝ U.g))
    (hk : SlowRate d (3/2) (fderiv ℝ (fderiv ℝ U.g)))
    (i j k : SpatialIndex) : ConnectionRate d (partialD i (fun y => U.g y j k)) := by
  let T : (SpatialPoint →L[ℝ] CovariantTensor) →L[ℝ] ℝ :=
    (tensorEntryMap j k).comp (ContinuousLinearMap.apply ℝ _ (spatialDirection i))
  have he : T ∘ (fderiv ℝ U.g) =ᶠ[cocompact SpatialPoint] partialD i (fun y => U.g y j k) := by
    filter_upwards [h.solves] with x hx
    have a := tensorPartialDerivative_eq_fderiv (hx.metric.differentiableAt (by simp)) i
    exact congrArg (fun H : CovariantTensor => H j k) a.symm
  have hh : CoefficientRate d (fderiv ℝ U.g) 0 :=
    ⟨hg.slow (by norm_num),fun l => hk.at_axis l⟩
  have hm := hh.map T.contDiff.contDiffAt
  refine ⟨(hg.map T).congr he,fun l => (hm.scalar l).congr ?_⟩
  filter_upwards [far_nhds he] with x hx
  change T ∘ (fderiv ℝ U.g) =ᶠ[𝓝 x] partialD i (fun y => U.g y j k) at hx
  exact congrArg (fun L : SpatialPoint →L[ℝ] ℝ => L (spatialDirection l)) hx.fderiv_eq

theorem scaled_fields (h : RegularEnd U D (1/2))
    (hd : ∀ᶠ x in cocompact SpatialPoint, |d x| ≤ ‖x‖)
    (hg : SlowRate d (3/2) (fderiv ℝ U.g))
    (hk : SlowRate d (3/2) (fderiv ℝ (fderiv ℝ U.g)))
    (hz : ∀ i, SlowRate d (3/2) (partialD i U.z))
    (hf : ∀ i j, SlowRate d (3/2) (partialD i (partialD j U.f))) : FieldRates d D U := by
  have h₁ := SlowJet.radial h.state hd
    (h.solves.mono fun _ hx => hx.state_C1.differentiableAt one_ne_zero)
    (fun i => (h.derivative i).lower (by norm_num))
  refine ⟨h.solves,⟨h₁,fun i => ?_⟩,scaled_base h hg hk⟩
  apply ((hg.at_axis i).prod ((hz i).prod (slow_pi (hf i)))).congr
  exact h.solves.mono fun _ hx => (hx.state_derivative i).symm

end JSPPenrose.FixedProfileJet.Exterior
