import JSPPenrose.SchwarzExampleBase
import JSPPenrose.SchwarzExampleChart
import JSPPenrose.FarFieldCoulomb
import JSPPenrose.ConformalDecay
import JSPPenrose.PositiveDecayDerivatives
import JSPPenrose.NormalizeCoulombCharge

/-! ADM energy two, vanishing momentum and full decay of the isotropic example. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
namespace JSPPenrose.FixedProfileJet.ExhaustionData
open Bundle Manifold MeasureTheory Filter Set Metric
open scoped Topology ContDiff Manifold ENNReal NNReal

namespace SchwarzExample
open scoped RealInnerProductSpace
local notation "V" => SpatialPoint
local notation "I₃" => 𝓡∂ 3
local notation "δ" => mvfderiv (I:=𝓡∂ 3)

variable {X : Type*} [TopologicalSpace X] [T2Space X]
    [ChartedSpace (EuclideanHalfSpace 3) X] [IsManifold (𝓡∂ 3) ∞ X]

namespace Base
variable (B : Base X) {p : X} {y : V}


open Robinson.Normalization RestCorrection
open scoped Matrix.Norms.Elementwise

theorem flatDecay : B.e.HasRequiredDecay B.flat := by
  refine ⟨1,by norm_num,?_,?_⟩
  · rw [tensorDecay_iff_derivativeDecay]
    apply (derivativeDecay_zero 2 1 (F:=CovariantTensor)).congr_tail 1
    intro z hz
    rw [B.flatCoords ((B.inTarget z).mpr hz), sub_self]
    rfl
  rw [B.baseTensor]
  exact tensorDecay_zero _ _

theorem factorDecay :
    DerivativeDecay 2 1 (fun z => B.u (B.e.chart.symm z) - 1) := by
  apply FarField.coulomb_decay.congr_tail 3
  intro z hz
  rw [B.factor ((B.inTarget z).mpr (by linarith)),coulomb_value hz.le]
  ring

theorem decay : B.e.HasRequiredDecay B.d :=
  B.e.hasRequiredDecay_conformal B.flat B.u B.smooth B.u_pos B.flatDecay 1
    (by norm_num) B.factorDecay

theorem fflux : Tendsto (admEnergyFlux (B.e.metricInCoordinates B.flat)) atTop (𝓝 0) := by
  have hz : ∀ᶠ z in cocompact V,
      ‖z‖ ^ 2 * energyFluxIntegrand (B.e.metricInCoordinates B.flat) z = 0 := by
    filter_upwards [tendsto_norm_cocompact_atTop.eventually_gt_atTop (1:ℝ)] with z h
    have hz := B.e.chart.open_target.mem_nhds ((B.inTarget z).mpr h)
    have hd (i j : SpatialIndex) :
        (fun y => B.e.metricInCoordinates B.flat y i j) =ᶠ[𝓝 z] fun _ => (1:CovariantTensor) i j := by
      filter_upwards [hz] with y hy
      rw [B.flatCoords hy]
    simp [energyFluxIntegrand,partialDerivative,(hd _ _).fderiv_eq]
  apply tendsto_const_nhds.congr'
  filter_upwards [sphere_value _ 0 hz] with r hr
  simp [admEnergyFlux,hr]

def q₀ : ADMCharges (B.e.metricInCoordinates B.flat) (B.e.tensorInCoordinates B.flat) where
  energy := 0
  momentum := 0
  energy_limit := B.fflux
  momentum_limit i := by
    rw [B.baseTensor]
    rw [show admMomentumFlux (B.e.metricInCoordinates B.flat) zeroTensorField i =
        (fun _ => 0) from funext (admMomentumFlux_zero _ _)]
    exact tendsto_const_nhds

theorem uFlux :
    Tendsto (fun r => coordinateSphereIntegral r
      (radialDerivative (fun y => B.u (B.e.chart.symm y)))) atTop (𝓝 (4 * Real.pi * (-1))) := by
  apply tendsto_const_nhds.congr'
  apply Eventually.mono (sphere_value _ (-1) _) (fun _ h => h.symm)
  filter_upwards [tendsto_norm_cocompact_atTop.eventually_gt_atTop (3:ℝ)] with z hz
  have hh : (fun y => B.u (B.e.chart.symm y)) =ᶠ[𝓝 z] fun y => 1 + coulomb y := by
    filter_upwards [continuous_norm.continuousAt.eventually (lt_mem_nhds hz)] with t ht
    rw [B.factor ((B.inTarget t).mpr (by change 3 < ‖t‖ at ht; linarith)),coulomb_value ht.le]
  simpa only [radialDerivative,partialDerivative,hh.fderiv_eq,fderiv_const_add] using radial_coulomb hz

theorem charges : ∃ q : ADMCharges (B.e.metricInCoordinates B.d) (B.e.tensorInCoordinates B.d),
    q.energy = 2 ∧ q.momentum = 0 := by
  obtain ⟨q,h,g⟩ := B.e.exists_conformal_admCharges_of_first_order_decay
    B.flat B.u B.smooth B.u_pos B.flatDecay 1 (by norm_num)
    (B.factorDecay.mono_order (by norm_num)) B.q₀ _ B.uFlux
  refine ⟨q,h.trans ?_,g⟩
  change (0:ℝ) - 4 * Real.pi * (-1) / (2 * Real.pi) = 2
  field_simp
  <;> ring

end Base

end SchwarzExample

end JSPPenrose.FixedProfileJet.ExhaustionData
