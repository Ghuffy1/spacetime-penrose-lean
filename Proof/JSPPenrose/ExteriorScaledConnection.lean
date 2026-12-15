import JSPPenrose.ExteriorRadialScale
import JSPPenrose.ExteriorChristoffel

/-! Decay of the connection and its derivative from metric derivatives alone. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000
namespace JSPPenrose.FixedProfileJet.Exterior
open Set Filter Metric Matrix Elliptic CoupledWarp AsymptoticEnd
open scoped Topology ContDiff RealInnerProductSpace Matrix.Norms.Elementwise

open EllipticPdes.Sobolev CompactFlatHessian

open Bornology CollarCoordinates
variable {g : TensorField} {x : ℕ → SpatialPoint}

theorem gamma_small {d : ℝ}
    (hx : Tendsto x atTop (cocompact SpatialPoint))
    (h : ∀ᶠ i in atTop, ContDiffAt ℝ (⊤:ℕ∞) g (x i))
    (hg : Tendsto (fun i => g (x i)) atTop (𝓝 1))
    (hd : Tendsto (fun y => (radial d y)⁻¹ • fderiv ℝ g y) (cocompact SpatialPoint) (𝓝 0))
    (k j l : SpatialIndex) :
    Tendsto (fun i => (radial d (x i))⁻¹ * gamma g (x i) k j l) atTop (𝓝 0) := by
  have hf : Tendsto (fun i => (radial d (x i))⁻¹ • (fun a => tensorPartialDerivative a g (x i)))
      atTop (𝓝 0) := by
    apply tendsto_pi_nhds.mpr
    intro a
    have hc := clm_limit (hd.comp hx) (tendsto_const_nhds (x:=spatialDirection a))
    refine hc.congr' ?_
    filter_upwards [h] with i hi
    rw [Pi.smul_apply,tensorPartialDerivative_eq_fderiv (hi.differentiableAt (by simp))]
    rfl
  have ht := (christoffel_continuity k k j l).1.tendsto.comp
    (hg.prodMk_nhds (hf.prodMk_nhds (tendsto_const_nhds (x:=(0 : SpatialIndex → SpatialIndex → CovariantTensor)))))
  have e : metricChristoffelJet 1 0 k j l = 0 := by simp [metricChristoffelJet]
  change Tendsto _ _ (𝓝 (metricChristoffelJet 1 0 k j l)) at ht
  rw [e] at ht
  refine ht.congr fun i => ?_
  let f := fun a => tensorPartialDerivative a g (x i)
  change metricChristoffelJet (g (x i)) ((radial d (x i))⁻¹ • f) k j l = _
  rw [scaled_christoffel]
  rfl

theorem dgamma_small {d : ℝ} (hd : d < 2)
    (hx : Tendsto x atTop (cocompact SpatialPoint))
    (h : ∀ᶠ i in atTop, ContDiffAt ℝ (⊤:ℕ∞) g (x i))
    (hp : ∀ᶠ i in atTop, (g (x i)).PosDef)
    (hg : Tendsto (fun i => g (x i)) atTop (𝓝 1))
    (hf : Tendsto (fun y => ‖y‖ • (fun i => tensorPartialDerivative i g y))
      (cocompact SpatialPoint) (𝓝 0))
    (hs : Tendsto (fun y => ‖y‖^2 • (fun i j => tensorPartialDerivative i (tensorPartialDerivative j g) y))
      (cocompact SpatialPoint) (𝓝 0))
    (a k j l : SpatialIndex) :
    Tendsto (fun i => (radial d (x i))⁻¹ * partialD a (fun y => gamma g y k j l) (x i))
      atTop (𝓝 0) := by
  simp only [inv_radial]
  apply rescale_down hd hx
  have ht := (christoffel_continuity a k j l).2.tendsto.comp
    (hg.prodMk_nhds ((hf.comp hx).prodMk_nhds (hs.comp hx)))
  have e : metricChristoffelDerivativeJet 1 0 0 a k j l = 0 := by
    simp [metricChristoffelDerivativeJet]
  change Tendsto _ _ (𝓝 (metricChristoffelDerivativeJet 1 0 0 a k j l)) at ht
  rw [e] at ht
  refine ht.congr' ?_
  filter_upwards [h,hp] with i hi pi
  change _ = ‖x i‖^(2:ℝ) * partialDerivative a (fun y => coordinateChristoffel g y k j l) (x i)
  rw [Real.rpow_two,partialDerivative_coordinateChristoffel hi pi.det_pos.ne']
  exact scaled_dchristoffel _ _ _ _ a k j l

end JSPPenrose.FixedProfileJet.Exterior
