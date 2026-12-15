import JSPPenrose.ResponseEnergyLoads

/-! Eight scalar evaluations determine both the principal form and the drift pairing. This representation compares coefficients on different tangent spaces. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
namespace JSPPenrose.IntrinsicFixedProfileSecondMap
open MeasureTheory Metric Filter Set
open EllipticPdes.Sobolev EllipticPdes.Regularity JSPPenrose.NonlinearEvans
open scoped Topology ContDiff RealInnerProductSpace ENNReal NNReal Matrix.Norms.Elementwise

open Bundle Manifold CoupledWarp ProfileHomotopy
open scoped Manifold

abbrev PairingState := ((ℝ × ℝ) × (ℝ × ℝ)) × ((ℝ × ℝ) × (ℝ × ℝ))

def pairingOutputs (n : ℝ) (hn : 0 < n) (z : PairingState) : ℝ × ℝ :=
  let h := profileHeight n hn z.1.1
  let r := z.1.1.2
  let s := z.1.2.1
  let a := profileLapse n h
  let d := 1 + a^2 * r^2
  let w := Real.exp (2*h) * a * Real.sqrt d
  let f := normSquareFluxWeight (profileLapse n) h (r^2)
  let C := (profileSlope n h + 4) / normSquareResponse (profileLapse n) h (r^2) * f^2
  let k := tensorFactor s
  (4*w*(z.1.2.2 - C*z.2.1.1*z.2.1.2),
    (max (1-s) 0 * w) * (k*(f*z.2.2.1) - C*(k*(f*z.2.2.2))*z.2.1.1))

theorem pairing_outputs_continuous (n : ℝ) (hn : 0 < n) : Continuous (pairingOutputs n hn) := by
  let h (z : PairingState) := profileHeight n hn z.1.1
  let a (z : PairingState) := profileLapse n (h z)
  let d (z : PairingState) := 1 + a z ^ 2 * z.1.1.2 ^ 2
  let f (z : PairingState) := normSquareFluxWeight (profileLapse n) (h z) (z.1.1.2 ^ 2)
  let r (z : PairingState) := normSquareResponse (profileLapse n) (h z) (z.1.1.2 ^ 2)
  have hh : Continuous h := (profileHeight_contDiff n hn).continuous.comp (continuous_fst.comp continuous_fst)
  have ha : Continuous a := (profileLapse_contDiff n).continuous.comp hh
  have hd : Continuous d := continuous_const.add ((ha.pow 2).mul
    ((continuous_snd.comp (continuous_fst.comp continuous_fst)).pow 2))
  have pd (z : PairingState) : 0 < d z := by unfold d; positivity
  have hf : Continuous f := ha.div hd.sqrt (fun z => (Real.sqrt_pos.mpr (pd z)).ne')
  have hr : Continuous r := by
    simp only [r,normSquareResponse,logarithmicSlope_profileLapse]
    exact continuous_const.add (((profileSlope_contDiff n).continuous.comp hh).mul
      (continuous_const.sub (hd.inv₀ (fun z => (pd z).ne'))))
  have pr (z : PairingState) : 0 < r z := normSquareResponse_pos (profileLapse n)
    (profileLapse_pos n) (profileLapse_monotone hn.le) _ _ (sq_nonneg _)
  have hC : Continuous (fun z => (profileSlope n (h z) + 4) / r z * f z^2) :=
    ((((profileSlope_contDiff n).continuous.comp hh).add continuous_const).div hr
      (fun z => (pr z).ne')).mul (hf.pow 2)
  have hw : Continuous (fun z => Real.exp (2*h z) * a z * Real.sqrt (d z)) :=
    ((Real.continuous_exp.comp (continuous_const.mul hh)).mul ha).mul hd.sqrt
  have ht : Continuous (fun z : PairingState => tensorFactor z.1.2.1) :=
    tensorFactor_continuous.comp (continuous_fst.comp (continuous_snd.comp continuous_fst))
  unfold pairingOutputs
  dsimp only
  change Continuous (fun z : PairingState =>
    (4*(Real.exp (2*h z) * a z * Real.sqrt (d z))*
      (z.1.2.2 - (profileSlope n (h z) + 4) / r z * f z^2*z.2.1.1*z.2.1.2),
     (max (1-z.1.2.1) 0 * (Real.exp (2*h z) * a z * Real.sqrt (d z))) *
      (tensorFactor z.1.2.1*(f z*z.2.2.1) -
      ((profileSlope n (h z) + 4) / r z * f z^2)*(tensorFactor z.1.2.1*(f z*z.2.2.2))*z.2.1.1)))
  fun_prop

end JSPPenrose.IntrinsicFixedProfileSecondMap
