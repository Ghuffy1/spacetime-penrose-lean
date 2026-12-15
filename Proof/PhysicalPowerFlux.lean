import PhysicalMixedFlux

/-! The exponential-test work in (ordinary) intrinsic Riemannian volume. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace JSPPenrose.FixedProfileJet
open Filter Set Manifold Matrix SmoothCoordinateChart CoupledWarp ManifoldMixedGraph
open scoped Topology ContDiff Manifold
variable {M : Type*} [TopologicalSpace M] [T2Space M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [IsManifold (𝓡∂ 3) ∞ M]

def physicalPowerWork (data : SmoothInitialData M) (p : OriginalProfileInput M) (k : ℝ) (η : M → ℝ) (q : M) : ℝ :=
  let H := IntrinsicFixedProfileSecondMap.height data p.prescribed p.function p.scale p.hscale
  let S := IntrinsicFixedProfileSecondMap.scalarLoad data p.prescribed p.function p.scale p.hscale p.homotopy
    p.delta p.capillarity p.epsilon p.penaltySize p.sourceWeight p.penaltyZero p.penaltyOne p.penalty
  let flux := fun V => physicalFluxPair data p.function p.prescribed p.scale p.homotopy p.hscale V q
  Real.exp (2*k*p.prescribed q)/(Real.exp (2*H q)*profileLapse p.scale (H q))*
    (2*η q*flux η+(η q)^2*(2*k*flux p.prescribed-(profileSlope p.scale (H q)+2)*flux H))+
    profilePowerTest p.scale k (η q) (p.prescribed q) (H q)*S q

omit [T2Space M] in
theorem physical_height_value_in_chart (c : SmoothCoordinateChart M) (data : SmoothInitialData M)
    (F Z : M → ℝ) (n : ℝ) (hn : 0<n) (x : SpatialPoint) (hx : x∈c.chart.target)
    (hf : MDifferentiableAt (𝓡∂ 3) 𝓘(ℝ,ℝ) F (c.chart.symm x)) :
    c.profileHeightInChart data n hn (Z ∘ c.chart.symm) (F ∘ c.chart.symm) x =
      IntrinsicFixedProfileSecondMap.height data Z F n hn (c.chart.symm x) := by
  rw [c.profileHeightInChart_eq_intrinsic_height data n hn Z F hx hf]
  unfold IntrinsicFixedProfileSecondMap.height IntrinsicFixedProfileSecondMap.slopeNormSq
  rw [←data.tangentNorm_sq,Real.sqrt_sq (data.tangentNorm_nonneg _ _)]

private theorem covector_work (T : CovariantTensor) (v z h d : CartesianPoint) (k η p : ℝ) :
    let L := fun w : CartesianPoint => tensorPairing T w z+w ⬝ᵥ d
    L (powerTestCovector k η p v z h)=2*η*L v+η^2*(2*k*L z-(p+2)*L h) := by
  intro L
  have split (a b e : ℝ) (u v w : CartesianPoint) :
      L (fun i => a*u i+b*v i+e*w i)=a*L u+b*L v+e*L w := by
    simp only [L,tensorPairing,dotProduct,Fin.sum_univ_three]
    ring
  have eq : powerTestCovector k η p v z h=fun i => (2*η)*v i+(η^2*(2*k))*z i+(-(η^2*(p+2)))*h i := by
    ext i
    dsimp only [powerTestCovector]
    ring
  rw [eq,split]
  ring

/-- The exponential test in a normal chart uses the actual differential
of the implicit height, including at points of zero first-field slope. -/
theorem physical_power_in_normal_chart (c : SmoothCoordinateChart M) (data : SmoothInitialData M)
    (p : OriginalProfileInput M) (k : ℝ) (η : M → ℝ) (x : SpatialPoint) (hx : x∈c.chart.target)
    (hg : c.metricInCoordinates data x=1)
    (hf : ContMDiffAt (𝓡∂ 3) 𝓘(ℝ,ℝ) 2 p.function (c.chart.symm x))
    (hz : ContMDiffAt (𝓡∂ 3) 𝓘(ℝ,ℝ) 1 p.prescribed (c.chart.symm x))
    (hη : MDifferentiableAt (𝓡∂ 3) 𝓘(ℝ,ℝ) η (c.chart.symm x)) :
    let q := c.chart.symm x
    let j := joinChartJet (c.metricInCoordinates data) (p.function ∘ c.chart.symm) (p.prescribed ∘ c.chart.symm) x
    let v := fun i => partialDerivative i (η ∘ c.chart.symm) x
    physicalPowerWork data p k η q=powerTestWork p.scale p.hscale j (c.tensorInCoordinates data x)
      p.homotopy k (η q) v p.delta p.capillarity p.epsilon p.penaltySize
      (p.sourceWeight q) (p.penaltyZero q) (p.penaltyOne q) p.penalty := by
  intro q j v
  let F := p.function
  let Z := p.prescribed
  let n := p.scale
  let H := IntrinsicFixedProfileSecondMap.height data Z F n p.hscale
  let S := IntrinsicFixedProfileSecondMap.scalarLoad data Z F n p.hscale p.homotopy p.delta p.capillarity
    p.epsilon p.penaltySize p.sourceWeight p.penaltyZero p.penaltyOne p.penalty
  let K := c.tensorInCoordinates data x
  let T := weightedTensor 1 1 n p.hscale j
  let d := vectorLoad 1 K n p.hscale p.homotopy j
  let flux := fun V => physicalFluxPair data F Z n p.homotopy p.hscale V q
  let L := fun a : CartesianPoint => tensorPairing T a j.2.1 + a ⬝ᵥ d
  have df := hf.mdifferentiableAt (by norm_num)
  have dz := hz.mdifferentiableAt (by norm_num)
  have dh := (IntrinsicFixedProfileSecondMap.height_contMDiffAt_one data Z F n p.hscale hz hf).mdifferentiableAt (by norm_num)
  have pc (V : M → ℝ) (hd : MDifferentiableAt (𝓡∂ 3) 𝓘(ℝ,ℝ) V q) :
      flux V=L (fun i => partialDerivative i (V ∘ c.chart.symm) x) :=
    physical_flux_in_normal_chart c data F Z V n p.homotopy p.hscale x hx hg df dz hd
  have fchart := (hf.comp x ((c.inverse_smooth.contMDiffAt (c.chart.open_target.mem_nhds hx)).of_le (by norm_num))).contDiffAt
  have heightDiff := original_chart_height_covector c data F Z n p.hscale x hx hf hz
  rw [chart_first_jet_eq_local_jet c data F Z x fchart,hg,inv_one] at heightDiff
  have hflux : flux H=L (heightCovector 1 n p.hscale j) := (pc H dh).trans (congrArg L heightDiff.symm)
  have zflux : flux Z=L j.2.1 := pc Z dz
  have ηflux : flux η=L v := pc η hη
  have heightValue : height 1 n p.hscale j=H q := by
    have sq := (chart_slope_eq_coordinate_jet c data (F ∘ c.chart.symm) (Z ∘ c.chart.symm) x hx).symm.trans
      ((c.profileSlopeSquareInChart_eq_tangentNorm_sq data F hx df).trans (data.tangentNorm_sq _ _))
    simp only [hg,inv_one] at sq
    unfold height
    rw [sq]
    rfl
  have val : j.1=Z q := rfl
  have bulk : S q=scalarLoad 1 K n p.hscale p.homotopy p.delta p.capillarity p.epsilon p.penaltySize
      (p.sourceWeight q) (p.penaltyZero q) (p.penaltyOne q) p.penalty j := by
    have e := original_chart_scalar_bulk c data F Z n p.homotopy p.delta p.capillarity p.epsilon p.penaltySize p.hscale
      p.sourceWeight p.penaltyZero p.penaltyOne p.penalty x hx hf hz
    simp only [canonicalCoordinateBulk,hg,inv_one,Function.comp_apply] at e
    exact mul_left_cancel₀ (c.volumeDensity_pos data hx).ne' e.symm
  change Real.exp (2*k*Z q)/(Real.exp (2*H q)*profileLapse n (H q))*
    (2*η q*flux η+(η q)^2*(2*k*flux Z-(profileSlope n (H q)+2)*flux H))+
    profilePowerTest n k (η q) (Z q) (H q)*S q=_
  rw [ηflux,zflux,hflux,←heightValue,←val,bulk]
  exact congrArg (fun e => Real.exp (2*k*j.1)/(Real.exp (2*height 1 n p.hscale j)*
    profileLapse n (height 1 n p.hscale j))*e+_) (covector_work T v j.2.1 (heightCovector 1 n p.hscale j)
      d k (η q) (profileSlope n (height 1 n p.hscale j))).symm

end JSPPenrose.FixedProfileJet
#print axioms JSPPenrose.FixedProfileJet.physical_power_in_normal_chart
