import JSPPenrose.BrayHalfKinetic
noncomputable section
namespace JSPPenrose.FixedProfileJet.ExhaustionData.BrayFold
open MeasureTheory Filter Set Metric Function
open scoped Topology ENNReal NNReal RealInnerProductSpace
set_option maxHeartbeats 1300000
set_option synthInstance.maxHeartbeats 60000
set_option backward.isDefEq.respectTransparency false
open Bundle Manifold TopologicalSpace
open scoped ContDiff Manifold Matrix.Norms.Elementwise
open OuterAtlas SheetDouble
open JSPPenrose.BrayHalf JSPPenrose.BrayHalf.Diffuse JSPPenrose.BrayHalf.Diffuse.Capacity
open JSPPenrose.BrayHalf.Transport

variable {M : Type*} [TopologicalSpace M]
  [ChartedSpace (EuclideanHalfSpace 3) M] [IsManifold (𝓡∂ 3) ∞ M]
  {data : SmoothInitialData M} {U V W O K L : Set M} {p : M}
  {s t : Bool} {f g : M → ℝ}

local instance BrayHalfCylinderShellMeas : MeasurableSpace M := borel M
local instance BrayHalfCylinderShellBorel : BorelSpace M := ⟨rfl⟩

variable (A : BrayFold data U) {z : A.Double} {u : A.Double → ℝ}

local instance BrayHalfCylinderShellDoubleMeas : MeasurableSpace A.Double := borel A.Double
local instance BrayHalfCylinderShellDoubleBorel : BorelSpace A.Double := ⟨rfl⟩

variable {B : BrayFold data V} {C : BrayFold data W}
local notation "I₃" => (𝓡∂ 3)

open FixedProfileJet.Exterior
variable {c : SmoothCoordinateChart M} {r R T S a : ℝ} {θ : M → ℝ} {x : SpatialPoint} {i : Fin 3}

variable {A} [T2Space M]


namespace Cylindrical

variable (he : Tail U c r)
include he

theorem estimate (hg : Axis.Flat data c r) (h : ContMDiff I₃ 𝓘(ℝ,ℝ) ∞ g) :
    1/10 * kinetic data (chartOuterTail c r ∩ ballSide c (25*r)) g +
      1/(1000*r^2) * squareMass data (annulus c (4*r) (5*r)) g ≤
    ∫ x in chartOuterTail c r ∩ ballSide c (25*r), backDensity data c r g x ∂data.volume := by
  let B := ballSide c (25*r)
  let W := chartOuterTail c r ∩ B
  let K := annulus c (4*r) (5*r)
  have hb : IsOpen B := he.ball_open (by linarith only [he.positive])
  have hw : MeasurableSet W := ((tail_open c _).inter hb).measurableSet
  have hs : W ⊆ U ∩ B := fun _ hx => ⟨he.inside hx.1,hx.2⟩
  have hk : K ⊆ W := fun _ hx =>
    ⟨tail_mono c (by linarith only [he.positive] : r ≤ 4*r) hx.1,
      annulus_ball (by linarith only [he.positive] : 5*r < 25*r) hx⟩
  have hm : MeasurableSet K := measurable_annulus _ _ _
  have hi := (integrable_ball data he (speed_sq_continuous data h) (25*r)).mono_set hs
  have hj : IntegrableOn (K.indicator (fun x => g x ^ 2)) W data.volume :=
    ((integrable_ball data he (h.continuous.pow 2) (25*r)).mono_set hs).indicator hm
  have hl := (integrable_ball data he (back_continuous data he h) (25*r)).mono_set hs
  have hv : (∫ x in W, K.indicator (fun x => g x ^ 2) x ∂data.volume) = squareMass data K g := by
    rw [setIntegral_indicator hm,inter_eq_self_of_subset_right hk]
    rfl
  change 1/10 * (∫ x in W, speed data g x ^ 2 ∂data.volume) +
    1/(1000*r^2) * squareMass data K g ≤ _
  rw [← hv,← integral_const_mul,← integral_const_mul,← integral_add (hi.const_mul _) (hj.const_mul _)]
  apply integral_mono_ae ((hi.const_mul _).add (hj.const_mul _)) hl
  filter_upwards [ae_restrict_mem hw] with x hx
  rw [Pi.add_apply]
  by_cases h₁ : x ∈ K
  · rw [Set.indicator_of_mem h₁]
    exact back_bound he hg h₁.1 (annulus_norm h₁).2 g
  rw [Set.indicator_of_notMem h₁,mul_zero,add_zero]
  exact back_lower he hg hx.1 hx.2 g

theorem front (hg : Axis.Flat data c r) (hf : ContMDiff I₃ 𝓘(ℝ,ℝ) ∞ f) :
    setEnergy data (U ∩ cube c (25*r)) f =
      setEnergy data (U \ chartOuterTail c r) f +
      kinetic data (chartOuterTail c r ∩ cube c (25*r)) f := by
  have ht : r < 25*r := by linarith only [he.positive]
  have ho := he.cube_open ht
  have hi := integrable_cube data he (density_continuous data hf) (he.positive.trans ht)
  rw [setEnergy,split_integral he (core_cube ht) ho hi]
  exact congrArg (_ + ·) (setIntegral_congr_fun ((tail_open c _).inter ho).measurableSet
    (fun _ hx => front_tail hg hx.1 f))

theorem back [SigmaCompactSpace M] (hi : ∀ p : M, (I₃).IsInteriorPoint p) (ho : IsOpen U)
    (hg : Axis.Flat data c r) (h : ContMDiff I₃ 𝓘(ℝ,ℝ) ∞ g) :
    setEnergy data (U \ chartOuterTail c r) g +
      (1/10 * kinetic data (chartOuterTail c r ∩ ballSide c (25*r)) g +
        1/(1000*r^2) * squareMass data (annulus c (4*r) (5*r)) g) ≤
    setEnergy (data.conformal (factor c r) (factor_smooth he) (factor_pos c he.positive))
      (U ∩ ballSide c (25*r)) g := by
  have ht : r < 25*r := by linarith only [he.positive]
  have hb := he.ball_open ht
  rw [set_energy_back _ hi he (ho.inter hb).measurableSet,
    split_integral he (core_ball ht) hb (integrable_ball data he (back_continuous data he h) _)]
  refine add_le_add (le_of_eq ?_) (estimate he hg h)
  exact setIntegral_congr_fun (ho.measurableSet.diff (tail_open c _).measurableSet)
    (fun _ hx => (back_core he hx.2 data g).symm)

end Cylindrical

end JSPPenrose.FixedProfileJet.ExhaustionData.BrayFold
