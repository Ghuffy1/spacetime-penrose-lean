import JSPPenrose.NullCompactVariations
import JSPPenrose.NullForbidden
import JSPPenrose.VariationCharge
import JSPPenrose.MixedChargeTests

/-! The supporting direction prescribes the four multiplier fluxes. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
namespace JSPPenrose.FixedProfileJet.ExhaustionData
open Bundle Manifold MeasureTheory Filter Set Metric
open scoped Topology ContDiff Manifold ENNReal NNReal

namespace Robinson.Moments
open Separation SmoothInitialData SmoothFlow FiberBundle Module Twist

variable {X : Type*} [TopologicalSpace X] [T2Space X]
  [ChartedSpace (EuclideanHalfSpace 3) X] [IsManifold (𝓡∂ 3) ∞ X]
  {d : SmoothInitialData X} {R : Potentials d}
  {x y : X} {V W : SpatialVectorField X} {f g w : X → ℝ}
attribute [local instance] Separation.cutMeasurable Separation.cutBorel
local notation "δ" => mvfderiv (I := 𝓡∂ 3)
local notation "C∞" => ContMDiff (𝓡∂ 3) 𝓘(ℝ, ℝ) ∞

variable {e : AsymptoticEnd X}
open Normalization RestCorrection
open scoped RealInnerProductSpace
namespace Velocity.Mixed
open Directions Feasible Parallel FarField Bornology
local notation "E" => SpatialPoint
local notation "𝓕" => cocompact SpatialPoint
local notation "χ" => e.chart.symm
local notation "𝐶" => e.toSmoothCoordinateChart
variable {A L A' L' : Operator X} {V₁ V₂ : SpatialVectorField X}
    {p p' : E} {Z : Dyads X} {k : ℝ}

open Directions.Conformal
variable {u : X → ℝ} {P : Potential e d} {a b a' b' : ℝ}
    {φ ψ φ' ψ' : Slots d → ℝ}

variable (B : Bulk e d P.forcing) (F : ScalarPart P u)
open Asymptotics AsymptoticEnd

namespace Light
variable (v : SpatialPoint)
open SchwarzschildGraph

variable [ConnectedSpace X] {q : ADMCharges (e.metricInCoordinates d) (e.tensorInCoordinates d)}

variable {v} (N : Multipliers (variations P u v))
lemma scalar_pair (hu : Scalar e u coulomb) (hd : e.HasRequiredDecay d) (hc : e.compactSet.Nonempty)
    (A : Adjoint R) (J : Interior P.forcing N.active R) (hf : Scalar e f coulomb) :
    Integrable (conformalPair R f) d.volume ∧
    8 * (∫ x, conformalPair R f x ∂d.volume) = 16 * Real.pi * 2 := by
  let : CompactSpace (BoundaryPoint X) := isCompact_iff_compactSpace.mp d.compact_boundary
  obtain ⟨Z,hZ⟩ := Dyads.build hd (0:SpatialPoint)
  obtain ⟨_,_,hs,hb⟩ := charge_samples hZ hf hd hc P.toWeight
  have hv : Direction (variations P u v) 0 ((8:ℝ) • confSample d P.forcing f) 0 0 2 := by
    simpa only [electricPart,displacement,zero_mul,one_mul,zero_add] using!
      Light.scalar (electricPart P hu hf hd hc) v (hb.smul 8)
  obtain ⟨ht,hp⟩ := conf_reg d hf.smooth
  obtain ⟨hi,he⟩ := J.complete e P.forcing_smooth A (Light.zero N) ht hp hb hs
  rw [← conf_pair]
  refine ⟨hi,?_⟩
  rw [← he]
  simpa only [map_smul,smul_eq_mul,confSample] using N.flat hv

lemma vector_pair (hu : Scalar e u coulomb) (hd : e.HasRequiredDecay d) (hc : e.compactSet.Nonempty)
    (A : Adjoint R) (J : Interior P.forcing N.active R) (hZ : Dyads.Matches e d Z p) :
    Integrable (Z.pairing R) d.volume ∧
    2 * (∫ x, Z.pairing R x ∂d.volume) = 16 * Real.pi * ⟪-v,(1/2:ℝ) • p⟫ := by
  let : CompactSpace (BoundaryPoint X) := isCompact_iff_compactSpace.mp d.compact_boundary
  obtain ⟨hs,hb,_⟩ := charge_samples hZ hu hd hc P.toWeight
  have hv : Direction (variations P u v) 0 ((2:ℝ) • dyadSample d P.forcing Z) 0 0
      ⟪-v,(1/2:ℝ) • p⟫ := by
    simpa only [spatialPart] using!
      Light.bulk (P:=P) (spatialPart d P.forcing hZ) v (hb.smul 2) u
  obtain ⟨hi,he⟩ := J.complete e P.forcing_smooth A (Light.zero N) (dyad_time Z d) (dyad_space Z d) hb hs
  rw [← dyad_pair]
  refine ⟨hi,?_⟩
  rw [← he]
  simpa only [map_smul,smul_eq_mul,dyadSample] using N.flat hv

end Light
end Velocity.Mixed
end Robinson.Moments

end JSPPenrose.FixedProfileJet.ExhaustionData
