import JSPPenrose.BrayHalfCylinderIntegrals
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

local instance BrayHalfKineticMeas : MeasurableSpace M := borel M
local instance BrayHalfKineticBorel : BorelSpace M := ⟨rfl⟩

variable (A : BrayFold data U) {z : A.Double} {u : A.Double → ℝ}

local instance BrayHalfKineticDoubleMeas : MeasurableSpace A.Double := borel A.Double
local instance BrayHalfKineticDoubleBorel : BorelSpace A.Double := ⟨rfl⟩

variable {B : BrayFold data V} {C : BrayFold data W}
local notation "I₃" => (𝓡∂ 3)

open FixedProfileJet.Exterior
variable {c : SmoothCoordinateChart M} {r R T S a : ℝ} {θ : M → ℝ} {x : SpatialPoint} {i : Fin 3}

variable {A} [T2Space M]


def kinetic (data : SmoothInitialData M) (W : Set M) (f : M → ℝ) :=
  ∫ x in W, speed data f x ^ 2 ∂data.volume

def squareMass (data : SmoothInitialData M) (W : Set M) (f : M → ℝ) :=
  ∫ x in W, f x ^ 2 ∂data.volume

def annulus (c : SmoothCoordinateChart M) (r R : ℝ) :=
  chartOuterTail c r \ chartOuterTail c R

omit [T2Space M] in
theorem measurable_annulus (c : SmoothCoordinateChart M) (r R : ℝ) :
    MeasurableSet (annulus c r R) :=
  (tail_open c _).measurableSet.diff (tail_open c _).measurableSet

omit [T2Space M] in
theorem annulus_norm (hx : p ∈ annulus c r R) : r < ‖c.chart p‖ ∧ ‖c.chart p‖ ≤ R :=
  ⟨hx.1.2,le_of_not_gt fun hh => hx.2 ⟨hx.1.1,hh⟩⟩

omit [T2Space M] in
theorem annulus_ball (ht : R < T) : annulus c r R ⊆ ballSide c T :=
  fun _ hx _ => (annulus_norm hx).2.trans_lt ht

theorem kinetic_nn (data : SmoothInitialData M) (W : Set M) (f : M → ℝ) :
    0 ≤ kinetic data W f := integral_nonneg (fun _ => sq_nonneg _)

theorem squareMass_nn (data : SmoothInitialData M) (W : Set M) (f : M → ℝ) :
    0 ≤ squareMass data W f := integral_nonneg (fun _ => sq_nonneg _)

theorem speed_sq_continuous (data : SmoothInitialData M) (hf : ContMDiff I₃ 𝓘(ℝ,ℝ) ∞ f) :
    Continuous (fun x => speed data f x ^ 2) :=
  (data.defining_gradient_norm_continuous _ hf).pow 2

theorem kinetic_mono (h : W ⊆ V)
    (hi : IntegrableOn (fun x => speed data f x ^ 2) V data.volume) :
    kinetic data W f ≤ kinetic data V f :=
  setIntegral_mono_set hi (Eventually.of_forall fun _ => sq_nonneg _) (Eventually.of_forall h)

theorem squareMass_mono (h : W ⊆ V) (hi : IntegrableOn (fun x => f x ^ 2) V data.volume) :
    squareMass data W f ≤ squareMass data V f :=
  setIntegral_mono_set hi (Eventually.of_forall fun _ => sq_nonneg _) (Eventually.of_forall h)

theorem kinetic_add (hd : Disjoint W V) (hv : MeasurableSet V)
    (hi : IntegrableOn (fun x => speed data f x ^ 2) (W ∪ V) data.volume) :
    kinetic data (W ∪ V) f = kinetic data W f + kinetic data V f :=
  setIntegral_union hd hv (hi.mono_set subset_union_left) (hi.mono_set subset_union_right)

end JSPPenrose.FixedProfileJet.ExhaustionData.BrayFold
