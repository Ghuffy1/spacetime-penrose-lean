import JSPPenrose.BrayHalfFoldCommuting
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

local instance BrayHalfFoldPotentialMeas : MeasurableSpace M := borel M
local instance BrayHalfFoldPotentialBorel : BorelSpace M := ⟨rfl⟩

variable (A : BrayFold data U) {z : A.Double} {u : A.Double → ℝ}

local instance BrayHalfFoldPotentialDoubleMeas : MeasurableSpace A.Double := borel A.Double
local instance BrayHalfFoldPotentialDoubleBorel : BorelSpace A.Double := ⟨rfl⟩

variable {B : BrayFold data V} {C : BrayFold data W}
local notation "I₃" => (𝓡∂ 3)


structure Potential (M : Type*) [TopologicalSpace M]
    [ChartedSpace (EuclideanHalfSpace 3) M] [IsManifold (𝓡∂ 3) ∞ M] where
  v : M → M → ℝ
  smooth : ∀ p, ContMDiffAt I₃ 𝓘(ℝ,ℝ) ∞ (v p) p
  changeChart : ∀ p, ∀ᶠ x in 𝓝 p, ∃ a, v p =ᶠ[𝓝 x] fun y => a + v x y

namespace Potential

def direct (hf : ContMDiff I₃ 𝓘(ℝ,ℝ) ∞ f) : Potential M :=
  ⟨fun _ => f,hf,fun _ => Eventually.of_forall fun _ =>
    ⟨0,Eventually.of_forall fun _ => (zero_add _).symm⟩⟩

def parity (τ s : Bool) : ℝ := if τ && s then -1 else 1

variable {A} (F : Potential M) {τ σ : Bool}

def Respects (A : BrayFold data U) (τ : Bool) : Prop :=
  ∀ p ∈ A.O, ∃ a, ∀ᶠ y in 𝓝 p,
    F.v (A.R p) (A.R y) = a + parity τ true * F.v p y

def chartVal (A : BrayFold data U) (τ s : Bool) (z y : A.Double) :=
  parity τ s * F.v (A.port s z) (A.port s y)

def liftedVal (A : BrayFold data U) (τ : Bool) (z : A.Double) :=
  F.chartVal A τ (A.branch z) z

variable {F}

theorem Respects.by_port (h : F.Respects A τ) (hz : z ∈ (A.port s).source) :
    ∃ a, F.liftedVal A τ z =ᶠ[𝓝 z] fun y => a + F.chartVal A τ s z y := by
  by_cases he : A.branch z = s
  · refine ⟨0,?_⟩
    unfold liftedVal
    rw [he]
    exact Eventually.of_forall fun _ => (zero_add _).symm
  have he' : A.branch z = !s := by cases s <;> cases h' : A.branch z <;> simp_all
  have ht := A.branch_mem z
  rw [he'] at ht
  obtain ⟨ho,ht'⟩ := A.port_overlap hz ht
  obtain ⟨a,ha⟩ := h _ ho
  refine ⟨parity τ (!s) * a,?_⟩
  filter_upwards [ht',((A.port s).continuousAt hz).eventually ha] with y hy h₁
  unfold liftedVal chartVal
  rw [he',ht'.self_of_nhds,hy,comp_apply,comp_apply,h₁]
  cases τ <;> cases s <;> norm_num [parity]
  ring

theorem Respects.overlap (h : F.Respects A τ) (z : A.Double) :
    ∀ᶠ x in 𝓝 z, ∃ a, F.liftedVal A τ z =ᶠ[𝓝 x] fun y => a + F.liftedVal A τ x y := by
  let s := A.branch z
  have hs : z ∈ (A.port s).source := A.branch_mem z
  filter_upwards [(A.port s).open_source.eventually_mem hs,
    ((A.port s).continuousAt hs).eventually (F.changeChart _)] with x hx hx'
  obtain ⟨a,ha⟩ := hx'
  obtain ⟨b,hb⟩ := h.by_port hx
  refine ⟨parity τ s * a - b,?_⟩
  filter_upwards [hb,((A.port s).continuousAt hx).eventually ha] with y hy hy'
  change F.chartVal A τ s z y = _
  rw [hy]
  unfold chartVal
  rw [hy']
  ring

def Respects.lift (h : F.Respects A τ) : Potential A.Double where
  v := F.liftedVal A τ
  smooth := fun z => contMDiffAt_const.mul
    ((F.smooth _).comp z (A.port_at (A.branch_mem z)))
  changeChart := h.overlap

end Potential

end JSPPenrose.FixedProfileJet.ExhaustionData.BrayFold
