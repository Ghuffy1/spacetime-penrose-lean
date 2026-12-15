import JSPPenrose.BrayHalfRollTube
import JSPPenrose.BrayHalfRollScaled

/-! A compact parameterization of the transition region. -/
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

local instance BrayHalfRollParamMeas : MeasurableSpace M := borel M
local instance BrayHalfRollParamBorel : BorelSpace M := ⟨rfl⟩

local notation "I₃" => (𝓡∂ 3)

namespace Smoothing
open _root_.JSPPenrose.FixedProfileJet.ExhaustionData.AMOuter
open _root_.JSPPenrose.FixedProfileJet.ExhaustionData.AMOuter.FoldBox
open JSPPenrose.BrayHalf.Rounding NormalCollarChart
open FixedProfileJet.Exterior

variable [T2Space M]
  {S : Type*} [TopologicalSpace S] [ChartedSpace SurfacePoint S] [IsManifold (𝓡 2) ∞ S]
  {J : OpenPartialHomeomorph (ℝ × S) M} {D D₁ D₂ : SmoothInitialData M}
  {r a δ ε B E R q : ℝ} {φ : M → ℝ} {c : SmoothCoordinateChart M}
  {x y : SpatialPoint} {b z : S}

variable {s₀ τ : ℝ} {H : FoldBox D₁ g r J}

abbrev Params (S : Type*) := ℝ × ℝ × S

def location (J : OpenPartialHomeomorph (ℝ × S) M) (v : Params S) : M :=
  J (v.1 * v.2.1, v.2.2)

def shifted (x : SpatialPoint) (s τ : ℝ) := setTime (s * radius τ) x

theorem first_mem (H : FoldBox D₁ g r J) (τ : ℝ) (z : S) :
    (((0:ℝ)*τ,z) : ℝ × S) ∈ J.source := by
  rw [H.mem_source]
  simpa only [zero_mul] using (show (0:ℝ) ∈ Ioo (-r) r from
    ⟨neg_lt_zero.mpr H.radius,H.radius⟩)

theorem first_chart (H : FoldBox D₁ g r J) (τ : ℝ) (z : S) :
    location J (0,τ,z) ∈ (H.localChart z).chart.source := by
  have hs := first_mem H τ z
  have hx := H.chart_cover (J.map_source hs)
  rw [J.left_inv hs] at hx
  exact hx

theorem location_cont (H : FoldBox D₁ g r J) (τ : ℝ) (z : S) :
    ContinuousAt (location J) (0,τ,z) :=
  (J.continuousAt (first_mem H τ z)).comp
    (f:=fun v : Params S => (v.1*v.2.1,v.2.2))
    ((continuousAt_fst.mul continuousAt_snd.fst).prodMk continuousAt_snd.snd)

omit [T2Space M] [IsManifold (𝓡 2) ∞ S] in
theorem location_time (H : FoldBox D₁ g r J) {v : Params S}
    (hv : v.1*v.2.1 ∈ Ioo (-r) r) : g (location J v) = v.1*v.2.1 :=
  H.time _ hv _

theorem next_cont {X : Type*} [TopologicalSpace X] {U : X → SpatialPoint}
    {P Q : X → ℝ} {p : X} (hu : ContinuousAt U p) (hp : ContinuousAt P p) (hq : ContinuousAt Q p) :
    ContinuousAt (fun y => shifted (U y) (P y) (Q y)) p := by
  have h₀ : ContinuousAt (fun y => U y 0) p :=
    (EuclideanSpace.proj (𝕜:=ℝ) (0 : SpatialIndex)).continuous.continuousAt.comp hu
  exact hu.add (((hp.mul (rad_smooth.continuous.continuousAt.comp hq)).sub h₀).smul continuousAt_const)

theorem location_limit (H : FoldBox D₁ g r J) (τ : ℝ) (z : S) :
    ∀ᶠ v in 𝓝 ((0,τ,z) : Params S), location J v ∈ (H.localChart z).chart.source ∧
      (H.localChart z).chart (location J v) 0 = v.1 * v.2.1 := by
  have hs := first_chart H τ z
  have ht : ContinuousAt (fun v : Params S => v.1 * v.2.1) (0,τ,z) :=
    continuousAt_fst.mul continuousAt_snd.fst
  have hr := (H.mem_source _).mp (first_mem H τ z)
  filter_upwards [(location_cont H τ z).eventually
    ((H.localChart z).chart.open_source.mem_nhds hs), ht.eventually (isOpen_Ioo.mem_nhds hr)]
    with v hv h₀
  exact ⟨hv,(H.chart_value z hv).trans (location_time H h₀)⟩

end Smoothing
end JSPPenrose.FixedProfileJet.ExhaustionData.BrayFold
