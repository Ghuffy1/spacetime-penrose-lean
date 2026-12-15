import JSPPenrose.MomentIntegral

/-! Localized lapse and shift representatives agree with the four physical component densities on an open neighborhood. -/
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

variable {e : AsymptoticEnd X} {M : Separation.State (Slots d)}
open Normalization

namespace Local
open Patch
set_option maxHeartbeats 2700000
set_option synthInstance.maxHeartbeats 140000
local notation "E" => SpatialPoint
local notation "J" => SpatialIndex
local notation "Half" => Set.range (𝓡∂ 3)
local notation "Ω" => interior (Set.range (𝓡∂ 3))
variable {o : X} {z : E} {u v : E → ℝ} {i j k : J}
local notation "C" => extChartAt (𝓡∂ 3) o
local notation "D" => fderiv ℝ

namespace Window
variable (P : Window o)


variable {a : X → ℝ} {p : ∀ x : X, SpatialTangent x →L[ℝ] ℝ}
open ContinuousLinearMap
open JetRegularity (Lower Test)


local notation "I₀" => interiorSmoothCoordinateChart o
local notation "U₀" => SmoothCoordinateChart.chart (interiorSmoothCoordinateChart o)

variable {r : ℝ} {P}

variable {b : Option J → E → ℝ}

structure Matches (P : Window o) (d : SmoothInitialData X) (b : Option J → E → ℝ)
    (R : Potentials d) (x : X) : Prop where
  scalar : R.u x = P.restore d (b none) x
  vector : R.Y x = ∑ i, P.restore d (b (some i)) x • P.dual d i x

lemma match_near (P : Window o) (d : SmoothInitialData X) (hb : ∀ i, ContDiff ℝ ∞ (b i)) :
    ∃ R : Potentials d, ∀ᶠ y in 𝓝 o, P.Matches d b R y := by
  obtain ⟨χ,_,hs⟩ := (SmoothBumpFunction.nhds_basis_tsupport (I := 𝓡∂ 3) o).mem_iff.mp P.near
  let a := P.restore d (b none)
  let Y : SpatialVectorField X := fun x => ∑ i, P.restore d (b (some i)) x • P.dual d i x
  have hu : C∞ (fun x => χ x * a x) := by
    intro y
    by_cases hy : y ∈ tsupport χ
    · exact χ.contMDiffAt.mul ((hs hy).restore_reg d (hb none))
    apply (contMDiffAt_const (c := (0:ℝ))).congr_of_eventuallyEq
    filter_upwards [(isClosed_tsupport χ).isOpen_compl.mem_nhds hy] with z hz
    simp [image_eq_zero_of_notMem_tsupport hz]
  have hY : Regular ((χ : X → ℝ) • Y) := by
    intro y
    by_cases hy : y ∈ tsupport χ
    · apply χ.contMDiffAt.smul_section
      exact ContMDiffAt.sum_section (t := fun i x => P.restore d (b (some i)) x • P.dual d i x)
        (s := Finset.univ) (fun i _ => ((hs hy).restore_reg d (hb (some i))).smul_section
          (P.dual_reg d i y))
    apply (contMDiffAt_zeroSection ℝ (SpatialTangent : X → Type _) (x := y)).congr_of_eventuallyEq
    filter_upwards [(isClosed_tsupport χ).isOpen_compl.mem_nhds hy] with z hz
    simp [zeroSection,image_eq_zero_of_notMem_tsupport hz]
  refine ⟨⟨_,_,hu,hY⟩,?_⟩
  filter_upwards [χ.eventuallyEq_one] with y hy
  change χ y = 1 at hy
  constructor
  · change χ y * a y = a y
    rw [hy,one_mul]
  · change χ y • Y y = Y y
    rw [hy,one_smul]

end Window
end Local
end Robinson.Moments

end JSPPenrose.FixedProfileJet.ExhaustionData
