import JSPPenrose.VariationAdjoint
import JSPPenrose.HorizonFaceChart
import JSPPenrose.JetSymmetry

/-! Localization of arbitrary coordinate tests with a fixed compact chart cutoff. -/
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

structure Window (x : X) where
  χ : X → ℝ
  reg : C∞ χ
  compact : HasCompactSupport χ
  inside : tsupport χ ⊆ (extChartAt (𝓡∂ 3) x).source
  one : χ =ᶠ[𝓝 x] (fun _ => 1)

lemma window (x : X) : Nonempty (Window x) := by
  obtain ⟨b,_,hb⟩ := (SmoothBumpFunction.nhds_basis_tsupport (I := 𝓡∂ 3) x).mem_iff.mp
    (extChartAt_source_mem_nhds (I := 𝓡∂ 3) x)
  exact ⟨b,b.contMDiff,b.hasCompactSupport,hb,b.eventuallyEq_one⟩

namespace Window
variable (P : Window o)

def cut (P : Window o) (u : E → ℝ) (y : X) : ℝ := P.χ y * u (C y)

omit [T2Space X] in
lemma cut_reg (hu : ContDiff ℝ ∞ u) : C∞ (P.cut u) := by
  intro x
  by_cases h : x ∈ tsupport P.χ
  · exact (P.reg x).mul ((contMDiff_iff_contDiff.mpr hu).contMDiffAt.comp x
      (Chart.coord (P.inside h)).reg)
  apply (contMDiffAt_const (c := (0:ℝ))).congr_of_eventuallyEq
  filter_upwards [(isClosed_tsupport P.χ).isOpen_compl.mem_nhds h] with y hy
  simp [cut,image_eq_zero_of_notMem_tsupport hy]

omit [T2Space X] in
lemma cut_support (P : Window o) (u : E → ℝ) :
    tsupport (P.cut u) ⊆ tsupport P.χ ∩ (C) ⁻¹' tsupport u := by
  intro x hx
  have h : x ∈ tsupport P.χ := by
    apply closure_mono (show Function.support (P.cut u) ⊆ Function.support P.χ from ?_) hx
    intro y hy hn
    exact hy (by simp [cut,hn])
  refine ⟨h,?_⟩
  by_contra hn
  have ht := ((Chart.coord (P.inside h)).reg.continuousAt).preimage_mem_nhds
    ((isClosed_tsupport u).isOpen_compl.mem_nhds (show C x ∉ tsupport u from hn))
  exact (mem_closure_iff_nhds.mp hx _ ht).elim fun y hy =>
    hy.2 (by simp only [cut,mul_zero,image_eq_zero_of_notMem_tsupport (show C y ∉ tsupport u from hy.1)])

omit [T2Space X] in
lemma cut_compact (u : E → ℝ) : HasCompactSupport (P.cut u) :=
  P.compact.of_isClosed_subset (isClosed_tsupport _) fun _ h => (P.cut_support u h).1

omit [T2Space X] in
lemma cut_test {s : Set E} (hu : JetRegularity.Test (s ∩ Ω) u) : InteriorTest (P.cut u) := by
  refine ⟨P.cut_reg hu.reg,P.cut_compact _,?_⟩
  intro y hy
  have h := P.cut_support u hy
  have hi := (hu.supp h.2).2
  rw [interior_range_modelWithCornersEuclideanHalfSpace] at hi
  rw [← (𝓡∂ 3).compl_boundary]
  exact fun hn => ne_of_gt (show 0 < (C y) 0 from hi)
    ((Chart.edge (P.inside h.1)).mp hn)

end Window
end Local
end Robinson.Moments

end JSPPenrose.FixedProfileJet.ExhaustionData
