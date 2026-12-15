import JSPPenrose.HorizonParameters
import JSPPenrose.HorizonPolar
import JSPPenrose.KruskalImmersion

/-! Invertibility of the combined lapse and angle map at every horizon type. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
namespace JSPPenrose.FixedProfileJet.ExhaustionData
open Bundle Manifold MeasureTheory Filter Set Metric
open scoped Topology ContDiff Manifold ENNReal NNReal

namespace Robinson

universe u
variable {M : Type u} [TopologicalSpace M] [T2Space M]
  [ChartedSpace (EuclideanHalfSpace 3) M] [IsManifold (𝓡∂ 3) ∞ M]

open SmoothInitialData SmoothFlow
open scoped Develop.Instances
set_option synthInstance.maxHeartbeats 110000


set_option maxHeartbeats 2500000
variable {P : Static M} {m : ℝ} {S : Slice P} {C : P.Isotropic m}

namespace Patch
variable (D : Patch S) {z : SpatialPoint}

open SchwarzschildGraph Static.Isotropic.Realization

variable {D} {future : Bool}

open Kruskal
variable {F : Static.Isotropic.Realization S C} {g : SpatialPoint → Kruskal.Space}

open ContinuousLinearMap
namespace Parameter
variable (R : Parameter D F) {a : SpatialPoint → SpatialPoint}

lemma select_kernel {v : SpatialPoint} (hv : fderiv ℝ R.T D.p v = 0) :
    (fderiv ℝ R.q D.p v).1 = 0 ∨ (fderiv ℝ R.q D.p v).2 = 0 := by
  have hq := (R.nulls.1.self_of_nhds.differentiableAt (by simp)).hasFDerivAt
  have hd := ((R.agrees.1.self_of_nhds.differentiableAt (by simp)).hasFDerivAt).mul
    ((R.smooth.differentiableAt (by simp)).hasFDerivAt)
  have he := R.factor
  cases hc : R.left
  · right
    have hj : (fun y => (R.q y).2) =ᶠ[𝓝 D.p] R.T * R.B := by
      filter_upwards [he] with y hy
      simpa only [hc,Bool.false_eq_true,↓reduceIte,Pi.mul_apply] using hy
    have hf := hq.snd.unique (hd.congr_of_eventuallyEq hj)
    change ((snd ℝ ℝ ℝ).comp (fderiv ℝ R.q D.p)) v = 0
    rw [hf]
    simp [R.zero,hv]
  left
  have hj : (fun y => (R.q y).1) =ᶠ[𝓝 D.p] R.T * R.B := by
    filter_upwards [he] with y hy
    simpa only [hc,↓reduceIte,Pi.mul_apply] using hy
  have hf := hq.fst.unique (hd.congr_of_eventuallyEq hj)
  change ((fst ℝ ℝ ℝ).comp (fderiv ℝ R.q D.p)) v = 0
  rw [hf]
  simp [R.zero,hv]

def imageMap (a : SpatialPoint → SpatialPoint) (x : SpatialPoint) : Space := (R.q x,a x)

theorem extends_image (ha : D.Extends C.angle a) : D.Extends (coords F) (R.imageMap a) := by
  refine ⟨(R.nulls.1.and ha.1).mono fun _ ht => ht.1.prodMk ht.2,?_⟩
  filter_upwards [R.nulls.2, ha.2] with y h₁ h₂
  intro ht
  exact Prod.ext (h₁ ht) (h₂ ht)

theorem open_polar (hm : 0 < m) (h0 : D.N D.p = 0) (ha : D.Extends C.angle a)
    (hu : ∀ᶠ y in 𝓝 D.p, ‖a y‖ = 1) : map (polar R.T a) (𝓝 D.p) = 𝓝 (a D.p) := by
  have hr := R.agrees.1.self_of_nhds
  have hA := ha.1.self_of_nhds
  have hp : ContDiffAt ℝ ∞ (polar R.T a) D.p := (contDiffAt_const.add hr).smul hA
  suffices hi : Function.Injective (fderiv ℝ (polar R.T a) D.p) by
    simpa [polar,R.zero] using local_surjection hp hi
  rw [injective_iff_map_eq_zero]
  intro v hv
  obtain ⟨ht,hv'⟩ := polar_kernel hr R.zero hA hu hv
  by_contra hn
  have hpos := D.positive hn
  rw [seam_pullback hm h0 (R.extends_image ha)] at hpos
  have hq := (R.nulls.1.self_of_nhds.differentiableAt (by simp)).hasFDerivAt
  have hd := (hq.prodMk (hA.differentiableAt (by simp)).hasFDerivAt).fderiv
  unfold imageMap at hpos
  rw [hd] at hpos
  rcases R.select_kernel ht with he|he <;> simp [square,he,hv'] at hpos

end Parameter
end Patch
end Robinson

end JSPPenrose.FixedProfileJet.ExhaustionData
