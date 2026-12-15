import JSPPenrose.KruskalHorizonData

/-! Smoothness and injective derivative of the null-coordinate map on the entire open exterior. -/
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

variable {j : SpatialPoint → M} {y : SpatialPoint}

omit [T2Space M] [IsManifold (𝓡∂ 3) ∞ M] in
lemma composite_rate {Y : Type} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    (hj : ContMDiffAt 𝓘(ℝ, SpatialPoint) (𝓡∂ 3) ∞ j y)
    {f : M → Y} (hf : ContMDiffAt (𝓡∂ 3) 𝓘(ℝ, Y) ∞ f (j y)) (v : SpatialPoint) :
    fderiv ℝ (f ∘ j) y v = mvfderiv (I := 𝓡∂ 3) f (j y)
      (mfderiv 𝓘(ℝ, SpatialPoint) (𝓡∂ 3) j y v) := by
  have h := mvfderiv_comp_apply y (hf.mdifferentiableAt (by simp))
    (hj.mdifferentiableAt (by simp)) v
  rw [mvfderiv_eq_fderiv] at h
  exact h

lemma polar_smooth (F : Static.Isotropic.Realization S C) (hm : 0 < m)
    (hj : ContMDiffAt 𝓘(ℝ, SpatialPoint) (𝓡∂ 3) ∞ j y) :
    ContDiffAt ℝ ∞ (coords F ∘ j) y := by
  have hL := contMDiffAt_iff_contDiffAt.mp ((P.regular _).comp y hj)
  have hT := contMDiffAt_iff_contDiffAt.mp ((F.time_smooth _).comp y hj)
  have hA := contMDiffAt_iff_contDiffAt.mp ((C.angle_smooth hm _).comp y hj)
  have hw := (Kruskal.weight_smooth (l := P.L (j y)) (P.bounds _).2).comp y hL
  have hE (a : ℝ) : ContDiffAt ℝ ∞ (fun z => Real.exp (a * F.H₀ (j z))) y :=
    (contDiffAt_const.mul hT).exp
  rw [show coords F ∘ j = fun z => event m (P.L (j z)) (F.H₀ (j z)) (C.angle (j z)) from
    funext fun _ => coords_event F hm _]
  exact ((hw.mul (hE (-kappa m))).neg.prodMk (hw.mul (hE (kappa m)))).prodMk hA

lemma polar_injective (F : Static.Isotropic.Realization S C) (hm : 0 < m)
    (hj : ContMDiffAt 𝓘(ℝ, SpatialPoint) (𝓡∂ 3) ∞ j y)
    (hi : Function.Injective (mfderiv 𝓘(ℝ, SpatialPoint) (𝓡∂ 3) j y)) :
    Function.Injective (fderiv ℝ (coords F ∘ j) y) := by
  have hL := contMDiffAt_iff_contDiffAt.mp ((P.regular _).comp y hj)
  have hT := contMDiffAt_iff_contDiffAt.mp ((F.time_smooth _).comp y hj)
  have hA := contMDiffAt_iff_contDiffAt.mp ((C.angle_smooth hm _).comp y hj)
  have hid : coords F ∘ j =ᶠ[𝓝 y] fun z => event m (P.L (j z)) (F.H₀ (j z)) (C.angle (j z)) :=
    Eventually.of_forall fun _ => coords_event F hm _
  rw [injective_iff_map_eq_zero]
  intro v hv
  have h0 := square_curve (L := P.L ∘ j) hm (P.positive (j y)) (P.bounds (j y)).2
    (hL.differentiableAt (by simp)) (hT.differentiableAt (by simp))
    (hA.differentiableAt (by simp)) ((polar_smooth F hm hj).differentiableAt (by simp)) hid v
  rw [composite_rate hj (P.regular _),composite_rate hj (F.time_smooth _),
    composite_rate hj (C.angle_smooth hm _),hv] at h0
  by_contra hn
  have hv' : mfderiv 𝓘(ℝ, SpatialPoint) (𝓡∂ 3) j y v ≠ 0 :=
    fun h => hn (hi (h.trans (map_zero _).symm))
  have ht := S.g.metric.pos _ _ hv'
  have he := (F.initial_polar hm (j y) (mfderiv 𝓘(ℝ, SpatialPoint) (𝓡∂ 3) j y v)).trans h0.symm
  rw [he] at ht
  simp [square] at ht

end Patch
end Robinson

end JSPPenrose.FixedProfileJet.ExhaustionData
