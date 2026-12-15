import JSPPenrose.KruskalOriginalRigidity

/-! The normal and tangential first variations at a signed horizon. -/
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

lemma differential_tangent {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : SpatialPoint → E} {A : Face SpatialPoint} (hz : A.t z = 0)
    (hd : DifferentiableAt ℝ f z) (he : ∀ᶠ y in 𝓝 z, A.t y = 0 → f y = 0)
    {v : SpatialPoint} (hv : A.t v = 0) : fderiv ℝ f z v = 0 := by
  have ht : Tendsto (fun r : ℝ => z + r • v) (𝓝 0) (𝓝 z) := by
    have hc : Continuous (fun r : ℝ => z + r • v) := by fun_prop
    simpa using (hc.continuousAt (x := 0)).tendsto
  have hh : (fun r : ℝ => f (z + r • v)) =ᶠ[𝓝 0] fun _ => 0 := by
    filter_upwards [ht.eventually he] with r hr
    exact hr (by simp [hz,hv])
  exact (line_deriv hd v).unique ((hasDerivAt_const (0:ℝ) (0:E)).congr_of_eventuallyEq hh)

lemma face_linear {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {J : SpatialPoint →L[ℝ] E} {A : Face SpatialPoint} {ν : SpatialPoint}
    (ht : 0 < A.t ν) (h : ∀ v, A.t v = 0 → J v = 0) (v : SpatialPoint) :
    J v = (A.t v / A.t ν) • J ν := by
  have he := h (v - (A.t v / A.t ν) • ν) (by
    rw [map_sub,map_smul,smul_eq_mul,div_mul_cancel₀ _ ht.ne',sub_self])
  rw [map_sub,map_smul] at he
  exact sub_eq_zero.mp he

structure FaceNormal (D : Patch S) (z ν : SpatialPoint) : Prop where
  length : D.G z ν ν = 1
  orthogonal : ∀ v, D.A.t v = 0 → D.G z ν v = 0
  pointsIn : 0 < D.A.t ν

lemma FaceNormal.value {ν : SpatialPoint} (h : D.FaceNormal z ν) (v : SpatialPoint) :
    D.G z ν v = D.A.t v / D.A.t ν := by
  rw [face_linear h.pointsIn h.orthogonal v,h.length,smul_eq_mul,mul_one]

lemma derivative_N (hu : DifferentiableAt ℝ D.u z)
    (hG : DifferentiableAt ℝ D.G z) (hX : DifferentiableAt ℝ D.X z) (v : SpatialPoint) :
    fderiv ℝ D.N z v = 2*D.u z * fderiv ℝ D.u z v -
      (fderiv ℝ D.G z v (D.X z) (D.X z) +
        D.G z (fderiv ℝ D.X z v) (D.X z) + D.G z (D.X z) (fderiv ℝ D.X z v)) := by
  have hh := ((hu.hasFDerivAt.mul hu.hasFDerivAt).sub
    ((hG.clm_apply hX).clm_apply hX).hasFDerivAt).fderiv
  have he : D.N = D.u * D.u - (fun y => D.G y (D.X y) (D.X y)) := by
    ext y; simp [N,sq]
  rw [he,hh,fderiv_clm_apply (hG.clm_apply hX) hX,fderiv_clm_apply hG hX]
  simp [add_apply]
  ring

end Patch
end Robinson

end JSPPenrose.FixedProfileJet.ExhaustionData
