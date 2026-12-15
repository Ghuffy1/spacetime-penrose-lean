import JSPPenrose.KruskalTwoJet
import JSPPenrose.KruskalTimelike

/-! Normal contraction of the Kruskal acceleration gives the spatial Lie derivative. -/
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

lemma covector_rate (g : MetricField) (X : SpatialPoint → SpatialPoint)
    (x v w : SpatialPoint) (hg : DifferentiableAt ℝ g x) (hX : DifferentiableAt ℝ X x) :
    fderiv ℝ (fun y => g y (X y) w) x v =
    fderiv ℝ (fun y => g y (X x) w) x v + g x (fderiv ℝ X x v) w := by
  rw [fderiv_clm_apply (hg.clm_apply hX) (differentiableAt_const w),
    fderiv_clm_apply (hg.clm_apply (differentiableAt_const (X x))) (differentiableAt_const w),
    fderiv_clm_apply hg hX,fderiv_clm_apply hg (differentiableAt_const (X x))]
  simp [add_comm]

lemma Matches.symmetry (h : D.Matches m g z) (v w : SpatialPoint) :
    D.G z v w = D.G z w v := by rw [h.first,h.first,bil_symm]

def bending (m : ℝ) (g : SpatialPoint → Space) (s : ℝ) (z v : SpatialPoint) (n : Space) :=
  acceleration m s (g z) (vel g v z) (second g z v v) n

theorem lie_bending {n : Space}
    (h : ∀ᶠ y in 𝓝 z, D.Matches m g y)
    (he : generator m (g z) = D.u z • n + fderiv ℝ g z (D.X z))
    (hG : DifferentiableAt ℝ D.G z) (hX : DifferentiableAt ℝ D.X z)
    (hN : DifferentiableAt ℝ D.N z) (v : SpatialPoint) :
    D.u z * bending m g (D.N z) z v n = lieDerivative D.G D.X z v v := by
  have hz := h.self_of_nhds
  have hr : Kruskal.product ∘ g =ᶠ[𝓝 z] Kruskal.capacity ∘ D.N := h.mono fun _ hy => hy.norm
  have ht := tangent_rate m hz.regular hN hz.below hr v (D.X z)
  have hk := killing_rate m hz.regular hN hz.below hr v
  have h₁ : (fun y => bil m (D.N y) (vel g v y) (vel g (D.X z) y)) =ᶠ[𝓝 z]
      fun y => D.G y (D.X z) v := by
    filter_upwards [h] with y hy
    rw [bil_symm]
    exact (hy.first _ _).symm
  have h₂ : (fun y => bil m (D.N y) (vel g v y) (vel g v y)) =ᶠ[𝓝 z]
      fun y => D.G y v v := h.mono fun _ hy => (hy.first _ _).symm
  have h₃ : (fun y => bil m (D.N y) (vel g v y) ((generator m ∘ g) y)) =ᶠ[𝓝 z]
      fun y => D.G y (D.X y) v := by
    filter_upwards [h] with y hy
    rw [bil_symm]
    exact hy.dual v
  rw [h₁.fderiv_eq,h₂.fderiv_eq] at ht
  rw [h₃.fderiv_eq,covector_rate _ _ _ _ _ hG hX,he,acceleration_add,acceleration_smul] at hk
  change _ + acceleration _ _ _ _ _ (vel g (D.X z) z) = _ at hk
  rw [ht] at hk
  rw [lieDerivative,hz.symmetry v (fderiv ℝ D.X z v),bending]
  linarith only [hk]

end Patch
end Robinson

end JSPPenrose.FixedProfileJet.ExhaustionData
