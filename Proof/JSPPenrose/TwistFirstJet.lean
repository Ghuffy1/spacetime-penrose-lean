import JSPPenrose.TwistFaceScalar

/-! Intrinsic signed horizon identities on the original data, before any construction of the static metric. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
namespace JSPPenrose.FixedProfileJet.ExhaustionData
open Bundle Manifold MeasureTheory Filter Set Metric
open scoped Topology ContDiff Manifold ENNReal NNReal

namespace Robinson.Twist

open SmoothInitialData SmoothFlow FiberBundle Module ContinuousLinearMap

variable {X : Type*} [TopologicalSpace X]
  [ChartedSpace (EuclideanHalfSpace 3) X] [IsManifold (𝓡∂ 3) ∞ X]
  {x : X} {d : SmoothInitialData X} {R : Potentials d} {V W : SpatialVectorField X}

set_option maxHeartbeats 2500000
set_option synthInstance.maxHeartbeats 105000

open EmbeddedSurface
local notation "δ" => mvfderiv (I := 𝓡∂ 3)
variable {T : Type*} [TopologicalSpace T] [ChartedSpace SurfacePoint T] [IsManifold (𝓡 2) ∞ T]
  {Y : EmbeddedSurface X T} {p : T}
  {n : ∀ p, SpatialTangent (Y.map p)} {σ : T → Bool} {m : ℝ}
  {f : X → ℝ}

open SchwarzschildGraph

lemma normal_differential (h : Y.IsUnitNormalAt d p (n p))
    (hf : ContMDiffAt (𝓡∂ 3) 𝓘(ℝ, ℝ) ∞ f (Y.map p))
    (he : ∀ᶠ z in 𝓝 p, f (Y.map z) = 0) (v : SpatialTangent (Y.map p)) :
    δ f (Y.map p) v = d.metric.inner (Y.map p) (n p) v * δ f (Y.map p) (n p) := by
  let a := d.metric.inner (Y.map p) (n p) v
  have hw : v - a • n p ∈ Y.tangentPlane p := by
    rw [Y.tangentPlane_eq_normalKernel d p h]
    change d.metric.inner (Y.map p) (n p) (v - a • n p) = 0
    rw [map_sub,map_smul,h.1,smul_eq_mul,mul_one]
    exact sub_self _
  obtain ⟨u,hu⟩ := hw
  change Y.differential p u = v - a • n p at hu
  have hz : f ∘ Y.map =ᶠ[𝓝 p] fun _ => (0:ℝ) := he
  have h0 : mvfderiv (I := 𝓡 2) (f ∘ Y.map) p =
      mvfderiv (I := 𝓡 2) (fun _ : T => (0:ℝ)) p := hz.mfderiv_eq
  have hd := mvfderiv_comp_apply p (hf.mdifferentiableAt (by simp))
    ((Y.smoothEmbedding.contMDiff p).mdifferentiableAt (by simp)) u
  rw [h0,mvfderiv_const,zero_apply] at hd
  change 0 = δ f (Y.map p) (Y.differential p u) at hd
  rw [hu,map_sub,map_smul,smul_eq_mul] at hd
  exact sub_eq_zero.mp hd.symm

variable (H : Equations R) (L : Patch.SignedSurface Y R n σ m)
include L

lemma boundary_norm (p : T) : R.N (Y.map p) = 0 := by
  simp only [Potentials.N,L.shift,map_smul,smul_apply,smul_eq_mul,(L.normal p).1]
  cases σ p <;> simp [Patch.sign] <;> ring

lemma boundary_force (p : T) :
    d.metric.inner (Y.map p) (electric R (Y.map p)) (n p) = kappa m := by
  rw [electric_pair,L.gravity]

include H
lemma boundary_rate (p : T) : δ R.N (Y.map p) (n p) = 2 * R.u (Y.map p) * kappa m := by
  have hs := H.skew (Y.map p) (n p) (n p)
  have hh : d.metric.inner (Y.map p) (rotation R (Y.map p) (n p)) (n p) = 0 := by
    linarith only [hs]
  rw [H.derivative,boundary_force L,L.shift,map_smul,map_smul,smul_apply,smul_eq_mul,hh]
  ring

lemma projected_zero (p : T) : projected R (Y.map p) = 0 := by
  apply inner_zero d
  let v := projected R (Y.map p)
  have hh := normal_differential (n := n) (L.normal p) (R.regular (Y.map p))
    (Eventually.of_forall (boundary_norm L)) v
  rw [boundary_rate H L] at hh
  have h := H.project v
  rw [hh,aligned,L.shift,map_smul,smul_eq_mul,map_smul,smul_apply,smul_eq_mul,boundary_force L] at h
  change d.metric.inner (Y.map p) v v ≤ 0
  cases hσ : σ p <;> simp only [hσ,Patch.sign,Bool.false_eq_true,ite_false,ite_true] at h <;>
    linarith only [h]

lemma current_zero (p : T) : current R (Y.map p) = 0 := by
  have h := projected_zero H L p
  change R.N (Y.map p) • electric R (Y.map p) - current R (Y.map p) = 0 at h
  rwa [boundary_norm L,zero_smul,zero_sub,neg_eq_zero] at h

end Robinson.Twist

end JSPPenrose.FixedProfileJet.ExhaustionData
