import JSPPenrose.EndFaceTrace

/-! Transport an original unit normal into the half-space coordinates of the horizon. -/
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

variable {X : Type*} [TopologicalSpace X]
  [ChartedSpace (EuclideanHalfSpace 3) X] [IsManifold (𝓡∂ 3) ∞ X]
  {i : M → X} {x : X} {d : SmoothInitialData X}

variable {A : X → Space}

variable {R : Potentials d} {c : X → SpatialPoint} {ψ : SpatialPoint → X}

open EmbeddedSurface ContinuousLinearMap
variable {T : Type*} [TopologicalSpace T] [ChartedSpace SurfacePoint T] [IsManifold (𝓡 2) ∞ T]
  {Y : EmbeddedSurface X T} {p : T} {ν : SpatialTangent (Y.map p)}

def FlatFace (D : Patch S) (Y : EmbeddedSurface X T) (c : X → SpatialPoint) (p : T) :=
  ∀ᶠ q in 𝓝 p, D.A.t (c (Y.map q)) = 0

lemma FlatFace.tangent (h : D.FlatFace Y c p) (hc : Coordinate c (Y.map p))
    (w : SurfaceTangent p) :
    D.A.t (diff c (Y.map p) (Y.differential p w)) = 0 := by
  have he : D.A.t ∘ c ∘ Y.map =ᶠ[𝓝 p] fun _ => (0:ℝ) := h
  have hx := (Y.smoothEmbedding.contMDiff p).mdifferentiableAt (by simp)
  have hd := hc.reg.mdifferentiableAt (by simp)
  have hf : MDifferentiableAt 𝓘(ℝ, SpatialPoint) 𝓘(ℝ, ℝ) D.A.t (c (Y.map p)) :=
    mdifferentiableAt_iff_differentiableAt.mpr D.A.t.differentiableAt
  have hh := mvfderiv_comp_apply p hf (hd.comp p hx) w
  have h0 : mvfderiv (I := 𝓡 2) (D.A.t ∘ c ∘ Y.map) p =
      mvfderiv (I := 𝓡 2) (fun _ : T => (0:ℝ)) p := he.mfderiv_eq
  rw [h0,mvfderiv_const,zero_apply,mvfderiv_eq_fderiv,
    D.A.t.hasFDerivAt.fderiv,mfderiv_comp_apply p hd hx] at hh
  exact hh.symm

lemma FlatFace.orthogonal (h : D.FlatFace Y c p) (hc : Coordinate c (Y.map p))
    (hn : Y.IsUnitNormalAt d p ν) (hv : 0 < D.A.t (diff c (Y.map p) ν))
    (v : SpatialPoint) (he : D.A.t v = 0) :
    d.metric.inner (Y.map p) ν (axes c v (Y.map p)) = 0 := by
  let w := axes c v (Y.map p)
  let a := d.metric.inner (Y.map p) ν w
  have hw : w - a • ν ∈ Y.tangentPlane p := by
    rw [Y.tangentPlane_eq_normalKernel d p hn]
    change d.metric.inner (Y.map p) ν (w - a • ν) = 0
    rw [map_sub,map_smul,hn.1,smul_eq_mul,mul_one]
    exact sub_self _
  obtain ⟨u,hu⟩ := hw
  change Y.differential p u = w - a • ν at hu
  have ht := h.tangent hc u
  rw [hu,map_sub,map_smul,map_sub,map_smul,hc.axes_right v,he,smul_eq_mul,zero_sub,neg_eq_zero] at ht
  exact (mul_eq_zero.mp ht).resolve_right hv.ne'

lemma FlatFace.normal (h : D.FlatFace Y c p) (hc : Coordinate c (Y.map p))
    (hn : Y.IsUnitNormalAt d p ν) (hv : 0 < D.A.t (diff c (Y.map p) ν))
    (hg : ∀ v w, D.G z v w = d.metric.inner (Y.map p) (axes c v (Y.map p))
      (axes c w (Y.map p))) : D.FaceNormal z (diff c (Y.map p) ν) := by
  refine ⟨?_,?_,hv⟩
  · rw [hg,hc.axes_left,hn.1]
  intro v he
  rw [hg,hc.axes_left]
  exact h.orthogonal hc hn hv v he

end Patch
end Robinson

end JSPPenrose.FixedProfileJet.ExhaustionData
