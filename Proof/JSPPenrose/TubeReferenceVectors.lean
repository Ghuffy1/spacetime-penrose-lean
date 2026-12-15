import JSPPenrose.ProductReferenceMetric
import JSPPenrose.TaperedProjection

/-! Evaluate the two compact-strip forms on actual coordinate vectors of the open tube. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
namespace JSPPenrose.FixedProfileJet.ExhaustionData
open Bundle Manifold MeasureTheory Filter Set Metric
open scoped Topology ContDiff Manifold ENNReal NNReal


open AsymptoticEnd Bornology Exterior
open scoped RealInnerProductSpace Matrix.Norms.Elementwise

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
    [IsManifold (𝓡∂ 3) ∞ M] {data : SmoothInitialData M}
    {e : AsymptoticEnd M}

variable {f : M → ℝ} {p : M} {s k : ℝ}

variable {S : Type*} [TopologicalSpace S]
    {c : OpenPartialHomeomorph (ℝ × S) M} {r t : ℝ}
    {σ : HorizonSign} {B : ConnectedComponents (BoundaryPoint M) → HorizonSign}
    {A H : Set M} {μ : ℝ}

variable [ChartedSpace SurfacePoint S] [IsManifold (𝓡 2) ∞ S]
  {Y : EmbeddedSurface M S} {N : Y.UnitNormalField (data.traceShift σ k)}

open EmbeddedSurface

variable {X : Y.UnitNormalField data} {D η : ℝ}

variable [CompactSpace S]

open NormalCollarData

variable {a b : ℝ} [Fact (a < b)]

attribute [local instance] faceStripAtlas faceStripSmooth


open RestCorrection

variable {T : FaceTube X} {P : FaceProfile X σ D η}
    {d l u scale m : ℝ} {ha : -T.width < a} {hb : b < T.width}

variable {ε C : ℝ}

variable {result : SmoothInitialData M}

open EmbeddedSurface.UnitNormalField

variable {W Δ : ℝ} {Ω : Set M}
set_option maxHeartbeats 390000

local notation "𝓟₃" => ModelWithCorners.prod 𝓘(ℝ,ℝ) (𝓡 2)
local notation "Q" => ProductCollar.model
variable {x : ℝ × S} {R κ : ℝ}
set_option maxHeartbeats 500000

omit [CompactSpace S] [IsManifold (𝓡 2) ∞ S] in
theorem stripNorm_local {f g : ℝ × S → M} (he : f =ᶠ[𝓝 x] g) (v : ℝ × SurfacePoint) :
    stripNorm data f x v = stripNorm data g x v := by
  let h : M → SpatialPoint → ℝ := fun p w => data.tangentNorm p w
  change h (f x) (mfderiv 𝓟₃ (𝓡∂ 3) f x v) = h (g x) (mfderiv 𝓟₃ (𝓡∂ 3) g x v)
  have hv := congrArg (fun d => (d v : SpatialPoint)) (he.mfderiv_eq (I:=𝓟₃) (I':=𝓡∂ 3))
  exact congr (congrArg h he.self_of_nhds) hv

theorem FaceTube.reference_vectors (T : FaceTube X) (ha : -T.width < a) (hb : b < T.width)
    (hx : x.1 ∈ Ioo a b) (v : ℝ × SurfacePoint) :
    ∃ p : S × Icc a b, compactTime p = x.1 ∧ ∃ w : SpatialTangent p,
      (ProductCollar.referenceData (left:=a) (right:=b) Y data).metric.inner p w w =
        v.1^2 + Y.inducedMetric data x.2 v.2 v.2 ∧
      (T.original ha hb).metric.inner p w w = stripNorm data T.chart x v ^ 2 := by
  let A := ProductCollar.compactTimeChart (nativeLeft:=a) (nativeRight:=b) (S:=S)
  have hxt : x ∈ A.target := by
    rw [show A.target = _ from ProductCollar.compactTimeChart_target]
    exact ⟨hx,mem_univ _⟩
  let p := A.symm x
  let w := mfderiv 𝓟₃ (𝓡∂ 3) A.symm x v
  have hc : ContMDiffAt 𝓟₃ (𝓡∂ 3) ∞ A.symm x :=
    ProductCollar.compactTimeChart_inverse_smooth.contMDiffAt (A.open_target.mem_nhds hxt)
  have hpx : timeFirstInclusion p = x := A.right_inv hxt
  refine ⟨p,congrArg Prod.fst hpx,w,?_,?_⟩
  · have hi : ProductCollar.rechartedInclusion ∘ A.symm =ᶠ[𝓝 x]
        (fun y : ℝ × S => (y.2,y.1)) := by
      filter_upwards [A.open_target.eventually_mem hxt] with z hz
      have he := congrArg Prod.swap (A.right_inv hz)
      exact he
    have hd := hi.mfderiv_eq (I:=𝓟₃) (I':=Q)
    rw [mfderiv_comp x (ProductCollar.rechartedInclusion_smooth.mdifferentiableAt (by simp))
      (hc.mdifferentiableAt (by simp)),mfderiv_prodMk mdifferentiableAt_snd mdifferentiableAt_fst,
      mfderiv_snd,mfderiv_fst] at hd
    have hv : (mfderiv (𝓡∂ 3) Q ProductCollar.rechartedInclusion p w : SurfacePoint × ℝ) =
          (v.2,v.1) := congrArg (fun d => (d v : SurfacePoint × ℝ)) hd
    rw [ProductCollar.referenceData_metric_apply]
    rw [hv]
    rfl
  · let G := compactMap (left:=a) (right:=b) T.chart
    have hp' : G ∘ A.symm =ᶠ[𝓝 x] T.chart := by
      filter_upwards [A.open_target.eventually_mem hxt] with z hz
      exact congrArg T.chart (A.right_inv hz)
    rw [← stripNorm_local (data:=data) hp' v,stripNorm,data.tangentNorm_sq]
    have hG : ContMDiff (𝓡∂ 3) (𝓡∂ 3) ∞ G :=
      compactMap_smooth T.chart T.forward (T.contains ha hb)
    rw [mfderiv_comp x (hG.mdifferentiableAt (by simp)) (hc.mdifferentiableAt (by simp))]
    exact (compactInitialData_fields data T.chart T.forward T.backward
      (T.contains ha hb) p w w).1

end JSPPenrose.FixedProfileJet.ExhaustionData
