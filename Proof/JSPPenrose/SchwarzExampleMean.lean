import JSPPenrose.SchwarzExampleBase
import JSPPenrose.SchwarzExampleSurface
import JSPPenrose.OriginalBoundaryConditions

/-! The unit sphere is minimal. At an outermost radial maximum beyond it the outward expansion is positive. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
namespace JSPPenrose.FixedProfileJet.ExhaustionData
open Bundle Manifold MeasureTheory Filter Set Metric
open scoped Topology ContDiff Manifold ENNReal NNReal

namespace SchwarzExample
open scoped RealInnerProductSpace
local notation "V" => SpatialPoint
local notation "I₃" => 𝓡∂ 3
local notation "δ" => mvfderiv (I:=𝓡∂ 3)

variable {X : Type*} [TopologicalSpace X] [T2Space X]
    [ChartedSpace (EuclideanHalfSpace 3) X] [IsManifold (𝓡∂ 3) ∞ X]

namespace Base
variable (B : Base X) {p : X} {y : V}

variable {S : Type*} [TopologicalSpace S] [ChartedSpace SurfacePoint S] [IsManifold (𝓡 2) ∞ S]
    {Y : EmbeddedSurface X S} {q : S}
set_option synthInstance.maxHeartbeats 150000
open Robinson.KIDSeam FiberBundle

theorem strictAtMax (N : Y.UnitNormalField B.d) (hp : Y.map q ∈ B.C)
    (hr : 1 < ‖B.x (Y.map q)‖) (hm : IsLocalMax (B.f ∘ Y.map) q)
    (hn : 0 ≤ δ B.f (Y.map q) (N.value q)) :
    0 < N.meanCurvature q := by
  let : RiemannianBundle (SurfaceTangent : S → Type _) :=
    ⟨(Y.inducedSmoothRiemannianMetric B.d).toRiemannianMetric⟩
  let b : OrthonormalBasis (Fin 2) ℝ (SurfaceTangent q) :=
    (stdOrthonormalBasis ℝ (SurfaceTangent q)).reindex
      (finCongr (by change Module.finrank ℝ SurfacePoint = 2; simp [SurfacePoint]))
  have hd : 0 < N.meanCurvature q * δ B.f (Y.map q) (N.value q) := by
    rw [N.meanCurvature_eq_secondFundamentalForm_sum q b,Finset.sum_mul]
    apply Finset.sum_pos _ Finset.univ_nonempty
    intro i _
    have h₁ := surfaceMaximum Y B.d (B.fReg.comp Y.smoothEmbedding.contMDiff) hm (b i)
    rw [hessian_restriction N B.f (B.fReg _) (b i) (b i),
      B.tangential hp _ (B.radiusCritical (Y:=Y) hm (b i))] at h₁
    have hv : Y.differential q (b i) ≠ 0 :=
      (map_ne_zero_iff _ (Y.differential_injective q)).mpr (b.orthonormal.ne_zero i)
    exact lt_of_lt_of_le (mul_pos (div_pos (sub_pos.mpr hr)
      (add_pos (B.pos _) one_pos))
      (B.flat.metric.pos _ _ hv)) (sub_nonpos.mp h₁)
  exact pos_of_mul_pos_left hd hn

theorem meanZero (N : Y.UnitNormalField B.d)
    (hb : ∀ p : S, Y.map p ∈ (I₃).boundary X) (q : S) :
    N.meanCurvature q = 0 := by
  have hh (t : S) := (B.onBoundary _).mp (hb t)
  have he : B.f ∘ Y.map = fun _ => (1/2:ℝ) := by
    ext t
    simp [f,quadraticRadius,(hh t).2]
  have hm : IsLocalMax (B.f ∘ Y.map) q := by
    rw [he]
    exact Eventually.of_forall (fun _ => le_rfl)
  have hz := B.maxNormal N (hh q).1 hm
  have hzero (v : SurfaceTangent q) : Y.surfaceHessian B.d (B.f ∘ Y.map) q v v = 0 := by
    have ha := Y.surfaceHessian_apply_of_field B.d
      (B.fReg.comp Y.smoothEmbedding.contMDiff |>.contMDiffAt (x:=q))
      (mdifferentiableAt_extend (𝓡 2) SurfacePoint v) v
    rw [FiberBundle.extend_apply_self,he] at ha
    rw [he,ha]
    simp [mvfderiv_const]
  let : RiemannianBundle (SurfaceTangent : S → Type _) :=
    ⟨(Y.inducedSmoothRiemannianMetric B.d).toRiemannianMetric⟩
  let b := stdOrthonormalBasis ℝ (SurfaceTangent q)
  rw [N.meanCurvature_eq_secondFundamentalForm_sum q b]
  apply Finset.sum_eq_zero
  intro i _
  have ha := hzero (b i)
  rw [hessian_restriction N B.f (B.fReg _) (b i) (b i),
    B.tangential (hh q).1 _ (B.radiusCritical (Y:=Y) hm (b i)), (hh q).2] at ha
  have hmul : N.secondFundamentalForm q (b i) (b i) *
      δ B.f (Y.map q) (N.value q) = 0 := by simpa using ha
  exact (mul_eq_zero.mp hmul).resolve_right hz

theorem marginal : B.d.HasMarginalBoundary := by
  apply B.d.hasMarginalBoundary_iff_exists_signs.mpr
  refine ⟨fun _ => .future, fun p => ?_⟩
  rw [B.expansion]
  exact B.meanZero B.d.boundaryUnitNormal (fun z => z.property) p

end Base

end SchwarzExample

end JSPPenrose.FixedProfileJet.ExhaustionData
