import JSPPenrose.SchwarzschildHorizontal
import JSPPenrose.SeamTransport

/-! A local half-space parametrization of the stationary slice and its one-sided data. -/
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

structure Patch {P : Static M} (S : Slice P) where
  A : Face SpatialPoint
  p : SpatialPoint
  face : A.t p = 0
  j : SpatialPoint → M
  G : SpatialPoint → Develop.Form SpatialPoint
  u : SpatialPoint → ℝ
  X : SpatialPoint → SpatialPoint
  g_reg : SmoothNear G p
  u_reg : SmoothNear u p
  X_reg : SmoothNear X p
  inv : (G p).IsInvertible
  chart : ∀ᶠ z in 𝓝 p, 0 < A.t z →
    ContMDiffAt 𝓘(ℝ, SpatialPoint) (𝓡∂ 3) ∞ j z ∧
    Function.Surjective (mfderiv 𝓘(ℝ, SpatialPoint) (𝓡∂ 3) j z) ∧
    u z = S.u (j z) ∧ mfderiv 𝓘(ℝ, SpatialPoint) (𝓡∂ 3) j z (X z) = S.X (j z) ∧
    ∀ v w : SpatialPoint, G z v w =
      S.g.metric.inner (j z) (mfderiv 𝓘(ℝ, SpatialPoint) (𝓡∂ 3) j z v)
        (mfderiv 𝓘(ℝ, SpatialPoint) (𝓡∂ 3) j z w)

namespace Patch
variable (D : Patch S) {z : SpatialPoint}


def N (y : SpatialPoint) := (D.u y)^2 - D.G y (D.X y) (D.X y)
def J (z : SpatialPoint) (v : SpatialPoint) : SpatialTangent (D.j z) :=
  mfderiv 𝓘(ℝ, SpatialPoint) (𝓡∂ 3) D.j z v

def Admissible (z : SpatialPoint) :=
  ContMDiffAt 𝓘(ℝ, SpatialPoint) (𝓡∂ 3) ∞ D.j z ∧
  Function.Surjective (D.J z) ∧ D.u z = S.u (D.j z) ∧ D.J z (D.X z) = S.X (D.j z) ∧
  ∀ v w, D.G z v w = S.g.metric.inner (D.j z) (D.J z v) (D.J z w)

lemma regular_N : SmoothNear D.N D.p :=
  by
    unfold SmoothNear at *
    filter_upwards [D.u_reg,D.g_reg,D.X_reg] with y hu hG hX
    exact (hu.pow 2).sub ((hG.clm_apply hX).clm_apply hX)

lemma on_side : ∀ᶠ y in 𝓝 D.p, 0 < D.A.t y → D.Admissible y ∧
    D.N y = P.s (D.j y) ∧ (D.G y).IsInvertible := by
  filter_upwards [D.chart,D.g_reg.self_of_nhds.continuousAt.eventually D.inv.eventually_nhds]
    with y hy hi
  intro ht
  have h : D.Admissible y := hy ht
  refine ⟨h,?_,hi⟩
  rw [N,h.2.2.1,h.2.2.2.2,h.2.2.2.1,S.lapse]

lemma one_deriv (hz : D.Admissible z) {Y : Type} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {f : M → Y} (hf : ContMDiffAt (𝓡∂ 3) 𝓘(ℝ, Y) ∞ f (D.j z)) (v : SpatialPoint) :
    fderiv ℝ (f ∘ D.j) z v = mvfderiv (I := 𝓡∂ 3) f (D.j z) (D.J z v) := by
  have h := mvfderiv_comp_apply z (hf.mdifferentiableAt (by simp))
    (hz.1.mdifferentiableAt (by simp)) v
  rw [mvfderiv_eq_fderiv] at h
  exact h

def proj (f : SpatialPoint → ℝ) (z : SpatialPoint) : SpatialPoint :=
  (D.G z).inverse (fderiv ℝ f z) - (fderiv ℝ f z (D.X z) / (D.u z)^2) • D.X z

lemma along (hz : D.Admissible z) (hi : (D.G z).IsInvertible)
    {f : M → ℝ} (hf : ContMDiffAt (𝓡∂ 3) 𝓘(ℝ, ℝ) ∞ f (D.j z))
    {a : SpatialPoint → ℝ} (ha : a =ᶠ[𝓝 z] f ∘ D.j) :
    S.along f (D.j z) (D.J z (D.proj a z)) := by
  intro w
  obtain ⟨v,rfl⟩ := hz.2.1 w
  rw [← hz.2.2.2.2,← hz.2.2.2.1,← hz.2.2.2.2,← hz.2.2.1,
    ← D.one_deriv hz hf v,← D.one_deriv hz hf (D.X z),proj,ha.fderiv_eq]
  have hG (w : Develop.Dual SpatialPoint) : D.G z ((D.G z).inverse w) = w :=
    (hi.inverse_apply_eq.mp rfl).symm
  rw [map_sub (D.G z),sub_apply,hG,map_smul,smul_apply,smul_eq_mul]

end Patch
end Robinson

end JSPPenrose.FixedProfileJet.ExhaustionData
