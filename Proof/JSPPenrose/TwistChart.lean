import JSPPenrose.TwistContraction
import JSPPenrose.TwistTransfer

/-! Pull the force and both spatial gradients into the one-sided coordinate system. -/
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
variable {K : SpatialPoint → SpatialPoint → SpatialPoint → ℝ}

variable {X : Type*} [TopologicalSpace X]
  [ChartedSpace (EuclideanHalfSpace 3) X] [IsManifold (𝓡∂ 3) ∞ X]
  {i : M → X} {x : X} {d : SmoothInitialData X} {R : Potentials d}

open Twist

def strain (D : Patch S) (z v w : SpatialPoint) :=
  fderiv ℝ D.G z (D.X z) v w +
    D.G z (fderiv ℝ D.X z v) w + D.G z v (fderiv ℝ D.X z w)

def field (D : Patch S) (z v : SpatialPoint) :=
  2 * D.u z * fderiv ℝ D.u z v - D.strain z (D.X z) v

lemma strain_scale (r s : ℝ) (v w : SpatialPoint) :
    D.strain z (r • v) (s • w) = r * s * D.strain z v w := by
  simp only [strain,map_smul,smul_apply,smul_eq_mul]
  ring

lemma strain_cont {V W : SpatialPoint → SpatialPoint}
    (hv : ContinuousAt V D.p) (hw : ContinuousAt W D.p) :
    ContinuousAt (fun y => D.strain y (V y) (W y)) D.p := by
  have hg := D.g_reg.self_of_nhds
  have hx := D.X_reg.self_of_nhds
  have hd := (hg.fderiv_right (m := ∞) (by simp)).continuousAt
  have he := (hx.fderiv_right (m := ∞) (by simp)).continuousAt
  exact ((((hd.clm_apply hx.continuousAt).clm_apply hv).clm_apply hw).add
    ((hg.continuousAt.clm_apply (he.clm_apply hv)).clm_apply hw)).add
    ((hg.continuousAt.clm_apply hv).clm_apply (he.clm_apply hw))

lemma field_force : ∀ᶠ y in 𝓝 D.p, 0 < D.A.t y → ∀ v,
    D.field y v = 2 * D.u y * S.force (D.j y) (D.J y v) := by
  filter_upwards [stationary_near (D := D),D.g_reg,D.chart,
    eventually_eventually_nhds.mpr D.chart] with y he hg hj hh ht v
  have h : D.Admissible y := hj ht
  have hs := he ht (D.X y) v
  rw [lieDerivative,Change.value_rate (hg.differentiableAt (by simp)),tensor,
    h.2.2.2.1] at hs
  have hu : D.u =ᶠ[𝓝 y] S.u ∘ D.j := by
    filter_upwards [hh,D.A.t.continuous.continuousAt.eventually (lt_mem_nhds ht)]
      with z hz hp
    exact (hz hp).2.2.1
  rw [field,strain,pulled_deriv h (S.smooth _) hu,Slice.force]
  linarith only [hs]

def normalGrad (D : Patch S) (z : SpatialPoint) :=
  (D.G z).inverse (fderiv ℝ D.N z)

lemma normalGrad_push (h : D.Admissible z) (hi : (D.G z).IsInvertible)
    (hn : D.N =ᶠ[𝓝 z] P.s ∘ D.j) :
    D.J z (D.normalGrad z) = S.g.gradient P.s (D.j z) := by
  have he (v) : S.g.metric.inner (D.j z) (D.J z (D.normalGrad z)) v =
      S.g.metric.inner (D.j z) (S.g.gradient P.s (D.j z)) v := by
    obtain ⟨w,rfl⟩ := h.2.1 v
    have hu : D.G z (D.normalGrad z) = fderiv ℝ D.N z := (hi.inverse_apply_eq.mp rfl).symm
    rw [← h.2.2.2.2,hu,S.g.gradient_pairing,← pulled_deriv h (P.s_smooth _) hn]
  by_contra hne
  have hh := S.g.metric.pos _ _ (sub_ne_zero.mpr hne)
  rw [map_sub (S.g.metric.inner _),sub_apply,he,sub_self] at hh
  exact lt_irrefl _ hh

lemma projected_pull (O : Restriction S R i) {v : SpatialTangent (D.j z)}
    (hv : S.along P.s (D.j z) v) (w : SpatialTangent (i (D.j z))) :
    d.metric.inner (i (D.j z)) (mfderiv (𝓡∂ 3) (𝓡∂ 3) i (D.j z) v) w =
      mvfderiv (I := 𝓡∂ 3) R.N (i (D.j z)) w -
      (mvfderiv (I := 𝓡∂ 3) R.N (i (D.j z)) (R.Y (i (D.j z))) / R.u (i (D.j z)) ^ 2) *
      d.metric.inner (i (D.j z)) (R.Y (i (D.j z))) w := by
  obtain ⟨a,rfl⟩ := O.onto (D.j z) w
  rw [← O.first,hv,O.dN,O.dN,O.shift,O.lapse,O.shift_pair]

end Patch
end Robinson

end JSPPenrose.FixedProfileJet.ExhaustionData
