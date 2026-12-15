import JSPPenrose.StationaryPotentials

/-! Restriction to the positive set and transport of the normalized static energy to the original data. -/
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



variable {X : Type*} [TopologicalSpace X]
  [ChartedSpace (EuclideanHalfSpace 3) X] [IsManifold (𝓡∂ 3) ∞ X]
  {i : M → X} {x : X} {d : SmoothInitialData X}

structure Restriction (S : Slice P) (R : Potentials d) (i : M → X) where
  openMap : Topology.IsOpenEmbedding i
  smooth : ContMDiff (𝓡∂ 3) (𝓡∂ 3) ∞ i
  r : X → M
  inverse : Function.LeftInverse r i
  r_reg : ∀ y, ContMDiffAt (𝓡∂ 3) (𝓡∂ 3) ∞ r (i y)
  first : ∀ y (v w : SpatialTangent y), S.g.metric.inner y v w =
    d.metric.inner (i y) (mfderiv (𝓡∂ 3) (𝓡∂ 3) i y v) (mfderiv (𝓡∂ 3) (𝓡∂ 3) i y w)
  second : ∀ y (v w : SpatialTangent y), S.g.secondFundamentalForm y v w =
    d.secondFundamentalForm (i y) (mfderiv (𝓡∂ 3) (𝓡∂ 3) i y v)
      (mfderiv (𝓡∂ 3) (𝓡∂ 3) i y w)
  lapse : ∀ y, S.u y = R.u (i y)
  shift : ∀ y, mfderiv (𝓡∂ 3) (𝓡∂ 3) i y (S.X y) = R.Y (i y)

variable {R : Potentials d}
namespace Restriction
open ContinuousLinearMap
variable (H : Restriction S R i)

def original (hi : Set.range i = (𝓡∂ 3).interior X) : Patch.Original S d i where
  openMap := H.openMap
  interior := hi
  smooth := H.smooth
  r := H.r
  inverse := H.inverse
  r_reg := H.r_reg
  first := H.first
  second := H.second

include H
lemma norm (y : M) : R.N (i y) = P.s y := by
  rw [Potentials.N,S.lapse,H.first,H.shift,H.lapse]

lemma onto (y : M) : Function.Surjective (mfderiv (𝓡∂ 3) (𝓡∂ 3) i y) := by
  let L : SpatialPoint →L[ℝ] SpatialPoint := mfderiv (𝓡∂ 3) (𝓡∂ 3) i y
  have h : Function.Injective (mfderiv (𝓡∂ 3) (𝓡∂ 3) i y) := by
    rw [injective_iff_map_eq_zero]
    intro v hv
    by_contra hn
    have h0 := S.g.metric.pos y v hn
    rw [H.first,hv,map_zero] at h0
    exact lt_irrefl _ h0
  exact (LinearMap.injective_iff_surjective (f := L.toLinearMap)).mp h

lemma transport (f : X → ℝ) (hf : ContMDiff (𝓡∂ 3) 𝓘(ℝ, ℝ) ∞ f)
    (y : M) (v : SpatialTangent y) : mvfderiv (I := 𝓡∂ 3) (f ∘ i) y v =
      mvfderiv (I := 𝓡∂ 3) f (i y) (mfderiv (𝓡∂ 3) (𝓡∂ 3) i y v) :=
  mvfderiv_comp_apply y ((hf _).mdifferentiableAt (by simp))
    ((H.smooth _).mdifferentiableAt (by simp)) v

lemma gradient (y : M) :
    mfderiv (𝓡∂ 3) (𝓡∂ 3) i y (S.g.gradient P.s y) = d.gradient R.N (i y) := by
  let W := mfderiv (𝓡∂ 3) (𝓡∂ 3) i y (S.g.gradient P.s y)
  have he (v : SpatialTangent (i y)) : d.metric.inner (i y) W v =
      d.metric.inner (i y) (d.gradient R.N (i y)) v := by
    obtain ⟨w,rfl⟩ := H.onto y v
    unfold W
    rw [← H.first,S.g.gradient_pairing,d.gradient_pairing,← H.transport R.N R.regular,
      show R.N ∘ i = P.s from funext H.norm]
  by_contra hn
  have hh := d.metric.pos (i y) _ (sub_ne_zero.mpr hn)
  change 0 < d.metric.inner (i y) (W - d.gradient R.N (i y)) _ at hh
  rw [map_sub (d.metric.inner _),sub_apply,he,sub_self] at hh
  exact lt_irrefl _ hh

lemma force (y : M) (v : SpatialTangent y) :
    S.force y v = R.force (i y) (mfderiv (𝓡∂ 3) (𝓡∂ 3) i y v) := by
  rw [Slice.force,Potentials.force,H.second,H.shift,← H.transport R.u R.lapse,
    show R.u ∘ i = S.u from (funext H.lapse).symm]

theorem value (ht : S.twistFree) (y : M) : R.quotient (i y) = P.Z y := by
  rw [Potentials.quotient,Potentials.energy,Static.Z,Static.d,H.norm,S.energy ht,
    H.force,H.gradient,H.lapse]

end Restriction
end Robinson

end JSPPenrose.FixedProfileJet.ExhaustionData
