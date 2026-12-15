import JSPPenrose.KruskalGraphGerm

/-! Smooth extension of the future unit normal by division of the Killing field at the bifurcation sphere. -/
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

lemma nulls_across (F : Static.Isotropic.Realization S C) (h : P.Calibrated m)
    (hr : D.Bifurcate) :
    ∃ g, D.Extends (nullPair F) g ∧ ∀ᶠ y in 𝓝 D.p, D.A.t y = 0 → g y = 0 := by
  obtain ⟨b,hb,hb'⟩ := (bifurcate_extension F h hr).2
  obtain ⟨a,Y,hf⟩ := factors hr
  have hz : D.root a Y D.p = 0 := by simp [root,D.face]
  have hv : (D.root a Y D.p)^2 < 1 := by rw [hz]; norm_num
  have hs := smooth_root hf
  refine ⟨fun y => bifurcation m (D.root a Y y) (b y),⟨?_,?_⟩,?_⟩
  · unfold SmoothNear
    filter_upwards [hb,hs,(hs.self_of_nhds.continuousAt.pow 2).eventually (gt_mem_nhds hv)]
      with y hy hn hv'
    exact (bifurcation_smooth m (D.root a Y y,b y) hv').comp y (hn.prodMk hy)
  · filter_upwards [hb',pull_root hf] with y hy hj
    intro ht
    rw [hy ht,hj ht,nullPair,Static.s,
      bifurcation_extends_kruskal h.mass (P.positive _) (P.bounds _).2]
  · exact Eventually.of_forall fun y ht => by simp [root,ht,bifurcation]

theorem same_face {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {f : M → E}
    {a b : SpatialPoint → E} (ha : D.Extends f a) (hb : D.Extends f b) :
    ∀ᶠ y in 𝓝 D.p, D.A.t y = 0 → a y = b y := by
  filter_upwards [ha.1,hb.1,eventually_eventually_nhds.mpr (ha.2.and hb.2)] with y h₁ h₂ hj
  intro ht
  apply tendsto_nhds_unique_of_frequently_eq h₁.continuousAt.tendsto h₂.continuousAt.tendsto
  exact ((D.A.approach ht).and_eventually hj).mono fun z hz =>
    (hz.2.1 hz.1).trans (hz.2.2 hz.1).symm

def residual (D : Patch S) (m : ℝ) (g : SpatialPoint → Space) (y : SpatialPoint) :=
  generator m (g y) - fderiv ℝ g y (D.X y)

lemma residual_smooth (hg : D.Extends (coords F) g) : SmoothNear (D.residual m g) D.p := by
  filter_upwards [hg.1,D.X_reg] with y hy hx
  exact ((generator_smooth m).contDiffAt.comp y hy).sub
    ((hy.fderiv_right (m := ∞) (by simp)).clm_apply hx)

theorem smooth_normal (h : P.Calibrated m) (hg : D.Extends (coords F) g)
    (hr : (∃ f, D.RegularBranch m f) ∨ D.Bifurcate) :
    ∃ n : SpatialPoint → Space, SmoothNear n D.p ∧
      ∀ᶠ y in 𝓝 D.p, generator m (g y) = D.u y • n y + fderiv ℝ g y (D.X y) := by
  have hd := residual_smooth hg
  have he : ∃ n : SpatialPoint → Space, SmoothNear n D.p ∧
      ∀ᶠ y in 𝓝 D.p, D.residual m g y = D.u y • n y := by
    rcases hr with ⟨f,hf⟩ | hb
    · have hu := D.u_reg.self_of_nhds.continuousAt.eventually_ne hf.positive.ne'
      refine ⟨fun y => (D.u y)⁻¹ • D.residual m g y,?_,?_⟩
      · filter_upwards [hu,D.u_reg,hd] with y hy hr' hy'
        exact (hr'.inv hy).smul hy'
      exact hu.mono fun _ hy => (smul_inv_smul₀ hy _).symm
    obtain ⟨a,ha,h₀⟩ := nulls_across F h hb
    have he' : D.Extends (nullPair F) (fun y => (g y).1) :=
      ⟨hg.1.mono fun _ hy => hy.fst,hg.2.mono fun _ hy ht => congrArg Prod.fst (hy ht)⟩
    apply D.A.quotient D.face D.u_reg (hb.horizon.mono fun _ hy ht => (hy ht).1)
      hb.transverse.ne' hd
    filter_upwards [same_face he' ha,h₀,hb.horizon] with y hy hz hj
    intro ht
    rw [residual,generator_zero m _ ((hy ht).trans (hz ht)),(hj ht).2.1,map_zero,sub_zero]
  obtain ⟨n,hn,hs⟩ := he
  exact ⟨n,hn,hs.mono fun _ hy => sub_eq_iff_eq_add.mp hy⟩

end Patch
end Robinson

end JSPPenrose.FixedProfileJet.ExhaustionData
