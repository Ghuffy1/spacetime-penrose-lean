import JSPPenrose.BrayRoundEndpoint
import JSPPenrose.ADMFlux
import Mathlib.Geometry.Manifold.Instances.Sphere
import Mathlib.Analysis.Normed.Module.Connected

/-! Stereographic charts yield sections of a covering. Each section
is obtained by lifting straight paths in the plane, with specified
initial value. Intersections of two such charts are connected. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000
namespace JSPPenrose.FixedProfileJet.ExhaustionData.Robinson.Patch
open Set Filter Bundle Topology
open scoped unitInterval

namespace SphereLift
local notation "S²" => SpatialUnitSphere
local notation "W" => EuclideanSpace ℝ (Fin 2)
local instance : Fact (Module.finrank ℝ SpatialPoint = 2+1) := ⟨by simp [SpatialPoint]⟩

variable {E : Type*} [TopologicalSpace E] {f : E → S²} {e : E}

theorem plane_lift (hf : IsCoveringMap f) {g : W → S²} (hg : Continuous g)
    {a : W} (ha : g a = f e) :
    ∃ k : W → E, Continuous k ∧ k a = e ∧ ∀ b, f (k b) = g b := by
  let F : I × W → S² := fun z => g (a + (z.1 : ℝ) • (z.2-a))
  have hF : Continuous F := by unfold F; fun_prop
  have h₀ (b : W) : F (0,b) = f e := by simp [F,ha]
  obtain ⟨k,hk,he⟩ := endpoints hf hF h₀
  refine ⟨k,hk,Ends.unique hf (he a) ?_,fun b => ?_⟩
  · exact ⟨fun _ => e,continuousOn_const,fun t _ => by simp [F,ha],rfl,rfl⟩
  simpa [F] using (he b).proj

def plane (x : S²) : OpenPartialHomeomorph S² W := stereographic' 2 x

theorem source (x : S²) : (plane x).source = {x}ᶜ := stereographic'_source x

theorem target (x : S²) (y : W) : y ∈ (plane x).target := by
  rw [plane,stereographic'_target]
  exact mem_univ _

theorem continuous_inverse (x : S²) : Continuous (plane x).symm :=
  continuous_iff_continuousAt.mpr fun y => (plane x).continuousAt_symm (target x y)

theorem sheet (hf : IsCoveringMap f) {x : S²} (hx : f e ∈ ({x}ᶜ : Set S²)) :
    ∃ k : S² → E, ContinuousOn k {x}ᶜ ∧ k (f e) = e ∧ ∀ b ∈ ({x}ᶜ : Set S²), f (k b) = b := by
  have hx' : f e ∈ (plane x).source := by rwa [source]
  obtain ⟨k,hk,he,hf'⟩ := plane_lift hf (continuous_inverse x) ((plane x).left_inv hx')
  refine ⟨k ∘ plane x,?_,he,?_⟩
  · rw [← source]
    exact hk.comp_continuousOn (plane x).continuousOn
  intro b hb
  exact (hf' _).trans ((plane x).left_inv (by rwa [source]))

theorem poles (z : S²) :
    ∃ x y : S², x ≠ y ∧ z ∈ ({x}ᶜ : Set S²) ∩ {y}ᶜ := by
  obtain ⟨a,b,hab⟩ := exists_pair_ne W
  have hn (v : W) : (plane z).symm v ≠ z := by
    have h := (plane z).map_target (target z v)
    rw [source] at h
    exact h
  exact ⟨(plane z).symm a,(plane z).symm b,
    fun h => hab ((plane z).symm.injOn (target z a) (target z b) h),
    (hn a).symm,(hn b).symm⟩

theorem overlap {x y : S²} (hne : x ≠ y) :
    IsPreconnected (({x}ᶜ : Set S²) ∩ {y}ᶜ) := by
  have hy : y ∈ (plane x).source := by rw [source]; exact hne.symm
  have he : (plane x).symm '' ({plane x y}ᶜ : Set W) = ({x}ᶜ : Set S²) ∩ {y}ᶜ := by
    ext z
    constructor
    · rintro ⟨v,hv,rfl⟩
      refine ⟨?_,fun hv' => hv ?_⟩
      · rw [← source]
        exact (plane x).map_target (target x v)
      exact ((plane x).right_inv (target x v)).symm.trans (congrArg (plane x) hv')
    rintro ⟨hx,hz⟩
    rw [← source] at hx
    exact ⟨plane x z,fun h => hz ((plane x).injOn hx hy h),(plane x).left_inv hx⟩
  rw [← he]
  have hc := isConnected_compl_singleton_of_one_lt_rank
    (Module.one_lt_rank_of_one_lt_finrank (by norm_num : 1 < Module.finrank ℝ W)) (plane x y)
  exact hc.isPreconnected.image _ (continuous_inverse x).continuousOn

end SphereLift

end JSPPenrose.FixedProfileJet.ExhaustionData.Robinson.Patch
