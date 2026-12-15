import JSPPenrose.HorizonAttachment

/-! Global continuous extension of the graph in null coordinates, with smooth one-sided germs. -/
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

variable {X : Type*} [TopologicalSpace X] {i : M → X} {x : X}

structure Atlas (S : Slice P) (m : ℝ) (i : M → X) : Prop where
  embedding : Topology.IsEmbedding i
  patches : ∀ x ∉ Set.range i, ∃ D : Patch S, D.Attached m i x

structure Extension (F : Static.Isotropic.Realization S C) (i : M → X) (A : X → Space) : Prop where
  cont : Continuous A
  inside : ∀ z, A (i z) = coords F z

lemma coords_event (F : Static.Isotropic.Realization S C) (hm : 0 < m) (z : M) :
    coords F z = event m (P.L z) (F.H₀ z) (C.angle z) :=
  event_eq hm (P.positive _) (P.bounds _).2 _ _

theorem coords_cont (F : Static.Isotropic.Realization S C) (hm : 0 < m) :
    Continuous (coords F) := by
  rw [continuous_iff_continuousAt]
  intro z
  rw [show coords F = fun x => event m (P.L x) (F.H₀ x) (C.angle x) from
    funext (coords_event F hm)]
  have hw := (Kruskal.weight_smooth (l := P.L z) (P.bounds z).2).continuousAt.comp
    (P.regular z).continuousAt
  have ht := (F.time_smooth z).continuousAt
  have he (c : ℝ) : ContinuousAt (fun x => Real.exp (c * F.H₀ x)) z :=
    Real.continuous_exp.continuousAt.comp (continuousAt_const.mul ht)
  exact ((hw.mul (he (-kappa m))).neg.prodMk (hw.mul (he (kappa m)))).prodMk
    (C.angle_smooth hm z).continuousAt

namespace Atlas
variable (L : Atlas S m i)

include L in
theorem dense : IsDenseInducing i :=
  ⟨L.embedding.isInducing,fun z => by
    by_cases hz : z ∈ Set.range i
    · exact subset_closure hz
    obtain ⟨D,H⟩ := L.patches z hz
    exact H.in_closure⟩

include L in
theorem extend (F : Static.Isotropic.Realization S C) (h : P.Calibrated m) :
    ∃ A, Extension F i A := by
  refine ⟨L.dense.extend (coords F),L.dense.continuous_extend ?_,
    L.dense.extend_eq (coords_cont F h.mass)⟩
  intro x
  by_cases hx : x ∈ Set.range i
  · obtain ⟨z,rfl⟩ := hx
    rw [← L.embedding.isInducing.nhds_eq_comap]
    exact ⟨_,(coords_cont F h.mass).tendsto _⟩
  obtain ⟨D,H⟩ := L.patches x hx
  obtain ⟨g,hg,_⟩ := kruskal_extension F h H.branch
  exact ⟨_,H.trace hg⟩

end Atlas

namespace Extension
variable {A : X → Space} (E : Extension F i A)
include E

lemma edge (h : P.Calibrated m) (H : D.Attached m i x) : AtHorizon (A x) := by
  obtain ⟨g,hg,hh⟩ := kruskal_extension F h H.branch
  rw [H.value hg E.cont E.inside]
  exact hh

lemma limiting_ray (h : P.Calibrated m) (H : D.Attached m i x) :
    Tendsto (i ∘ ray C (A x).2) (𝓝[>] (0:ℝ)) (𝓝 x) := by
  obtain ⟨a,ha,hu⟩ := normalized_angle F h H.branch
  have hA : ∀ z, (A (i z)).2 = C.angle z := fun _ => congrArg Prod.snd (E.inside _)
  rw [H.value ha E.cont.snd hA]
  obtain ⟨R⟩ : Nonempty (Parameter D F) := by
    rcases H.branch with ⟨f,hf⟩ | hb
    · exact parameter_regular F h hf
    exact parameter_bifurcate F h hb
  exact ray_hits h H ha R hu

end Extension
end Patch
end Robinson

end JSPPenrose.FixedProfileJet.ExhaustionData
