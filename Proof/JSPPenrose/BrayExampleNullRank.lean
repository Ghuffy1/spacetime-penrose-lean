import JSPPenrose.ScalarMinimum
import Mathlib.Analysis.InnerProductSpace.Calculus

/-! A spacetime with global real double-null coordinates and round angular
sections admits no compact boundaryless spacelike three-dimensional immersion. At a minimum of the first null coordinate,
positivity would make the angular derivative injective, but its image
is perpendicular to a unit vector. Neither a global embedding nor an
exterior chart, the field equations, or a sign of the mass is used. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1300000
set_option synthInstance.maxHeartbeats 120000
namespace JSPPenrose.FixedProfileJet.ExhaustionData.SchwarzExample
open Bundle Manifold MeasureTheory Filter Set Metric
open scoped Topology ContDiff Manifold ENNReal NNReal RealInnerProductSpace
local notation "V" => SpatialPoint
local notation "W" => EuclideanSpace ℝ (Fin 2)
local notation "I₃" => 𝓡∂ 3
local notation "δ" => mvfderiv (I:=𝓡∂ 3)


variable {X : Type*} [TopologicalSpace X] [ChartedSpace (EuclideanHalfSpace 3) X]
    [IsManifold (𝓡∂ 3) ∞ X]

namespace NullRank

omit [IsManifold (𝓡∂ 3) ∞ X] in
theorem rate {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {A : X → E} {p : X}
    (ha : MDifferentiableAt I₃ 𝓘(ℝ,E) A p) {g : E → F} {L : E →L[ℝ] F}
    (hg : HasFDerivAt g L (A p)) (v : SpatialTangent p) :
    δ (g ∘ A) p v = L (δ A p v) := by
  rw [mvfderiv_comp_apply p hg.differentiableAt.mdifferentiableAt ha,
    mvfderiv_eq_fderiv,hg.fderiv]
  rfl

theorem vanishing {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {A : X → E} {p : X} (hi : (I₃).IsInteriorPoint p)
    (ha : MDifferentiableAt I₃ 𝓘(ℝ,E) A p) {g : E → ℝ} {L : E →L[ℝ] ℝ}
    (hg : HasFDerivAt g L (A p)) (hm : IsLocalMin (g ∘ A) p)
    (v : SpatialTangent p) : L (δ A p v) = 0 := by
  rw [← rate ha hg,SmoothInitialData.mvfderiv_eq_zero_at_interior_minimum _
    (hg.differentiableAt.mdifferentiableAt.comp p ha) hi hm]
  rfl

local notation "Z" => (ℝ × ℝ) × V

theorem no_compact_spacelike {K : Set X} (hk : IsCompact K) (ho : IsOpen K)
    (hn : K.Nonempty) (hi : K ⊆ (I₃).interior X)
    {A : X → Z} (ha : ∀ p ∈ K, MDifferentiableAt I₃ 𝓘(ℝ,Z) A p)
    (hu : ∀ p ∈ K, ‖(A p).2‖ = 1)
    (hs : ∀ p ∈ K, ∃ b r : ℝ, ∀ v : SpatialTangent p, v ≠ 0 →
      0 < -b * (δ A p v).1.1 * (δ A p v).1.2 + r^2 * ‖(δ A p v).2‖^2) : False := by
  let P : Z →L[ℝ] ℝ :=
    (ContinuousLinearMap.fst ℝ ℝ ℝ).comp (ContinuousLinearMap.fst ℝ (ℝ × ℝ) V)
  let Q : Z →L[ℝ] V := ContinuousLinearMap.snd ℝ (ℝ × ℝ) V
  have hc : ContinuousOn (P ∘ A) K := fun p hp =>
    (P.continuous.continuousAt.comp (ha p hp).continuousAt).continuousWithinAt
  obtain ⟨p,hp,hm⟩ := hk.exists_isMinOn hn hc
  have hmin : IsLocalMin (P ∘ A) p := by
    filter_upwards [ho.mem_nhds hp] with q hq
    exact hm hq
  have hP (v : SpatialTangent p) : (δ A p v).1.1 = 0 :=
    vanishing (hi hp) (ha p hp) P.hasFDerivAt hmin v
  obtain ⟨b,r,hpos⟩ := hs p hp
  let L := (Q.comp (δ A p)).toLinearMap
  have hL : Function.Injective L := by
    rw [injective_iff_map_eq_zero]
    intro v hv
    by_contra hn
    have h := hpos v hn
    change (δ A p v).2 = 0 at hv
    rw [hP,hv] at h
    simp at h
  have he : Module.finrank ℝ (SpatialTangent p) = Module.finrank ℝ V := rfl
  obtain ⟨v,hv⟩ := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank he).mp hL (A p).2
  change (δ A p v).2 = (A p).2 at hv
  have hmin' : IsLocalMin ((fun z => ‖Q z‖ ^ 2) ∘ A) p := by
    filter_upwards [ho.mem_nhds hp] with q hq
    change ‖(A p).2‖^2 ≤ ‖(A q).2‖^2
    rw [hu p hp,hu q hq]
  have hh := vanishing (hi hp) (ha p hp) Q.hasFDerivAt.norm_sq hmin' v
  rw [two_smul] at hh
  change ⟪(A p).2, (δ A p v).2⟫ + ⟪(A p).2, (δ A p v).2⟫ = 0 at hh
  rw [hv,real_inner_self_eq_norm_sq,hu p hp] at hh
  norm_num at hh

end NullRank

end JSPPenrose.FixedProfileJet.ExhaustionData.SchwarzExample
