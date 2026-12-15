import JSPPenrose.BrayHalfSearchObstruction
import JSPPenrose.BrayHalfContact

/-! Thin closed neighborhoods of a locally isolated minimal level have small upper mean curvature. -/
noncomputable section
namespace JSPPenrose.BrayHalf.Surf

open Bundle FiberBundle Filter Manifold Module Set
open scoped Topology ContDiff Manifold RealInnerProductSpace
set_option maxHeartbeats 700000
set_option backward.isDefEq.respectTransparency false

variable {M S : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [IsManifold (𝓡∂ 3) ∞ M] [TopologicalSpace S] [ChartedSpace SurfacePoint S]
  [IsManifold (𝓡 2) ∞ S]

open FixedProfileJet FixedProfileJet.ExhaustionData TopologicalSpace
variable {D : SmoothInitialData M} {B : ConnectedComponents (BoundaryPoint M) → HorizonSign}
    {σ : HorizonSign} {k μ : ℝ} {H : Set M} {Y : EmbeddedSurface M S}
    {N : Y.UnitNormalField (D.traceShift σ k)} {θ : M → M → ℝ} {γ : Rectangle.Plane → M}

variable {u f : M → ℝ} {p : M} {A C W K L : Set M} {t δ ε : ℝ}
open SmoothInitialData


structure MinimalLevel (D : SmoothInitialData M) (A : Set M) (f : M → ℝ) : Prop where
  compact : IsCompact A
  smooth : ContMDiff (𝓡∂ 3) 𝓘(ℝ,ℝ) ∞ f
  regular : ∀ x ∈ A, mvfderiv (I := 𝓡∂ 3) f x ≠ 0
  zero : ∀ x ∈ A, f x = 0
  minimal : ∀ x ∈ A, D.levelMeanCurvature f x = 0
  isolated : ∀ x ∈ A, ∀ᶠ y in 𝓝 x, f y = 0 → y ∈ A

def Thin (D : SmoothInitialData M) (K : Set M) (δ : ℝ) : Prop :=
  ∀ p ∈ frontier K, ∃ g : M → ℝ, ContMDiffAt (𝓡∂ 3) 𝓘(ℝ,ℝ) 2 g p ∧
    mvfderiv (I:=𝓡∂ 3) g p ≠ 0 ∧ (∀ᶠ q in 𝓝 p, g q ≤ g p → q ∈ K) ∧
    (∀ᶠ q in 𝓝 p, g q < g p → q ∈ interior K) ∧ D.levelMeanCurvature g p ≤ δ

theorem MinimalLevel.level [T2Space M] (h : MinimalLevel D A f)
    (hW : IsOpen W) (ha : A ⊆ W) (hδ : 0 < δ) :
    ∃ U : Set M, IsOpen U ∧ A ⊆ U ∧ closure U ⊆ W ∧ IsCompact (closure U) ∧
      (∀ x ∈ closure U, mvfderiv (I := 𝓡∂ 3) f x ≠ 0 ∧ |D.levelMeanCurvature f x| < δ ∧
        (f x = 0 → x ∈ A)) ∧
      ∃ t > (0:ℝ), closure U ∩ {p | |f p| ≤ t} ⊆ U := by
  let : LocallyCompactSpace M := Manifold.locallyCompact_of_finiteDimensional (𝓡∂ 3)
  let V := {x | mvfderiv (I := 𝓡∂ 3) f x ≠ 0 ∧ |D.levelMeanCurvature f x| < δ ∧
    (f x = 0 → x ∈ A)}
  have hs : A ⊆ W ∩ interior V := by
    intro p hp
    refine ⟨ha hp,mem_interior_iff_mem_nhds.mpr ?_⟩
    have hc := (Diffuse.mean_continuous D h.smooth (h.regular p hp)).abs
    filter_upwards [regular_near D h.smooth (h.regular p hp),
      hc.eventually_lt_const (by simpa only [h.minimal p hp,abs_zero] using hδ),
      h.isolated p hp] with x hx hm hi
    exact ⟨hx,hm,hi⟩
  obtain ⟨U,ho,hu,hv,hc⟩ := exists_open_between_and_isCompact_closure h.compact
    (hW.inter isOpen_interior) hs
  have hv' : closure U ⊆ V := hv.trans (inter_subset_right.trans interior_subset)
  refine ⟨U,ho,hu,hv.trans inter_subset_left,hc,fun _ hx => hv' hx,?_⟩
  have hm : IsCompact (closure U \ U) := hc.diff ho
  obtain ⟨b,hb,ht⟩ := hm.exists_forall_le' h.smooth.continuous.abs.continuousOn
    (fun x hx => abs_pos.mpr (show f x ≠ 0 from fun h₀ => hx.2 (hu ((hv' hx.1).2.2 h₀))))
  refine ⟨b/2,half_pos hb,fun p hp => ?_⟩
  by_contra hn
  exact (half_lt_self hb).not_ge ((ht p ⟨hp.1,hn⟩).trans hp.2)

end JSPPenrose.BrayHalf.Surf
