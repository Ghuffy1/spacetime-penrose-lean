import JSPPenrose.BrayHalfTwoWalls
import JSPPenrose.AMOuterSheet

/-! A compact positive-scalar-curvature manifold with two disjoint minimal levels gives a
strictly forced search interval containing one level and avoiding the other one. -/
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


variable [T2Space M] [CompactSpace M]

theorem search_of_walls
    (hi : ∀ x : M, (𝓡∂ 3).IsInteriorPoint x)
    (hK : IsCompact K) (hL : IsCompact L) (hdis : Disjoint K L)
    (h₀ : SearchWall D HorizonSign.future.factor (-δ) K)
    (h₁ : SearchWall D (-HorizonSign.future.factor) (-δ) L) (hδ : 0 < δ)
    (hm : ∀ x, Real.sqrt (D.intrinsicMomentumNormSq x) < D.intrinsicEnergyDensity x)
    (B : ConnectedComponents (BoundaryPoint M) → HorizonSign) :
    ∃ b > (0:ℝ), ∃ μ, ∃ H : Set M, SearchInterval D B .future μ b H ∧
      (∀ t, -b ≤ t → K ⊆ supportRegion D HorizonSign.future.factor t H) ∧ Disjoint (interior L) H := by
  obtain ⟨d,hd,μ,hμ,hm'⟩ := D.exists_uniform_traceShift_energy_margin isCompact_univ
    (fun p _ => hm p)
  let b := min δ (d/2)
  have hb : 0 < b := lt_min hδ (half_pos hd)
  let H := (interior L)ᶜ
  have hH : IsClosed H := isOpen_interior.isClosed_compl
  have hw : K ⊆ H := fun _ hp hh => Set.disjoint_left.mp hdis hp (interior_subset hh)
  have hs (t : ℝ) (ht : -b ≤ t) : K ⊆ supportRegion D HorizonSign.future.factor t H :=
    (h₀.bound.mono_level ((neg_le_neg (min_le_left δ (d/2))).trans ht)).subset_region
      hK.isClosed hw
  refine ⟨b,hb,μ,H,?_,hs,?_⟩
  · intro t ht ht'
    have he := h₁.avoids (k := t) (by linarith) hH (Subset.rfl)
    have ha (σ : HorizonSign) (x : M) (hx : x ∈ assigned σ B) : False :=
      ((𝓡∂ 3).isInteriorPoint_iff_not_isBoundaryPoint x).mp (hi x) (assigned_boundary σ B hx)
    refine ⟨hH.isCompact,ht',hμ,?_,fun x hx => (ha _ x hx).elim,
      Set.disjoint_right.mpr fun x hx _ => ha _ x hx,?_⟩
    · intro x _
      have ha : |t| < d := by rw [abs_of_neg ht']; linarith only [ht,hd,show b ≤ d/2 from min_le_right _ _]
      exact le_sub_iff_add_le'.mpr (hm' .future t ha x (mem_univ x))
    intro x hx
    have hp : x ∈ Lᶜ := fun hy => Set.disjoint_left.mp he hx hy
    apply interior_mono (show Lᶜ ⊆ H from compl_subset_compl.mpr interior_subset)
    rwa [hL.isClosed.isOpen_compl.interior_eq]
  · exact Set.disjoint_left.mpr fun _ hp hn => hn hp

end JSPPenrose.BrayHalf.Surf
