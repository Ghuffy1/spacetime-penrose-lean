import JSPPenrose.AMOuterBarrierShift
import JSPPenrose.AMOuterSteepStrip

/-! A smooth source modification on disjoint open sets pins the height on two compact sets. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 120000
namespace JSPPenrose.AMOuter.Gradient
open Bundle Filter Manifold Set
open scoped ContDiff Manifold Topology RealInnerProductSpace

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [IsManifold (𝓡∂ 3) ∞ M]

variable {D : SmoothInitialData M} {u f g χ : M → ℝ} {p : M} {ν m : ℝ}
    {c : SmoothCoordinateChart M}
open SmoothInitialData

variable [T2Space M] [SigmaCompactSpace M]
variable {s A B U V T : Set M} {N : ℝ}

theorem pinned_neighborhood (D : SmoothInitialData M)
    (hA : IsCompact A) (hU : IsOpen U) (ha : A ⊆ U) (hi : U ⊆ (𝓡∂ 3).interior M) :
    ∃ f : M → ℝ, ContMDiff (𝓡∂ 3) 𝓘(ℝ, ℝ) ∞ f ∧
      (∀ p, 0 ≤ f p) ∧ (∀ p, p ∉ U → f p = 0) ∧
      ∃ W : Set M, W ⊆ U ∧ (∀ p ∈ W, f p = 1) ∧
      ∃ P > (0:ℝ), ∃ δ > (0:ℝ),
      ∀ (u : M → ℝ) (ν m : ℝ), ContMDiff (𝓡∂ 3) 𝓘(ℝ, ℝ) ∞ u →
        0 ≤ ν → 0 < m → m ≤ δ →
        (∀ z ∈ W, ν * D.jangWeight u z ^ 3 ≤ 1) →
        (∀ z ∈ W, ForcedAbove D u ν m P z) →
        ∀ p ∈ A, m * u p ≤ -1 := by
  let : LocallyCompactSpace M := Manifold.locallyCompact_of_finiteDimensional (𝓡∂ 3)
  obtain ⟨f,hf,h0,hf'⟩ := exists_contMDiffMap_one_nhds_of_subset_interior
    (𝓡∂ 3) hA.isClosed (show A ⊆ interior U by rwa [hU.interior_eq]) (n := (⊤ : ℕ∞))
  obtain ⟨W,ho,hW,h1⟩ := eventually_nhdsSet_iff_exists.mp hf
  exact ⟨f,f.property,fun p => (hf' p).1,h0,W ∩ U,inter_subset_right,fun p hp => h1 p hp.1,
    compact_barrier D hA (ho.inter hU) (subset_inter hW ha) (inter_subset_right.trans hi)⟩

theorem separating_force (D : SmoothInitialData M)
    (hi : s ⊆ (𝓡∂ 3).interior M) (hT : IsCompact T) (ht : T ⊆ interior s)
    (hA : IsCompact A) (hB : IsCompact B)
    (hU : IsOpen U) (hV : IsOpen V) (ha : A ⊆ U ∩ interior T) (hb : B ⊆ V ∩ interior T)
    (hd : Disjoint U V) :
    ∃ (F : M → ℝ) (hF : ContMDiff (𝓡∂ 3) 𝓘(ℝ, ℝ) ∞ F),
      (∀ p ∉ V, 0 ≤ F p) ∧ (∀ p ∉ U, F p ≤ 0) ∧
      ∃ δ > (0:ℝ), ∀ (u : M → ℝ) (ν m N : ℝ),
       Chart.Viscous (shifted D hF) s N u ν m →
       m ≤ δ → (∀ p ∈ T, ν * D.jangWeight u p ^ 3 ≤ 1) →
       (∀ p ∈ A, m * u p ≤ -1) ∧ (∀ p ∈ B, 1 ≤ m * u p) := by
  have hti : interior T ⊆ (𝓡∂ 3).interior M :=
    interior_subset.trans (ht.trans (interior_subset.trans hi))
  obtain ⟨f,hf,hf0,hfU,W,hW,hf1,P,hP,d,hδ₁,H⟩ :=
    pinned_neighborhood D hA (hU.inter isOpen_interior) ha (inter_subset_right.trans hti)
  obtain ⟨g,hg,hg0,hgV,Z,hZ,hg1,Q,hQ,e,hδ₂,G⟩ :=
    pinned_neighborhood D hB (hV.inter isOpen_interior) hb (inter_subset_right.trans hti)
  obtain ⟨C,_,hc,hC⟩ := compact_bounds D hT (χ:=fun _ => 0) contMDiff_const 0
  have hc' := one_pos.trans_le hc
  let F := fun p => (P + C) * f p - (Q + C) * g p
  have hF : ContMDiff (𝓡∂ 3) 𝓘(ℝ, ℝ) ∞ F :=
    (contMDiff_const.mul hf).sub (contMDiff_const.mul hg)
  refine ⟨F,hF,?_,?_,min d e,lt_min hδ₁ hδ₂,?_⟩
  · intro p hp
    dsimp only [F]
    rw [hgV p (fun h => hp h.1),mul_zero,sub_zero]
    exact mul_nonneg (by positivity) (hf0 p)
  · intro p hp
    dsimp only [F]
    rw [hfU p (fun h => hp h.1),mul_zero,zero_sub]
    exact neg_nonpos_of_nonneg (mul_nonneg (by positivity) (hg0 p))
  intro u ν m N h hm hv
  have htt : T ⊆ s := ht.trans interior_subset
  have hwt : W ⊆ T := fun _ hp => interior_subset (hW hp).2
  have hzt : Z ⊆ T := fun _ hp => interior_subset (hZ hp).2
  constructor
  · apply H u ν m h.reg h.visc.le h.cap (hm.trans (min_le_left _ _)) (fun y hy => hv y (hwt hy))
    intro y hy
    apply (both_sides hF h.reg (hC y (hwt hy)) hP (h.eqn y (htt (hwt hy)))).1
    dsimp only [F]
    rw [hgV y (fun hn => Set.disjoint_left.mp hd (hW hy).1 hn.1),hf1 y hy]
    simp
  · have hv' (p : M) (hp : p ∈ Z) : ν * D.jangWeight (fun y => -u y) p ^ 3 ≤ 1 := by
      rw [weight_neg D u h.reg]; exact hv _ (hzt hp)
    have hs (y : M) (hy : y ∈ Z) : ForcedAbove D (fun x => -u x) ν m Q y := by
      apply (both_sides hF h.reg (hC y (hzt hy)) hQ (h.eqn y (htt (hzt hy)))).2
      dsimp only [F]
      rw [hfU y (fun hn => Set.disjoint_left.mp hd hn.1 (hZ hy).1),hg1 y hy]
      simp
    intro p hp
    have hn := G (fun x => -u x) ν m h.reg.neg h.visc.le h.cap (hm.trans (min_le_right _ _))
      hv' hs p hp
    linarith only [hn]

end JSPPenrose.AMOuter.Gradient
