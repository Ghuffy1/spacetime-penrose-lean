import JSPPenrose.CollarHalfCut
import JSPPenrose.PenroseAreaComparison

/-! A controlled smooth compression into the exterior transfers every enclosing cut, including contact with the seam. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
namespace JSPPenrose.FixedProfileJet.ExhaustionData
open Bundle Manifold MeasureTheory Filter Set Metric
open scoped Topology ContDiff Manifold ENNReal NNReal


variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
    [IsManifold (𝓡∂ 3) ∞ M] {data : SmoothInitialData M}
  {N : Type*} [TopologicalSpace N] [ChartedSpace (EuclideanHalfSpace 3) N]
    [IsManifold (𝓡∂ 3) ∞ N] {base : SmoothInitialData N}
  {Ω D U : Set M} {F : M → N} {L : ℝ≥0}


structure Compression (data : SmoothInitialData M) (base : SmoothInitialData N)
    (Ω : Set M) (F : M → N) (L : ℝ≥0) : Prop extends HalfEmbedding Ω F where
  positive : 0 < L
  control : ∀ x ∈ closure Ω, ∀ᶠ p in 𝓝 x,
    ContMDiffAt (𝓡∂ 3) (𝓡∂ 3) 1 F p ∧
    ∀ v, base.tangentNorm (F p) (mfderiv (𝓡∂ 3) (𝓡∂ 3) F p v) ≤
      (L:ℝ) * data.tangentNorm p v

variable [T2Space M] [T2Space N]

def halfArea (data : SmoothInitialData M) (Ω : Set M) : ℝ :=
  minimumEnclosingArea {T | HalfCut Ω T} (fun T => T.realArea data)

theorem Compression.cut (h : Compression data base Ω F L)
    (T : SmoothClosedSurface M) (ht : HalfCut Ω T) :
    ∃ V ∈ base.smoothEnclosingSurfaces, V.realArea base ≤ (L:ℝ)^2 * T.realArea data := by
  let V := surfaceTransfer T F (fun p hp => h.smooth p (ht.subset hp))
    (h.inj.mono ht.subset) (fun p hp => h.derivative p (ht.subset hp))
  have he : V.carrier = F '' T.carrier := surfaceTransfer_carrier _ _ _ _ _
  refine ⟨V,h.encloses ht he,?_⟩
  let U := {p | ContMDiffAt (𝓡∂ 3) (𝓡∂ 3) 1 F p ∧
    ∀ v, base.tangentNorm (F p) (mfderiv (𝓡∂ 3) (𝓡∂ 3) F p v) ≤
      (L:ℝ) * data.tangentNorm p v}
  exact surface_real_change (U:=U) he (fun _ hp => hp.1) (fun _ hp => hp.2)
    fun p hp => h.control p (ht.subset hp)

theorem Compression.area (h : Compression data base Ω F L)
    (ho : IsOpen Ω) {S : ClosedSurface M} (hs : frontier Ω = S.carrier) :
    base.minimumSmoothEnclosingArea ≤ (L:ℝ)^2 * halfArea data Ω := by
  have hl : (0:ℝ) < L := by exact_mod_cast h.positive
  exact minimumEnclosingArea_comparison (original:=base.smoothEnclosingSurfaces)
    (modified:={T | HalfCut Ω T}) (originalArea:=fun V => V.realArea base)
    (modifiedArea:=fun T => T.realArea data) (sq_pos_of_pos hl)
    (fun T _ => T.realArea_nonneg _) ⟨_,halfCut_seam ho hs⟩ h.cut

theorem radius_mul_sq {r : ℝ} (hr : 0 ≤ r) (a : ℝ) :
    penroseAreaRadius (r^2 * a) = r * penroseAreaRadius a := by
  rw [penroseAreaRadius,penroseAreaRadius,mul_div_assoc,Real.sqrt_mul (sq_nonneg _),
    Real.sqrt_sq hr]

theorem Compression.radius (h : Compression data base Ω F L)
    (ho : IsOpen Ω) {S : ClosedSurface M} (hs : frontier Ω = S.carrier) :
    penroseAreaRadius base.minimumSmoothEnclosingArea ≤
      (L:ℝ) * penroseAreaRadius (halfArea data Ω) :=
  (penroseAreaRadius_mono (h.area ho hs)).trans_eq (radius_mul_sq L.property _)

end JSPPenrose.FixedProfileJet.ExhaustionData
