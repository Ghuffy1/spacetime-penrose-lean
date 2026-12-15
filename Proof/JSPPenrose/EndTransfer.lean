import JSPPenrose.CollarAreaComparison

/-! An arbitrary boundary-fixing diffeomorphism controls the smooth enclosing infimum with the squared differential factor. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
namespace JSPPenrose.FixedProfileJet.ExhaustionData
open Bundle Manifold MeasureTheory Filter Set Metric
open scoped Topology ContDiff Manifold ENNReal NNReal



variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
    [IsManifold (𝓡∂ 3) ∞ M] {data D : SmoothInitialData M}
    {e : AsymptoticEnd M}
local notation "𝓓" => M ≃ₘ⟮𝓡∂ 3,𝓡∂ 3⟯ M

variable [T2Space M]

omit [T2Space M] in
theorem transported_enclosure (H : 𝓓) (hb : EqOn H id ((𝓡∂ 3).boundary M))
    {T : SmoothClosedSurface M} (ht : T.Encloses ((𝓡∂ 3).boundary M)) :
    ∃ U : SmoothClosedSurface M, U.Encloses ((𝓡∂ 3).boundary M) ∧
      U.carrier = H '' T.carrier := by
  have hi : ∀ x, Function.Injective (mfderiv (𝓡∂ 3) (𝓡∂ 3) H x) :=
    fun _ => (H.isInvertible_mfderiv (by simp)).injective
  let U := T.image H H.contMDiff H.toHomeomorph.isEmbedding hi
  obtain ⟨K,hK,h₁,h₂,h₃⟩ := ht
  refine ⟨U,⟨H '' K,hK.image H.continuous,?_,image_mono h₂,?_⟩,rfl⟩
  · intro p hp
    exact ⟨p,h₁ hp,hb hp⟩
  · change frontier (H.toHomeomorph '' K) ⊆ H '' T.carrier
    rw [← H.toHomeomorph.image_frontier]
    exact image_mono h₃

theorem end_transfer_area (H : 𝓓) (hb : EqOn H id ((𝓡∂ 3).boundary M))
    {c : ℝ} (hc : 0 < c)
    (hd : ∀ p (v : SpatialTangent p),
      data.metric.inner (H p) (mfderiv (𝓡∂ 3) (𝓡∂ 3) H p v)
        (mfderiv (𝓡∂ 3) (𝓡∂ 3) H p v) ≤ c^2 * D.metric.inner p v v) :
    data.minimumSmoothEnclosingArea ≤ c^2 * D.minimumSmoothEnclosingArea := by
  refine minimumEnclosingArea_comparison (original:=data.smoothEnclosingSurfaces)
    (modified:=D.smoothEnclosingSurfaces) (originalArea:=fun T => T.realArea data)
    (modifiedArea:=fun T => T.realArea D) (sq_pos_of_pos hc)
    (fun T _ => T.realArea_nonneg data) D.smoothEnclosingSurfaces_nonempty ?_
  intro T ht
  obtain ⟨U,hu,he⟩ := transported_enclosure H hb ht
  refine ⟨U,hu,surface_real_change (L:=⟨c,hc.le⟩) (U:=univ) he
    (fun x _ => (H.contMDiff x).of_le (by simp)) ?_ (fun _ _ => univ_mem)⟩
  intro x _ v
  apply le_of_sq_le_sq _ (mul_nonneg hc.le (D.tangentNorm_nonneg x v))
  rw [mul_pow,data.tangentNorm_sq,D.tangentNorm_sq]
  exact hd x v

end JSPPenrose.FixedProfileJet.ExhaustionData
