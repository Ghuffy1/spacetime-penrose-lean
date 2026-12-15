module

public import JSPPenrose.RadialEndDiffeomorph
public import JSPPenrose.AFCompressionMetric

@[expose] public section
noncomputable section

namespace JSPPenrose.AsymptoticEnd
open Set Filter Manifold
open scoped Topology ContDiff Manifold

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [IsManifold (𝓡∂ 3) ∞ M]

/-- Actual original metric on spatial vectors expressed in the end chart. -/
def endSquaredLength (e : AsymptoticEnd M) (data : SmoothInitialData M)
    (x v : SpatialPoint) : ℝ :=
  data.metric.inner (e.chart.symm x) (e.inverseDifferential x v) (e.inverseDifferential x v)

/-- A single positive tail gain works for arbitrarily small transition distortion
of the original metric, as well as arbitrarily large protected coordinate balls. -/
theorem exists_end_metric_compression (e : AsymptoticEnd M) (data : SmoothInitialData M)
    (hdecay : e.HasRequiredDecay data) :
    ∃ γ : ℝ, 0 < γ ∧ γ < 1 ∧ ∀ ε : ℝ, 0 < ε → ∀ r : ℝ,
      ∃ (R : ℝ) (F : SpatialPoint ≃ₘ⟮𝓘(ℝ, SpatialPoint),𝓘(ℝ, SpatialPoint)⟯ SpatialPoint), max 0 r < R ∧
        LipschitzWith 1 F ∧
        (∀ x, ‖x‖ ≤ R → F x = x) ∧
        (∀ x v, R ≤ ‖x‖ → e.endSquaredLength data (F x) (fderiv ℝ F x v) ≤
          (1+ε)*e.endSquaredLength data x v) ∧
        (∀ x v, 2*R < ‖x‖ → e.endSquaredLength data (F x) (fderiv ℝ F x v) ≤
          (1-γ)*e.endSquaredLength data x v) := by
  obtain ⟨β,hβ,hβu,hmap⟩ := exists_radial_end_diffeomorph
  refine ⟨β/2, by positivity, by linarith, ?_⟩
  intro ε hε r
  let η := min ε β
  let δ := η/4
  have hη : 0 < η := lt_min hε hβ
  have hδε : δ ≤ ε/4 := by dsimp [δ,η]; gcongr; exact min_le_left _ _
  have hδβ : δ ≤ β/4 := by dsimp [δ,η]; gcongr; exact min_le_right _ _
  have hδ : 0 < δ := by dsimp [δ]; positivity
  have hδu : δ ≤ 1/4 := by linarith
  have hcoef : 1+δ ≤ (1+ε)*(1-δ) := by
    nlinarith [mul_nonneg hε.le (show 0 ≤ 1/4-δ by linarith)]
  have hfarcoef : (1+δ)*(1-β)^2 ≤ (1-β/2)*(1-δ) := by
    have hsq : (1-β)^2 ≤ 1-β := by nlinarith [mul_nonneg hβ.le (show 0 ≤ 1-β by linarith)]
    have hi := mul_le_mul_of_nonneg_left hsq (show 0 ≤ 1+δ by linarith)
    nlinarith only [hi,hδβ,mul_nonneg hδ.le hβ.le]
  obtain ⟨K,hK,houtside⟩ := mem_cocompact.mp (e.compression_metric_near_euclidean data hdecay δ hδ)
  obtain ⟨b,hb,hbound⟩ := hK.isBounded.exists_pos_norm_le
  let R := 2*b+max 0 r+1
  have hR : max 0 r < R := by dsimp [R]; linarith
  have hR0 : 0 < R := (le_max_left _ _).trans_lt hR
  have hRb : 2*b < R := by dsimp [R]; linarith [le_max_left (0:ℝ) r]
  obtain ⟨F,hF,hLip,hcore,htail⟩ := hmap R hR0
  have hnorm (x : SpatialPoint) : (3/4:ℝ)*‖x‖ ≤ ‖F x‖ := by
    have hl : 3/4 ≤ compressionScale β R ‖x‖ := by
      unfold compressionScale
      nlinarith only [hβu,mul_le_mul_of_nonneg_left (Real.smoothTransition.le_one (‖x‖/R-1)) hβ.le]
    rw [hF]
    change _ ≤ ‖compressionScale β R ‖x‖ • x‖
    rw [norm_smul,Real.norm_of_nonneg (by linarith : 0 ≤ compressionScale β R ‖x‖)]
    exact mul_le_mul_of_nonneg_right hl (norm_nonneg x)
  have hclose (x : SpatialPoint) (hx : b < ‖x‖) (v : SpatialPoint) :
      (1-δ)*‖v‖^2 ≤ e.endSquaredLength data x v ∧ e.endSquaredLength data x v ≤ (1+δ)*‖v‖^2 :=
    houtside (fun h => hx.not_ge (hbound x h)) v
  refine ⟨R,F,hR,hLip,hcore,?_,?_⟩
  · intro x v hx
    have hgt : b < ‖F x‖ := by linarith [hnorm x]
    have hder : ‖fderiv ℝ F x v‖ ≤ ‖v‖ := by
      have hop : ‖fderiv ℝ F x‖ ≤ 1 := norm_fderiv_le_of_lipschitz ℝ hLip
      simpa only [one_mul] using ((fderiv ℝ F x).le_opNorm v).trans
        (mul_le_mul_of_nonneg_right hop (norm_nonneg _))
    have hE := (hclose x (by linarith) v).1
    calc
      _ ≤ (1+δ)*‖fderiv ℝ F x v‖^2 := (hclose _ hgt _).2
      _ ≤ (1+δ)*‖v‖^2 := by gcongr
      _ ≤ ((1+ε)*(1-δ))*‖v‖^2 := mul_le_mul_of_nonneg_right hcoef (sq_nonneg _)
      _ ≤ _ := by rw [mul_assoc]; gcongr
  · intro x v hx
    have hgt : b < ‖F x‖ := by linarith [hnorm x]
    have heq : (F : SpatialPoint → SpatialPoint) =ᶠ[𝓝 x] (fun y : SpatialPoint => (1-β) • y) := by
      filter_upwards [(isOpen_lt continuous_const continuous_norm).mem_nhds hx] with y hy
      exact htail y hy.le
    have hd : fderiv ℝ F x v = (1-β) • v := by
      rw [heq.fderiv_eq]
      have h := (hasFDerivAt_id (𝕜 := ℝ) x).const_smul (1-β)
      change fderiv ℝ ((1-β) • (id : SpatialPoint → SpatialPoint)) x v = _
      rw [h.fderiv]
      rfl
    have hE := (hclose x (by linarith) v).1
    calc
      _ ≤ (1+δ)*‖fderiv ℝ F x v‖^2 := (hclose _ hgt _).2
      _ = ((1+δ)*(1-β)^2)*‖v‖^2 := by
        rw [hd,norm_smul,Real.norm_of_nonneg (by linarith : 0 ≤ 1-β)]
        ring
      _ ≤ ((1-β/2)*(1-δ))*‖v‖^2 := mul_le_mul_of_nonneg_right hfarcoef (sq_nonneg _)
      _ ≤ _ := by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left hE (by linarith)

#print axioms exists_end_metric_compression
end JSPPenrose.AsymptoticEnd

