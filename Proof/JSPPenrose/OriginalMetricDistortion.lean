module
public import JSPPenrose.EndExtension

@[expose] public section
noncomputable section
namespace JSPPenrose.AsymptoticEnd
open Set Filter Manifold
open scoped Topology ContDiff Manifold
variable {M : Type*} [TopologicalSpace M] [T2Space M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [IsManifold (𝓡∂ 3) ∞ M]

/-- The metric distortion inequality for a global end diffeomorphism at a point. -/
def distortsAtMost (data : SmoothInitialData M) (H : M ≃ₘ⟮𝓡∂ 3,𝓡∂ 3⟯ M) (x : M) (c : ℝ) : Prop :=
  ∀ v : SpatialTangent x, data.metric.inner (H x) (mfderiv (𝓡∂ 3) (𝓡∂ 3) H x v)
    (mfderiv (𝓡∂ 3) (𝓡∂ 3) H x v) ≤ c*data.metric.inner x v v

omit [T2Space M] in
private theorem transfer_distortion (data : SmoothInitialData M) (e : AsymptoticEnd M)
    (F : SpatialPoint ≃ₘ⟮𝓘(ℝ, SpatialPoint),𝓘(ℝ, SpatialPoint)⟯ SpatialPoint)
    (H : M ≃ₘ⟮𝓡∂ 3,𝓡∂ 3⟯ M)
    (hext : ∀ x ∈ e.chart.source, H x = e.chart.symm (F (e.chart x)))
    (x : M) (hs : x ∈ e.chart.source) (ht : F (e.chart x) ∈ e.chart.target) (c : ℝ)
    (h : ∀ w, e.endSquaredLength data (F (e.chart x)) (fderiv ℝ F (e.chart x) w) ≤
        c*e.endSquaredLength data (e.chart x) w) : distortsAtMost data H x c := by
  intro v
  let w := mfderiv (𝓡∂ 3) 𝓘(ℝ,SpatialPoint) e.chart x v
  have hw : e.inverseDifferential (e.chart x) w = v :=
    congrArg (fun a => a v) (e.chart_differentiable.symm_comp_deriv hs)
  have hloc : (H : M → M) =ᶠ[𝓝 x] e.chart.symm ∘ (F ∘ e.chart) := by
    filter_upwards [e.chart.open_source.mem_nhds hs] with y hy
    exact hext y hy
  have hf := F.mdifferentiable (by simp) (e.chart x)
  have hc := e.chart_differentiable.mdifferentiableAt hs
  have hi := e.chart_differentiable.mdifferentiableAt_symm ht
  have hder : mfderiv (𝓡∂ 3) (𝓡∂ 3) H x v =
      e.inverseDifferential (F (e.chart x)) (fderiv ℝ F (e.chart x) w) := by
    rw [hloc.mfderiv_eq,mfderiv_comp x hi (hf.comp x hc),mfderiv_comp x hf hc,mfderiv_eq_fderiv]
    rfl
  specialize h w
  unfold endSquaredLength at h
  rw [hw,e.chart.left_inv hs] at h
  rw [hder,hext x hs]
  exact h

/-- Actual original-manifold quadratic metric inequality with a fixed gain
near infinity. A boundary-fixing smooth diffeomorphism supplies the comparison. -/
theorem exists_global_end_distortion (data : SmoothInitialData M) (e : AsymptoticEnd M)
    (hd : e.HasRequiredDecay data) : ∃ γ : ℝ, 0 < γ ∧ γ < 1 ∧ ∀ ε : ℝ, 0 < ε →
      ∃ (R : ℝ) (H : M ≃ₘ⟮𝓡∂ 3,𝓡∂ 3⟯ M), e.radius < R ∧ EqOn H id ((𝓡∂ 3).boundary M) ∧
        (∀ x, distortsAtMost data H x (1+ε)) ∧
        (∀ x ∈ e.outerTail R, distortsAtMost data H x (1-γ)) := by
  obtain ⟨b,hb,hcut⟩ := e.exists_radius_core_subset_interior_compl_outerTail data hd
  obtain ⟨γ,hγ,hγ1,hm⟩ := e.exists_end_metric_compression data hd
  refine ⟨γ,hγ,hγ1,?_⟩
  intro ε hε
  obtain ⟨R,F,hR,_,hfix,hglobal,hfar⟩ := hm ε hε b
  have hbR := (le_max_right _ _).trans_lt hR
  have hR0 : 0 < R := (le_max_left _ _).trans_lt hR
  have heR : e.radius < R := hb.trans hbR
  have hcore := hcut R hbR.le
  obtain ⟨H,hbdy,hinner,hext⟩ := e.exists_end_extension F heR.le hcore hfix
  have ht {x : M} (hx : x ∈ e.chart.source) : F (e.chart x) ∈ e.chart.target := by
    have ht := e.chart.map_source hx
    rw [e.chart_target] at ht ⊢
    change e.radius < ‖F (e.chart x)‖
    by_contra! hn
    have he : F (e.chart x) = e.chart x := F.injective (hfix _ (hn.trans heR.le))
    rw [he] at hn
    exact (show e.radius < ‖e.chart x‖ from ht).not_ge hn
  refine ⟨2*R,H,by linarith,hbdy,?_,?_⟩
  · intro x
    by_cases hx : x ∈ interior (e.outerTail R)ᶜ
    · have hi : (H : M → M) =ᶠ[𝓝 x] id := by
        filter_upwards [isOpen_interior.mem_nhds hx] with y hy
        exact hinner (interior_subset hy)
      intro v
      rw [hi.mfderiv_eq,mfderiv_id]
      change data.metric.inner (H x) v v ≤ _
      rw [hinner (interior_subset hx)]
      exact le_mul_of_one_le_left (data.metric_nonneg x v) (by linarith)
    · have hs : x ∈ e.chart.source := by
        rw [e.chart_source]; exact fun h => hx (hcore h)
      have hr : R ≤ ‖e.chart x‖ := by
        by_contra! hn
        exact hx ((ArtificialSphereCoordinates.mem_truncation_iff_norm_lt e hR0 heR.le hs).mpr hn)
      exact transfer_distortion data e F H hext x hs (ht hs) _ (fun w => hglobal _ w hr)
  · rintro x ⟨y,hy,rfl⟩
    have hyt : y ∈ e.chart.target := by
      rw [e.chart_target]; change e.radius < ‖y‖; change 2*R < ‖y‖ at hy; linarith
    have hs := e.chart.map_target hyt
    apply transfer_distortion data e F H hext _ hs (ht hs)
    rw [e.chart.right_inv hyt]
    exact fun w => hfar y w hy

#print axioms exists_global_end_distortion
end JSPPenrose.AsymptoticEnd

