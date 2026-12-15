import JSPPenrose.BrayHalfEnergy

/-! Compact profile sets in the topology of pointwise convergence. On these sets
evaluation is jointly continuous because the Lipschitz constant is fixed. -/
noncomputable section
namespace JSPPenrose.BrayHalf
open MeasureTheory Filter Set Metric
open scoped Topology ENNReal NNReal RealInnerProductSpace
set_option maxHeartbeats 800000

abbrev Profile := SpatialPoint → ℝ

def band (C : ℝ) (L : ℝ≥0) : Set Profile := closure {f | Potential C L f}

variable {C : ℝ} {L : ℝ≥0} {f : Profile}

theorem Potential.mem_band (h : Potential C L f) : f ∈ band C L := subset_closure h

theorem band_range (h : f ∈ band C L) (x : SpatialPoint) : f x ∈ Icc (0:ℝ) 1 :=
  closure_minimal (s := {g | Potential C L g}) (fun _ hg => hg.range x)
    (isClosed_Icc.preimage (continuous_apply x)) h

theorem band_lip (h : f ∈ band C L) : LipschitzWith L f :=
  closure_minimal (s := {g | Potential C L g}) (fun _ hg => hg.lip)
    (isClosed_setOfPred_lipschitzWith L) h

theorem compact_band (C : ℝ) (L : ℝ≥0) : IsCompact (band C L) :=
  (isCompact_pi_infinite (s := fun _ : SpatialPoint => Icc (0:ℝ) 1)
    (fun _ => isCompact_Icc)).of_isClosed_subset isClosed_closure
      (fun _ h x => band_range h x)

theorem band_sort (J : Mirror) (h : f ∈ band C L) : J.sort f ∈ band C L := by
  have hc : Continuous J.sort := by
    apply continuous_pi
    intro x
    unfold Mirror.sort
    split
    · exact (continuous_apply x).max (continuous_apply (J.turn x))
    · exact (continuous_apply x).min (continuous_apply (J.turn x))
  exact map_mem_closure hc h (fun _ hg => J.potential hg)

theorem eval_lip_continuous {X : Type*} [TopologicalSpace X] (P : X → Profile)
    (hc : Continuous P) {s : Set X} (hl : ∀ x ∈ s, LipschitzWith L (P x)) :
    ContinuousOn (fun z : X × SpatialPoint => P z.1 z.2) (s ×ˢ univ) := by
  rintro ⟨p,x⟩ hp
  let b := fun z : X × SpatialPoint => (L:ℝ)*dist z.2 x + dist (P z.1 x) (P p x)
  have hcon : Continuous b := by unfold b; fun_prop
  have h0 : b (p,x) = 0 := by simp [b]
  apply tendsto_iff_dist_tendsto_zero.mpr
  rw [← h0]
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le'
    (show Tendsto (fun _ => (0:ℝ)) _ (𝓝 (b (p,x))) by rw [h0]; exact tendsto_const_nhds)
    hcon.continuousWithinAt
  · exact Eventually.of_forall fun _ => dist_nonneg
  filter_upwards [self_mem_nhdsWithin] with z hz
  exact (dist_triangle _ (P z.1 x) _).trans
    (add_le_add_left ((hl z.1 hz.1).dist_le_mul z.2 x) _)

theorem band_envelope {x : SpatialPoint} (h : f ∈ band C L) (hC : 0 ≤ C)
    (hx : 0 < ‖x‖) (ho : ∀ y : SpatialPoint, ‖y‖ < ‖x‖ → f x ≤ f y) :
    ‖x‖*f x ≤ C := by
  by_contra! he
  have hf : 0 < f x := pos_of_mul_pos_right (hC.trans_lt he) hx.le
  have hc : Continuous (fun d : ℝ => (‖x‖-d)*(f x - d)) := by fun_prop
  have hk : ∀ᶠ d in 𝓝[>] (0:ℝ), C < (‖x‖-d)*(f x-d) :=
    ((hc.continuousWithinAt (x := 0) (s := Ioi 0)).eventually
      (lt_mem_nhds (by simpa using he)))
  obtain ⟨d,hd,hdx,hdf,hgt⟩ := (hk.and (((gt_mem_nhds hx : ∀ᶠ d in 𝓝 (0:ℝ), d < ‖x‖).filter_mono nhdsWithin_le_nhds).and
    (((gt_mem_nhds hf : ∀ᶠ d in 𝓝 (0:ℝ), d < f x).filter_mono nhdsWithin_le_nhds).and self_mem_nhdsWithin))).exists
  have hd0 : 0 < d := hgt
  let S := {g | Potential C L g}
  have hu := eval_lip_continuous (s := band C L) id continuous_id
    (fun _ hg => band_lip hg)
  have huv := hu.mono (Set.prod_mono_right
    (Set.subset_univ (sphere (0:SpatialPoint) (‖x‖-d))))
  obtain ⟨v,hv,hall⟩ := (isCompact_sphere (0:SpatialPoint) (‖x‖-d)).mem_uniformity_of_prod
    (f := fun g : Profile => g) huv (q := f) (by exact h) (dist_mem_uniformity hd0)
  have hv' := (nhdsWithin_mono f (show S ⊆ band C L from subset_closure)) hv
  have hne : (𝓝[S] f).NeBot := mem_closure_iff_nhdsWithin_neBot.mp h
  obtain ⟨g,hgv,hg⟩ := ((show ∀ᶠ g in 𝓝[S] f, g ∈ v from hv').and self_mem_nhdsWithin).exists
  have ht : f x-d ∈ Ioc (0:ℝ) 1 :=
    ⟨sub_pos.mpr hdf,(sub_le_self _ hd0.le).trans (band_range h x).2⟩
  apply hd.not_ge
  apply Potential.sphere hg (sub_pos.mpr hdx) ht
  intro y hy
  have hdist : dist (g y) (f y) < d := hall g hgv y (mem_sphere_zero_iff_norm.mpr hy)
  rw [Real.dist_eq,abs_lt] at hdist
  linarith only [hdist.1,ho y (hy.trans_lt (sub_lt_self _ hd0))]

end JSPPenrose.BrayHalf

