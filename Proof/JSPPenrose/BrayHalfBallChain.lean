import JSPPenrose.BrayHalfMeanShift

/-! Chaining interior balls on a connected bounded domain. -/
noncomputable section
namespace JSPPenrose.BrayHalf.Shell
open MeasureTheory Filter Set Metric Function
open scoped Topology ENNReal NNReal RealInnerProductSpace ContDiff
set_option maxHeartbeats 1100000
set_option backward.isDefEq.respectTransparency false
variable {U V W K L : Set SpatialPoint} {a b c d m r R T q : ℝ}
  {x y z : SpatialPoint} {f g : SpatialPoint → ℝ}


structure Regular (U K : Set SpatialPoint) : Prop where
  open_set : IsOpen K
  inside : K ⊆ U
  estimate : ∃ C > (0:ℝ), ∀ f : SpatialPoint → ℝ, ContDiff ℝ ∞ f →
    ∃ a, osc K f a ≤ C * energy U f

theorem Regular.around (hu : IsOpen U) (hb : Bornology.IsBounded U) (hx : x ∈ U) :
    ∃ K, Regular U K ∧ x ∈ K := by
  obtain ⟨r,hr,hi⟩ := isOpen_iff.mp hu x hx
  obtain ⟨C,hC,h⟩ := ball_constant
  refine ⟨ball x r, ⟨isOpen_ball,hi,C*r^2,by positivity,?_⟩, mem_ball_self hr⟩
  intro f hf
  obtain ⟨a,ha⟩ := h f hf x r hr
  exact ⟨a,ha.trans (mul_le_mul_of_nonneg_left (energy_mono hb hf hi) (by positivity))⟩

theorem Regular.union (hK : Regular U K) (hL : Regular U L) (hb : Bornology.IsBounded U)
    (hne : (K ∩ L).Nonempty) : Regular U (K ∪ L) := by
  have hk := hb.subset hK.inside
  have hl := hb.subset hL.inside
  have hp := real_pos (hk.subset inter_subset_left) (hK.open_set.inter hL.open_set) hne
  obtain ⟨C,hC,h⟩ := hK.estimate
  obtain ⟨D,hD,j⟩ := hL.estimate
  have hnn : 0 ≤ volume.real L := measureReal_nonneg
  let T := 2 / volume.real (K ∩ L)
  have ht : 0 < T := by unfold T; positivity
  refine ⟨hK.open_set.union hL.open_set,union_subset hK.inside hL.inside,
    C+2*(D+volume.real L * (T * (C+D))),by positivity,?_⟩
  intro f hf
  obtain ⟨a,ha⟩ := h f hf
  obtain ⟨b,hb'⟩ := j f hf
  refine ⟨a,?_⟩
  calc
    _ ≤ _ := osc_union hk hl hK.open_set.measurableSet hf.continuous a
    _ ≤ C * energy U f + 2 * (D * energy U f +
        volume.real L * (T * (C * energy U f + D * energy U f))) := by
      refine add_le_add ha ((osc_shift hl hf.continuous _ b).trans ?_)
      exact mul_le_mul_of_nonneg_left (add_le_add hb' (mul_le_mul_of_nonneg_left
        ((mean_shift hk hl hp hf.continuous a b).trans
          (mul_le_mul_of_nonneg_left (add_le_add ha hb') ht.le)) hnn)) (by norm_num)
    _ = _ := by ring

theorem compact_estimate (hu : IsOpen U) (hb : Bornology.IsBounded U)
    (hc : IsPreconnected U) (hx : x ∈ U) (hk : K ⊆ U) (hK : IsCompact K) :
    ∃ C > (0:ℝ), ∀ f : SpatialPoint → ℝ, ContDiff ℝ ∞ f →
      ∃ a, osc K f a ≤ C * energy U f := by
  let ι := {V : Set SpatialPoint // Regular U V ∧ x ∈ V}
  obtain ⟨L,hL,hxl⟩ := Regular.around hu hb hx
  let i₀ : ι := ⟨L,hL,hxl⟩
  have : Nonempty ι := ⟨i₀⟩
  let S := ⋃ i : ι, i.1
  have hS : IsOpen S := isOpen_iUnion fun i => i.2.1.open_set
  have hdir : Directed (· ⊆ ·) (fun i : ι => i.1) := by
    intro i j
    exact ⟨⟨i.1 ∪ j.1,i.2.1.union j.2.1 hb ⟨x,i.2.2,j.2.2⟩,Or.inl i.2.2⟩,
      subset_union_left,subset_union_right⟩
  have hO : IsOpen (U \ S) := by
    apply isOpen_iff_mem_nhds.mpr
    intro y hy
    obtain ⟨V,hV,hyv⟩ := Regular.around hu hb hy.1
    apply mem_of_superset (hV.open_set.mem_nhds hyv)
    intro z hz
    refine ⟨hV.inside hz, fun hz' => hy.2 ?_⟩
    obtain ⟨i,hi⟩ := mem_iUnion.mp hz'
    exact mem_iUnion.mpr ⟨⟨i.1 ∪ V,i.2.1.union hV hb ⟨z,hi,hz⟩,Or.inl i.2.2⟩,
      Or.inr hyv⟩
  have hU : U ⊆ S := by
    intro y hy
    by_contra hn
    obtain ⟨z,_,hz,hz'⟩ := hc S (U \ S) hS hO (by tauto_set)
      ⟨x,hx,mem_iUnion.mpr ⟨i₀,hxl⟩⟩ ⟨y,hy,hy,hn⟩
    exact hz'.2 hz
  obtain ⟨i,hi⟩ := hK.elim_directed_cover (fun i : ι => i.1)
    (fun i => i.2.1.open_set) (hk.trans hU) hdir
  obtain ⟨C,hC,h⟩ := i.2.1.estimate
  refine ⟨C,hC,fun f hf => ?_⟩
  obtain ⟨a,ha⟩ := h f hf
  exact ⟨a,(osc_mono (hb.subset i.2.1.inside) hf.continuous _ hi).trans ha⟩

end JSPPenrose.BrayHalf.Shell
