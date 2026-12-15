import JSPPenrose.CutValueEnergy
import JSPPenrose.EnergySmallScale
import JSPPenrose.CutJetNorm

/-! The scaled output becomes small in the intrinsic C¹ norm uniformly as the scale tends to zero. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000
namespace JSPPenrose.FixedProfileJet.PreparedHolderProblem
open Bundle Set Filter MeasureTheory Manifold Metric OuterAtlas ManifoldMixedGraph IntrinsicH1
open ChartComparison ProfileHomotopy EllipticPdes.Sobolev
open scoped Topology Manifold ContDiff RealInnerProductSpace NNReal ENNReal
variable {M : Type*} [TopologicalSpace M] [T2Space M]
  [ChartedSpace (EuclideanHalfSpace 3) M] [IsManifold (𝓡∂ 3) ∞ M] {data : SmoothInitialData M}
local instance ScaledNormSmallMeas : MeasurableSpace M := borel M
local instance ScaledNormSmallBorel : BorelSpace M := ⟨rfl⟩
variable (A : PreparedHolderProblem data)

theorem value_small_of_energy {ι : Type*} {F : ι → M → ℝ}
    (jets : ∀ p ∈ A.cut, CommonBoundedJetAt A.cut F p) (ε : ℝ) (he : 0 < ε) :
    ∃ b > (0:ℝ), ∀ i, ∀ v : IntrinsicH1 data (interior A.cut) A.compactInterior,
      (valueMap data A.compactInterior v : M → ℝ) =ᵐ[data.volume.restrict (interior A.cut)] F i →
      ‖v‖^2 < b → ∀ q ∈ A.cut, |F i q| ≤ ε := by
  classical
  choose U op hit d pos bound using (fun p : A.cut =>
    A.local_small_of_energy p.2 (jets p p.2) ε he)
  obtain ⟨s,cover⟩ := A.compact.elim_finite_subcover U op (by
    intro p hp
    exact mem_iUnion.mpr ⟨⟨p,hp⟩,hit ⟨p,hp⟩⟩)
  let t := insert ε (s.image d)
  have ne : t.Nonempty := Finset.insert_nonempty _ _
  let b := t.min' ne
  have posb : 0 < b := by
    have mem : b ∈ t := t.min'_mem ne
    rcases Finset.mem_insert.mp mem with eq|h
    · rw [eq];exact he
    obtain ⟨p,_,eq⟩ := Finset.mem_image.mp h
    rw [← eq]; exact pos p
  refine ⟨b,posb,?_⟩
  intro i v hv low q hq
  obtain ⟨p,hp⟩ := mem_iUnion.mp (cover hq)
  obtain ⟨hs,hu⟩ := mem_iUnion.mp hp
  have le : b ≤ d p := t.min'_le _ (Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ hs))
  exact bound p i v hv (low.trans_le le) q ⟨hu,hq⟩

variable [ConnectedSpace M]

theorem scaled_norm_small (B : ℝ) (hb : 0 ≤ B) (ε : ℝ) (he : 0 < ε) :
    ∃ η > (0:ℝ), ∀ i : A.ScaledInput B, |i.t| < η → ‖i.out‖ ≤ ε := by
  let F := fun i : A.ScaledInput B => i.out.val
  have jets := A.scaled_family_jet B hb
  have bounded (p : M) (hp : p ∈ A.cut) :=
    A.bounded_jet_at F p hp (jets p hp) zero_le_one (fun i => i.small)
  obtain ⟨δ,hδ,norm⟩ := A.norm_of_common_jets F jets ε he
  obtain ⟨b,hb',values⟩ := A.value_small_of_energy bounded δ hδ
  obtain ⟨c,hc,C,hC,D,hD,energy⟩ := A.scaled_energy B hb
  obtain ⟨η,hη,small⟩ := CompactFlatHessian.small_of_scaled_energy hc hC hD hb'
  refine ⟨η,hη,?_⟩
  intro i hi
  obtain ⟨v,hv,h⟩ := energy i
  have low := values i v hv (small _ _ hi h)
  let j : A.ScaledInput B := ⟨i.s,i.Z,0,i.path,i.bound,by simp,by simp⟩
  have hj : F j = 0 := by
    change (j.out : A.Input).val = _
    have : j.out = 0 := zero_smul ℝ (A.nextField i.s i.Z)
    rw [this];rfl
  have hnorm := norm i j (by
    intro q hq
    rw [hj]
    change |(F i).val q - 0| ≤ _
    rw [sub_zero]
    exact low q hq)
  rw [hj,dist_zero_right] at hnorm
  exact hnorm

end JSPPenrose.FixedProfileJet.PreparedHolderProblem
