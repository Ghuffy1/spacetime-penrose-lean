import JSPPenrose.ResponseEnergyLimit

/-! Identification of every strong field limit by the weak solutions on the common energy space. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000
namespace JSPPenrose.FixedProfileJet.PreparedHolderProblem
open Bundle Set Filter MeasureTheory Manifold Metric OuterAtlas ManifoldMixedGraph IntrinsicH1
open ChartComparison ProfileHomotopy EllipticPdes.Sobolev
open scoped Topology Manifold ContDiff RealInnerProductSpace NNReal ENNReal
variable {M : Type*} [TopologicalSpace M] [T2Space M]
  [ChartedSpace (EuclideanHalfSpace 3) M] [IsManifold (𝓡∂ 3) ∞ M] {data : SmoothInitialData M}
local instance ResponseLimitUniqueMeas : MeasurableSpace M := borel M
local instance ResponseLimitUniqueBorel : BorelSpace M := ⟨rfl⟩
variable (A : PreparedHolderProblem data)

theorem energy_rep_unique {v : ℕ → A.CutEnergy} {u : A.CutEnergy}
    (h : Tendsto v atTop (𝓝 u))
    {Y : ℕ → A.Input} {H F : A.Input}
    (hY : Tendsto Y atTop (𝓝 H))
    (rep : ∀ n, (valueMap data A.compactInterior (v n) : M → ℝ)
      =ᵐ[data.volume.restrict (interior A.cut)] (Y n).val.val)
    (target : (valueMap data A.compactInterior u : M → ℝ)
      =ᵐ[data.volume.restrict (interior A.cut)] F.val.val) : H = F := by
  let : SecondCountableTopology M := second_countable_of_two_end_cut A.c A.b A.R A.T A.compact
  let V := valueMap data A.compactInterior
  have ht : Tendsto (fun n => V (v n)) atTop (𝓝 (V u)) :=
    (V.continuous.tendsto u).comp h
  obtain ⟨φ,hφ,ae⟩ := (tendstoInMeasure_of_tendsto_Lp ht).exists_seq_tendsto_ae
  have point (x : M) (hx : x ∈ A.cut) :
      Tendsto (fun n => (Y (φ n)).val.val x) atTop (𝓝 (H.val.val x)) := by
    apply Metric.tendsto_nhds.mpr
    intro ε he
    filter_upwards [Metric.tendsto_nhds.mp (hY.comp hφ.tendsto_atTop) ε he] with n hn
    rw [Real.dist_eq]
    change dist (Y (φ n)) H < ε at hn
    rw [dist_eq_norm] at hn
    let f := (Y (φ n)).val-H.val
    exact (((f.norm_le_iff (norm_nonneg f)).mp le_rfl x hx).1).trans_lt hn
  have eq : H.val.val =ᵐ[data.volume.restrict (interior A.cut)] F.val.val := by
    filter_upwards [ae_restrict_of_ae ae,ae_all_iff.mpr rep,target,
      ae_restrict_mem isOpen_interior.measurableSet] with x hx hx' hy hi
    have hx₀ : Tendsto (fun n => (Y (φ n)).val.val x) atTop (𝓝 (V u x)) :=
      hx.congr' (Eventually.of_forall fun n => hx' (φ n))
    exact (tendsto_nhds_unique (point x (interior_subset hi)) hx₀).trans hy
  apply Subtype.ext
  exact Subtype.ext (HolderDirichletOn.ext_ae data (A.decode H).property (A.decode F).property eq)

variable [ConnectedSpace M]

theorem response_limit_unique {i : ℝ × A.Input} {s : ℕ → ℝ × A.Input}
    (hs : Tendsto s atTop (𝓝 i)) (B : ℝ) (hb : 0 ≤ B)
    (hp : i.1 ∈ Icc (0:ℝ) 4) (hbi : ‖i.2‖ ≤ B)
    (time : ∀ n, (s n).1 ∈ Icc (0:ℝ) 4) (bd : ∀ n, ‖(s n).2‖ ≤ B)
    {H : A.Input} (hY : Tendsto (fun n => A.nextField (s n).1 (s n).2) atTop (𝓝 H)) :
    H = A.nextField i.1 i.2 := by
  let a := A.response_witness i
  let b := fun n => A.response_witness (s n)
  have limit := A.response_energy_limit hs B hb hp hbi time bd hY a b
  exact A.energy_rep_unique limit hY (fun n => (b n).rep) a.rep

end JSPPenrose.FixedProfileJet.PreparedHolderProblem
