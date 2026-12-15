import JSPPenrose.ExteriorSlowJet

/-! Arithmetic, smooth evaluation and finite products for normalized first jets. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000
namespace JSPPenrose.FixedProfileJet.Exterior
open Set Filter Metric Matrix Elliptic CoupledWarp AsymptoticEnd
open scoped Topology ContDiff RealInnerProductSpace Matrix.Norms.Elementwise

open EllipticPdes.Sobolev CompactFlatHessian Bornology

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  {d : SpatialPoint → ℝ} {p q : ℝ}
variable {f : SpatialPoint → SpatialPoint → E} {g : SpatialPoint → SpatialPoint → F}
  {a : E} {b : F}

theorem SlowJet.center {s : SpatialPoint → E}
    (hs : Tendsto s (cocompact SpatialPoint) (𝓝 a)) :
    SlowJet d (fun x _ => s x) a := by
  refine ⟨hs,Eventually.of_forall fun _ => differentiableAt_const _,?_⟩
  intro i
  apply tendsto_const_nhds.congr
  intro x
  simp

theorem SlowJet.add {u : SpatialPoint → SpatialPoint → E} {v : E}
    (h : SlowJet d f a) (k : SlowJet d u v) :
    SlowJet d (fun x y => f x y + u x y) (a+v) :=
  (h.prod k).map (u:=fun z : E × E => z.1 + z.2) (contDiffAt_fst.add contDiffAt_snd)

theorem SlowJet.sub {u : SpatialPoint → SpatialPoint → E} {v : E}
    (h : SlowJet d f a) (k : SlowJet d u v) :
    SlowJet d (fun x y => f x y - u x y) (a-v) :=
  (h.prod k).map (u:=fun z : E × E => z.1 - z.2) (contDiffAt_fst.sub contDiffAt_snd)

theorem SlowJet.smul {s : SpatialPoint → SpatialPoint → ℝ} {t : ℝ}
    (h : SlowJet d s t) (k : SlowJet d f a) :
    SlowJet d (fun x y => s x y • f x y) (t • a) :=
  (h.prod k).map (u:=fun z : ℝ × E => z.1 • z.2) (contDiffAt_fst.smul contDiffAt_snd)

theorem SlowJet.mul {s u : SpatialPoint → SpatialPoint → ℝ} {t v : ℝ}
    (h : SlowJet d s t) (k : SlowJet d u v) :
    SlowJet d (fun x y => s x y * u x y) (t*v) := h.smul k

theorem SlowJet.pi {ι : Type*} [Fintype ι] {s : ι → SpatialPoint → SpatialPoint → E}
    {t : ι → E} (h : ∀ i, SlowJet d (s i) (t i)) :
    SlowJet d (fun x y i => s i x y) t := by
  have hd : ∀ᶠ x in cocompact SpatialPoint, DifferentiableAt ℝ (fun y i => s i x y) x := by
    filter_upwards [eventually_all.mpr fun i => (h i).diff] with x hx
    exact differentiableAt_pi.mpr hx
  refine ⟨tendsto_pi_nhds.mpr (fun i => (h i).value),hd,fun j => tendsto_pi_nhds.mpr fun i => ?_⟩
  apply ((h i).slope j).congr'
  filter_upwards [hd] with x hx
  rw [Pi.smul_apply]
  exact congrArg (d x • ·) (congrArg (fun L : SpatialPoint →L[ℝ] E => L (spatialDirection j)) (fderiv_apply hx i))

end JSPPenrose.FixedProfileJet.Exterior
