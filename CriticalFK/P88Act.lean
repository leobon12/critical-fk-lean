import CriticalFK.P88Fields
import MoT.S03S2F

/-! P88, part D: the automorphisms read on the half-plane, their derivative as an
explicit measurable function of the automorphism, and the regular edge points. -/

noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint MoT MoT.Anc
open scoped ENNReal Classical ComplexConjugate

namespace CriticalFK.P88
open S04

/-- The automorphism `g` on the half-plane. -/
def act (g : DiskAut) (z : ℂ) : ℂ := uncayley (autMap g (S04.cayley z))

theorem conf_act (g : DiskAut) : Conf (act g) hWin hWin := conf_uncayley.comp ((conf_aut g).comp conf_cayley)

theorem cayley_lt {z : ℂ} (hz : z ∈ points hWin) : ‖S04.cayley z‖ < 1 := mem_disk.1 (conf_cayley.maps hz)

theorem cayley_act {g : DiskAut} {z : ℂ} (hz : z ∈ points hWin) : S04.cayley (act g z) = autMap g (S04.cayley z) :=
  cayley_uncayley (ne_one_of (autMap_lt g (cayley_lt hz)))

theorem act_mul (a g : DiskAut) : EqOn (act a ∘ act g) (act (autM a g)) (points hWin) := fun z hz => by
  show uncayley (autMap a (S04.cayley (act g z))) = _
  rw [cayley_act hz, ← autM_map a g (cayley_lt hz).le]
  rfl

theorem measurable_uncayley : Measurable uncayley := by unfold uncayley; fun_prop

theorem measurable_act2 : Measurable fun p : DiskAut × ℂ => act p.1 p.2 :=
  measurable_uncayley.comp (measurable_autMap2.comp (measurable_fst.prodMk (measurable_cayley.comp measurable_snd)))

/-- The explicit derivative. -/
def dact (g : DiskAut) (z : ℂ) : ℂ :=
  2 * Complex.I / (1 - autMap g (S04.cayley z)) ^ 2 *
    (g.1.2 * (1 - conj g.1.1 * g.1.1) / (1 - conj g.1.1 * S04.cayley z) ^ 2 * (2 * Complex.I / (z + Complex.I) ^ 2))

theorem hasDeriv_cayley {z : ℂ} (h : z + Complex.I ≠ 0) : HasDerivAt S04.cayley (2 * Complex.I / (z + Complex.I) ^ 2) z := by
  have h1 := ((hasDerivAt_id z).sub_const Complex.I).div ((hasDerivAt_id z).add_const Complex.I) h
  refine h1.congr_deriv ?_
  simp only [id]
  congr 1
  ring

theorem hasDeriv_uncayley {w : ℂ} (h : 1 - w ≠ 0) : HasDerivAt uncayley (2 * Complex.I / (1 - w) ^ 2) w := by
  have h1 := (((hasDerivAt_id w).const_add 1).const_mul Complex.I).div ((hasDerivAt_id w).const_sub 1) h
  refine h1.congr_deriv ?_
  simp only [id]
  congr 1
  ring

theorem hasDeriv_aut (g : DiskAut) {c : ℂ} (h : 1 - conj g.1.1 * c ≠ 0) :
    HasDerivAt (autMap g) (g.1.2 * (1 - conj g.1.1 * g.1.1) / (1 - conj g.1.1 * c) ^ 2) c := by
  have h1 := (((hasDerivAt_id c).sub_const g.1.1).const_mul g.1.2).div
    (((hasDerivAt_id c).const_mul (conj g.1.1)).const_sub 1) h
  refine h1.congr_deriv ?_
  simp only [id]
  congr 1
  ring

/-- The three denominators do not vanish. -/
def Fine (g : DiskAut) (z : ℂ) : Prop :=
  z + Complex.I ≠ 0 ∧ 1 - conj g.1.1 * S04.cayley z ≠ 0 ∧ 1 - autMap g (S04.cayley z) ≠ 0

theorem hasDeriv_act {g : DiskAut} {z : ℂ} (h : Fine g z) : HasDerivAt (act g) (dact g z) z :=
  (hasDeriv_uncayley h.2.2).comp z ((hasDeriv_aut g h.2.1).comp z (hasDeriv_cayley h.1))

theorem dact_ne {g : DiskAut} {z : ℂ} (h : Fine g z) : dact g z ≠ 0 := by
  have h2 : (2 * Complex.I : ℂ) ≠ 0 := by simp
  exact mul_ne_zero (div_ne_zero h2 (pow_ne_zero 2 h.2.2)) (mul_ne_zero
    (div_ne_zero (mul_ne_zero (unit_ne g) (one_sub_ne g.2.1 g.2.1.le)) (pow_ne_zero 2 h.2.1))
    (div_ne_zero h2 (pow_ne_zero 2 h.1)))

theorem cont_dact {g : DiskAut} {z : ℂ} (h : Fine g z) : ContinuousAt (dact g) z := by
  have h1 := (hasDeriv_cayley h.1).continuousAt
  have h2 : ContinuousAt (fun z => autMap g (S04.cayley z)) z :=
    ContinuousAt.comp (g := autMap g) (f := S04.cayley) (hasDeriv_aut g h.2.1).continuousAt h1
  unfold dact
  refine ContinuousAt.mul (continuousAt_const.div ((continuousAt_const.sub h2).pow 2) (pow_ne_zero 2 h.2.2))
    (ContinuousAt.mul (continuousAt_const.div ((continuousAt_const.sub (continuousAt_const.mul h1)).pow 2) (pow_ne_zero 2 h.2.1))
      (continuousAt_const.div ((continuousAt_id.add continuousAt_const).pow 2) (pow_ne_zero 2 h.1)))

theorem measurable_dact (z : ℂ) : Measurable fun g : DiskAut => dact g z := by
  have hc : Measurable (conj : ℂ → ℂ) := Complex.continuous_conj.measurable
  have a1 : Measurable fun g : DiskAut => g.1.1 := measurable_subtype_coe.fst
  have a2 : Measurable fun g : DiskAut => g.1.2 := measurable_subtype_coe.snd
  have a3 : Measurable fun g : DiskAut => autMap g (S04.cayley z) := measurable_autMap2.comp (measurable_id.prodMk measurable_const)
  unfold dact
  exact (measurable_const.div ((measurable_const.sub a3).pow_const 2)).mul
    (((a2.mul (measurable_const.sub ((hc.comp a1).mul a1))).div
      ((measurable_const.sub ((hc.comp a1).mul measurable_const)).pow_const 2)).mul measurable_const)

theorem fine_half (g : DiskAut) {z : ℂ} (hz : z ∈ points hWin) : Fine g z :=
  ⟨QuantumZipper.CA.add_I_ne_zero_of_im_nonneg (le_of_lt hz), one_sub_ne g.2.1 (cayley_lt hz).le,
    fun h => ne_one_of (autMap_lt g (cayley_lt hz)) (sub_eq_zero.1 h).symm⟩

/-- The edge point `x` is not moved to one of the two marks `∞`, `0`. -/
def Reg (g : DiskAut) (x : ℝ) : Prop := autMap g (S04.cayley x) ≠ 1 ∧ autMap g (S04.cayley x) ≠ -1

theorem fine_edge {g : DiskAut} {x : ℝ} (hx : Reg g x) : Fine g x :=
  ⟨QuantumZipper.CA.add_I_ne_zero_of_im_nonneg (by simp), one_sub_ne g.2.1 (cayley_real x).le,
    fun h => hx.1 (sub_eq_zero.1 h).symm⟩

theorem cayley_zero : S04.cayley 0 = -1 := by norm_num [S04.cayley]

theorem act_ne {g : DiskAut} {x : ℝ} (hx : Reg g x) : act g x ≠ 0 := fun h => hx.2 (by
  have h1 := cayley_uncayley hx.1
  rw [show uncayley (autMap g (S04.cayley x)) = act g x from rfl, h, cayley_zero] at h1
  exact h1.symm)

/-- `J` is free of moved marks. -/
def NoMark (J : Set ℝ) : Set DiskAut := {g | ∀ x ∈ J, Reg g x}

theorem fine_on {J : Set ℝ} {g : DiskAut} (hg : g ∈ NoMark J) {z : ℂ} (hz : z ∈ points hWin ∪ onLine J) :
    Fine g z ∧ act g z ≠ 0 := by
  rcases hz with hz | ⟨x, hx, rfl⟩
  · exact ⟨fine_half g hz, MoT.S03S2.half_nz ((conf_act g).maps hz)⟩
  · exact ⟨fine_edge (hg x hx), act_ne (hg x hx)⟩

theorem cont_log_dact {J : Set ℝ} {g : DiskAut} (hg : g ∈ NoMark J) :
    ContinuousOn (fun z => Real.log ‖dact g z‖) (points hWin ∪ onLine J) := fun z hz =>
  (((cont_dact (fine_on hg hz).1).norm).log (norm_ne_zero_iff.2 (dact_ne (fine_on hg hz).1))).continuousWithinAt

theorem cont_act {J : Set ℝ} {g : DiskAut} (hg : g ∈ NoMark J) : ContinuousOn (act g) (points hWin ∪ onLine J) := fun z hz =>
  (hasDeriv_act (fine_on hg hz).1).continuousAt.continuousWithinAt

theorem corr_act (γ : ℝ) (g : DiskAut) : EqOn (corr γ (act g)) (fun z => Q γ * Real.log ‖dact g z‖) (points hWin) := fun z hz => by
  unfold corr; rw [(hasDeriv_act (fine_half g hz)).deriv]

theorem cayley_inj {x y : ℝ} (h : S04.cayley (x:ℂ) = S04.cayley (y:ℂ)) : x = y := by
  have h1 := uncayley_cayley (z := (x:ℂ)) (by simp)
  rw [h, uncayley_cayley (by simp)] at h1
  exact_mod_cast h1.symm

end CriticalFK.P88
