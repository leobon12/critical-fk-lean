import CriticalFK.P456Recon
import CriticalFK.P456Unique
import CriticalFK.P456PathLawC
import MoT.S04J0

/-! # P456. The beads of a piece as a point measure; removal of the first bead -/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology MoT.Lev
open scoped ENNReal NNReal Classical

namespace CriticalFK.P456
open MoT (pointMeasure)
open MoT.POIA (nexp nexp_add nexp_le_one nexp_zero measurable_nexp)

/-- **Telescoping** in the order of `v`. -/
lemma sum_ord {ι : Type*} (v : ι → ℝ) (hv : Function.Injective v) (a : ι → ℝ≥0∞) (hf : {i | a i ≠ 0}.Finite) :
    nexp (∑' i, a i) + ∑' i, (1 - nexp (a i)) * nexp (∑' j, if v i < v j then a j else 0) = 1 := by
  have key : ∀ s : Finset ι, nexp (∑ i ∈ s, a i) + ∑ i ∈ s, (1 - nexp (a i)) * nexp (∑ j ∈ s, if v i < v j then a j else 0) = 1 := by
    intro s
    induction s using Finset.induction_on_min_value v with
    | empty => simp
    | insert m s hm hmin ih =>
      have h1 : ∀ j ∈ s, v m < v j := fun j hj => lt_of_le_of_ne (hmin j hj) fun h => hm (hv h ▸ hj)
      have h2 : ∑ j ∈ insert m s, (if v m < v j then a j else 0) = ∑ j ∈ s, a j := by
        rw [Finset.sum_insert hm, ite_eq_right (lt_irrefl _), zero_add]
        exact Finset.sum_congr rfl fun j hj => ite_eq_left (h1 j hj)
      have h3 : ∀ i ∈ s, ∑ j ∈ insert m s, (if v i < v j then a j else 0) = ∑ j ∈ s, if v i < v j then a j else 0 := by
        intro i hi
        rw [Finset.sum_insert hm, ite_eq_right (h1 i hi).not_gt, zero_add]
      have h4 : ∑ i ∈ s, (1 - nexp (a i)) * nexp (∑ j ∈ insert m s, if v i < v j then a j else 0) =
          ∑ i ∈ s, (1 - nexp (a i)) * nexp (∑ j ∈ s, if v i < v j then a j else 0) := Finset.sum_congr rfl fun i hi => by rw [h3 i hi]
      rw [Finset.sum_insert hm, Finset.sum_insert hm, h2, h4, nexp_add, ← add_assoc,
        ← add_mul, add_tsub_cancel_of_le (nexp_le_one _), one_mul, ih]
  have h0 : ∀ i ∉ hf.toFinset, a i = 0 := fun i hi => by simpa using hi
  have e1 : ∑' i, a i = ∑ i ∈ hf.toFinset, a i := tsum_eq_sum h0
  have e2 : ∀ i, ∑' j, (if v i < v j then a j else 0) = ∑ j ∈ hf.toFinset, if v i < v j then a j else 0 := fun i =>
    tsum_eq_sum fun j hj => by rw [h0 j hj, ite_self]
  rw [e1, tsum_eq_sum (s := hf.toFinset) fun i hi => by rw [h0 i hi]; simp]
  simp only [e2]
  exact key _

/-! ## The lists of the beads -/

/-- Start, sizes. -/
def prj (z : Z) : X3 := (z.1, (z.2.1, z.2.2.1.2))
lemma meas_prj : Measurable prj := by unfold prj; fun_prop

/-- The label: `false` the start of the bead, `true` the start for time read backwards from `T`. -/
def lb (b : Bool) (T : ℝ) (z : X3) : X3 := if b then (T - z.1 - z.2.2, z.2) else z
lemma meas_lb (b : Bool) : Measurable fun p : ℝ × X3 => lb b p.1 p.2 := by
  cases b
  · simp only [lb, Bool.false_eq_true, if_false]; fun_prop
  · simp only [lb, if_true]; fun_prop

/-- The list of the beads. -/
def R0 (e : E) : ℕ → Option Z := fun n => (en e.2 n).map (bd e.2)

lemma meas_bd {X : Type*} [MeasurableSpace X] {t : X → ℝ≥0} {x : X → SP} (ht : Measurable t) (hx : Measurable x) :
    Measurable fun a => bd (x a) (t a) := (meas_gm' ht hx).coe_nnreal_real.prodMk (meas_exc ht hx)

lemma omap_eq {A B : Type} (o : Option A) (f : A → B) : o.map f = o.elim none fun a => some (f a) := by cases o <;> rfl

lemma meas_omap {X A B : Type} [MeasurableSpace X] [MeasurableSpace A] [MeasurableSpace B] {o : X → Option A} (ho : Measurable o)
    {f : X → A → B} (hf : Measurable (Function.uncurry f)) : Measurable fun x => (o x).map (f x) := by
  simp only [omap_eq]
  exact measurable_elim ho measurable_const (MoT.S06P1B.measurable_some'.comp hf)

lemma meas_R0 : Measurable R0 := measurable_pi_iff.2 fun n =>
  meas_omap ((measurable_pi_iff.1 meas_en n).comp measurable_snd) (f := fun e : E => bd e.2)
    (meas_bd (measurable_snd : Measurable fun p : E × ℝ≥0 => p.2) (measurable_snd.comp measurable_fst))

/-- The list of the labels and sizes. -/
def Lb (b : Bool) (e : E) : ℕ → Option X3 := fun n => (R0 e n).map fun z => lb b e.1.2 (prj z)
lemma meas_Lb (b : Bool) : Measurable (Lb b) := measurable_pi_iff.2 fun n =>
  meas_omap (measurable_pi_iff.1 meas_R0 n) (f := fun (e : E) z => lb b e.1.2 (prj z))
    ((meas_lb b).comp ((by fun_prop : Measurable fun p : E × Z => p.1.1.2).prodMk (meas_prj.comp measurable_snd)))

def Nb (b : Bool) (e : E) : Measure X3 := pointMeasure (Lb b e)
lemma meas_Nb (b : Bool) : Measurable (Nb b) := MoT.S04J0.measurable_pointMeasure.comp (meas_Lb b)

variable {e : E} {d : ℝ≥0} {b : Bool}

lemma lint_Nb (h : AD e.2) {φ : X3 → ℝ≥0∞} (hφ : Measurable φ) : ∫⁻ z, φ z ∂Nb b e = ∑' d : D e.2, φ (lb b e.1.2 (prj (bd e.2 d))) := by
  rw [Nb, MoT.S04J0.lintegral_pointMeasure _ hφ, ← sum_en h fun d => φ (lb b e.1.2 (prj (bd e.2 d)))]
  refine tsum_congr fun n => ?_
  unfold Lb R0
  cases en e.2 n <;> rfl

lemma lb_snd (b : Bool) (T : ℝ) (z : X3) : (lb b T z).2 = z.2 := by cases b <;> simp [lb]

lemma exc_l_pos (hd : d ∈ D e.2) : 0 < (exc d e.2).1 := sub_pos.2 hd.2
lemma GE.exc_t_pos (h : GE e) (hd : d ∈ D e.2) : 0 < (exc d e.2).2.1.2 := by
  rw [h.exc_T hd]
  exact sub_pos.2 (by exact_mod_cast (h.at hd).lt)

lemma GE.sum_t' (h : GE e) : ∑' d : D e.2, ENNReal.ofReal (exc d e.2).2.1.2 = ENNReal.ofReal e.1.2 := by
  rw [← h.sum_t]
  refine tsum_congr fun d => ?_
  rw [h.exc_T d.2, Ft, ← ENNReal.ofReal_coe_nnreal, NNReal.coe_sub (h.at d.2).lt.le]

lemma GE.sum_l' (h : GE e) : ∑' d : D e.2, ENNReal.ofReal (exc d e.2).1 = ENNReal.ofReal e.1.1 := h.sum_l

lemma GE.Tr_eq (h : GE e) : Tr (Nb b e) = e.1.2 := by
  rw [Tr, lint_Nb h.ad (φ := fun z => ENNReal.ofReal z.2.2) (by fun_prop)]
  simp only [lb_snd]
  change (∑' d : D e.2, ENNReal.ofReal (exc d e.2).2.1.2).toReal = _
  rw [h.sum_t', ENNReal.toReal_ofReal h.pT.le]

lemma GE.wt_eq (h : GE e) : wt (Nb b e) = ex2 1 1 e.1 := by
  rw [wt, lint_Nb h.ad (φ := fun z => lin z.2) (meas_lin.comp measurable_snd)]
  simp only [lb_snd]
  have : ∀ d : D e.2, lin (prj (bd e.2 d)).2 = ENNReal.ofReal (exc d e.2).1 + ENNReal.ofReal (exc d e.2).2.1.2 := fun d =>
    ENNReal.ofReal_add (exc_l_pos d.2).le (h.exc_t_pos d.2).le
  rw [tsum_congr this, ENNReal.tsum_add, h.sum_l', h.sum_t', ← ENNReal.ofReal_add h.pa.le h.pT.le,
    MoT.POIA.nexp_ofReal (add_pos h.pa h.pT).le, ex2]
  simp

/-- Only finitely many beads are longer than `δ`. -/
lemma GE.fin_long (h : GE e) {δ : ℝ} (hδ : 0 < δ) : {d : D e.2 | δ < (exc d e.2).2.1.2}.Finite := by
  have h1 : ∑' d : D e.2, ENNReal.ofReal (exc d e.2).2.1.2 ≠ ⊤ := by rw [h.sum_t']; exact ENNReal.ofReal_ne_top
  refine (ENNReal.finite_const_le_of_tsum_ne_top h1 (ENNReal.ofReal_pos.2 hδ).ne').subset fun d hd => ?_
  exact ENNReal.ofReal_le_ofReal (le_of_lt hd)

lemma GE.good_Nb (h : GE e) : (∀ᵐ z ∂Nb b e, 0 ≤ z.1 ∧ 0 < z.2.2) ∧ ∀ δ > (0 : ℝ), Nb b e {z | δ < z.2.2} < ⊤ := by
  constructor
  · have m1 : MeasurableSet {z : X3 | 0 ≤ z.1} := measurableSet_le measurable_const (by fun_prop)
    have m2 : MeasurableSet {z : X3 | 0 < z.2.2} := measurableSet_lt measurable_const (by fun_prop)
    have mS : MeasurableSet {z : X3 | 0 ≤ z.1 ∧ 0 < z.2.2} := m1.inter m2
    refine mem_ae_iff.2 ?_
    rw [← lintegral_indicator_one mS.compl, lint_Nb h.ad (measurable_one.indicator mS.compl), ENNReal.tsum_eq_zero]
    intro d
    refine indicator_of_notMem (not_not.2 ⟨?_, ?_⟩) _
    · cases b
      · exact NNReal.coe_nonneg _
      · change 0 ≤ e.1.2 - (gm d e.2 : ℝ) - (exc d e.2).2.1.2
        rw [h.exc_T d.2]; linarith [h.D_lt d.2]
    · rw [lb_snd]; exact h.exc_t_pos d.2
  · intro δ hδ
    have mS : MeasurableSet {z : X3 | δ < z.2.2} := measurableSet_lt measurable_const (by fun_prop)
    have h1 : ∫⁻ z, ENNReal.ofReal z.2.2 ∂Nb b e ≠ ⊤ := by
      rw [lint_Nb h.ad (φ := fun z => ENNReal.ofReal z.2.2) (by fun_prop)]
      simp only [lb_snd]
      change ∑' d : D e.2, ENNReal.ofReal (exc d e.2).2.1.2 ≠ ⊤
      rw [h.sum_t']; exact ENNReal.ofReal_ne_top
    refine (measure_mono fun z hz => ?_).trans_lt ((meas_ge_le_lintegral_div (f := fun z : X3 => ENNReal.ofReal z.2.2) (by fun_prop) (ENNReal.ofReal_pos.2 hδ).ne' ENNReal.ofReal_ne_top).trans_lt
      (ENNReal.div_lt_top h1 (ENNReal.ofReal_pos.2 hδ).ne'))
    exact ENNReal.ofReal_le_ofReal (le_of_lt hz)

end CriticalFK.P456
