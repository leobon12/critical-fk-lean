import CriticalFK.P456Ord

/-! # P456. Point measures with finitely many points in each cell: a kernel, and the functionals of a chain -/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped ENNReal NNReal Classical

namespace CriticalFK.P456
open MoT (pointMeasure)
open MoT.POIA (nexp nexp_add nexp_le_one nexp_zero measurable_nexp)

/-- The weight as a function on the points. -/
lemma mlz : Measurable fun z : X3 => lin z.2 := meas_lin.comp measurable_snd

/-- Cells: label in `(a-1,a]`, trunk length at least `1/j`. -/
def cell (z : X3) : ℕ := Nat.pair ⌈z.1⌉₊ ⌈1 / z.2.2⌉₊
lemma meas_cell : Measurable cell := by
  have h1 : Measurable fun z : X3 => ⌈z.1⌉₊ := Nat.measurable_ceil.comp (by fun_prop)
  have h2 : Measurable fun z : X3 => ⌈1 / z.2.2⌉₊ := Nat.measurable_ceil.comp (by fun_prop)
  exact (measurable_of_countable fun p : ℕ × ℕ => Nat.pair p.1 p.2).comp (h1.prodMk h2)
def Ce (k : ℕ) : Set X3 := cell ⁻¹' {k}
lemma measSet_Ce (k : ℕ) : MeasurableSet (Ce k) := meas_cell (measurableSet_singleton k)
def Nice (N : Measure X3) : Prop := ∀ k, N (Ce k) < ⊤

lemma Nice.mono {N N' : Measure X3} (h : Nice N) (hle : N' ≤ N) : Nice N' := fun k => (hle _).trans_lt (h k)
lemma Nice.restrict {N : Measure X3} (h : Nice N) (A : Set X3) : Nice (N.restrict A) := h.mono Measure.restrict_le_self
lemma Nice.add_dirac {N : Measure X3} (h : Nice N) (z : X3) : Nice (N + Measure.dirac z) := fun k => by
  rw [Measure.add_apply]; exact ENNReal.add_lt_top.2 ⟨h k, measure_lt_top _ _⟩

/-- The normalized restriction to a cell. -/
def nkC (k : ℕ) : Kernel (Measure X3) X3 where
  toFun N := if N (Ce k) < ⊤ then (N (Ce k))⁻¹ • N.restrict (Ce k) else 0
  measurable' := by
    have hB := measSet_Ce k
    refine Measurable.ite (measurableSet_lt (Measure.measurable_coe hB) measurable_const) ?_ measurable_const
    refine Measure.measurable_of_measurable_coe _ fun A hA => ?_
    simp only [Measure.smul_apply, Measure.restrict_apply hA, smul_eq_mul]
    exact (Measure.measurable_coe hB).inv.mul (Measure.measurable_coe (hA.inter hB))

instance (k : ℕ) : IsFiniteKernel (nkC k) := ⟨⟨1, ENNReal.one_lt_top, fun N => by
  change (if N (Ce k) < ⊤ then (N (Ce k))⁻¹ • N.restrict (Ce k) else 0) univ ≤ 1
  split_ifs with h
  · rw [Measure.smul_apply, Measure.restrict_apply_univ, smul_eq_mul]
    exact ENNReal.inv_mul_le_one _
  · simp⟩⟩

def dn (k : ℕ) (N : Measure X3) (_ : X3) : ℝ≥0∞ := if N (Ce k) < ⊤ then N (Ce k) else 0
lemma meas_dn (k : ℕ) : Measurable (Function.uncurry (dn k)) := by
  have h : Measurable fun N : Measure X3 => if N (Ce k) < ⊤ then N (Ce k) else 0 :=
    .ite (measurableSet_lt (Measure.measurable_coe (measSet_Ce k)) measurable_const) (Measure.measurable_coe (measSet_Ce k)) measurable_const
  exact h.comp measurable_fst
lemma dn_ne_top (k : ℕ) (N : Measure X3) (z : X3) : dn k N z ≠ ⊤ := by
  unfold dn; split_ifs with h
  · exact h.ne
  · exact ENNReal.zero_ne_top

/-- The kernel: the measure itself if it is nice. -/
def Kk : Kernel (Measure X3) X3 := Kernel.sum fun k => (nkC k).withDensity (dn k)
instance : IsSFiniteKernel Kk := by
  have : ∀ k, IsSFiniteKernel ((nkC k).withDensity (dn k)) := fun k => Kernel.IsSFiniteKernel.withDensity _ (dn_ne_top k)
  unfold Kk; infer_instance

lemma Kk_eq {N : Measure X3} (h : Nice N) : Kk N = N := by
  have h1 : ∀ k, (nkC k).withDensity (dn k) N = N.restrict (Ce k) := fun k => by
    rw [Kernel.withDensity_apply _ (meas_dn k)]
    have e1 : nkC k N = (N (Ce k))⁻¹ • N.restrict (Ce k) := ite_eq_left (h k)
    have e2 : dn k N = fun _ => N (Ce k) := funext fun _ => ite_eq_left (h k)
    rw [e1, e2, withDensity_const, smul_smul]
    by_cases hz : N (Ce k) = 0
    · rw [Measure.restrict_eq_zero.2 hz, smul_zero]
    · rw [ENNReal.mul_inv_cancel hz (h k).ne, one_smul]
  have hU : ⋃ k, Ce k = univ := eq_univ_of_forall fun z => mem_iUnion.2 ⟨cell z, rfl⟩
  have hd : Pairwise (Function.onFun Disjoint Ce) := fun a b hab => Set.disjoint_left.2 fun z h1 h2 => hab (h1.symm.trans h2)
  rw [Kk, Kernel.sum_apply]
  simp only [h1]
  rw [← Measure.restrict_iUnion hd measSet_Ce, hU, Measure.restrict_univ]

/-! ## The functionals -/

/-- Trunk length with labels in `(s,t)`. -/
def tB (s : ℝ) (N : Measure X3) (t : ℝ) : ℝ := (∫⁻ z, (if s < z.1 ∧ z.1 < t then ENNReal.ofReal z.2.2 else 0) ∂Kk N).toReal
/-- Weight of the labels in `(s,t)`, in `(s,u]`. -/
def wo (s t : ℝ) (N : Measure X3) : ℝ≥0∞ := nexp (∫⁻ z, (if s < z.1 ∧ z.1 < t then lin z.2 else 0) ∂Kk N)
def wB (s u : ℝ) (N : Measure X3) : ℝ≥0∞ := nexp (∫⁻ z, (if s < z.1 ∧ z.1 ≤ u then lin z.2 else 0) ∂Kk N)
/-- Sum of `φ` over the beads with labels in `(s,u]`, the trunk counted from `s` on, starting at `c`. -/
def JB (φ : X3 → ℝ≥0∞) (c s u : ℝ) (N : Measure X3) : ℝ≥0∞ :=
  ∫⁻ z, (if s < z.1 ∧ z.1 ≤ u then φ (c + tB s N z.1, z.2) else 0) ∂Kk N
def Gg (φ : X3 → ℝ≥0∞) (c s u : ℝ) (N : Measure X3) : ℝ≥0∞ := wB s u N * nexp (JB φ c s u N)

section Meas
variable {X : Type*} [MeasurableSpace X] {φ : X3 → ℝ≥0∞} {c s t u : X → ℝ} {N : X → Measure X3}

lemma meas_intK (hN : Measurable N) {f : X → X3 → ℝ≥0∞} (hf : Measurable (Function.uncurry f)) : Measurable fun x => ∫⁻ z, f x z ∂Kk (N x) :=
  hf.lintegral_kernel_prod_right' (κ := Kk.comap N hN)

lemma measSet_oo (hs : Measurable s) (ht : Measurable t) : MeasurableSet {p : X × X3 | s p.1 < p.2.1 ∧ p.2.1 < t p.1} := by
  have h1 : MeasurableSet {p : X × X3 | s p.1 < p.2.1} := measurableSet_lt (hs.comp measurable_fst) (by fun_prop)
  have h2 : MeasurableSet {p : X × X3 | p.2.1 < t p.1} := measurableSet_lt (by fun_prop) (ht.comp measurable_fst)
  exact h1.inter h2
lemma measSet_oc (hs : Measurable s) (ht : Measurable t) : MeasurableSet {p : X × X3 | s p.1 < p.2.1 ∧ p.2.1 ≤ t p.1} := by
  have h1 : MeasurableSet {p : X × X3 | s p.1 < p.2.1} := measurableSet_lt (hs.comp measurable_fst) (by fun_prop)
  have h2 : MeasurableSet {p : X × X3 | p.2.1 ≤ t p.1} := measurableSet_le (by fun_prop) (ht.comp measurable_fst)
  exact h1.inter h2

lemma meas_tB (hs : Measurable s) (hN : Measurable N) (ht : Measurable t) : Measurable fun x => tB (s x) (N x) (t x) :=
  (meas_intK hN (f := fun x z => if s x < z.1 ∧ z.1 < t x then ENNReal.ofReal z.2.2 else 0)
    (.ite (measSet_oo hs ht) (by fun_prop) measurable_const)).ennreal_toReal
lemma meas_wo (hs : Measurable s) (ht : Measurable t) (hN : Measurable N) : Measurable fun x => wo (s x) (t x) (N x) :=
  measurable_nexp.comp (meas_intK hN (f := fun x z => if s x < z.1 ∧ z.1 < t x then lin z.2 else 0)
    (.ite (measSet_oo hs ht) (meas_lin.comp (by fun_prop)) measurable_const))
lemma meas_wB (hs : Measurable s) (hu : Measurable u) (hN : Measurable N) : Measurable fun x => wB (s x) (u x) (N x) :=
  measurable_nexp.comp (meas_intK hN (f := fun x z => if s x < z.1 ∧ z.1 ≤ u x then lin z.2 else 0)
    (.ite (measSet_oc hs hu) (meas_lin.comp (by fun_prop)) measurable_const))
lemma meas_JB (hφ : Measurable φ) (hc : Measurable c) (hs : Measurable s) (hu : Measurable u) (hN : Measurable N) :
    Measurable fun x => JB φ (c x) (s x) (u x) (N x) := by
  refine meas_intK hN (f := fun x z => if s x < z.1 ∧ z.1 ≤ u x then φ (c x + tB (s x) (N x) z.1, z.2) else 0) (.ite (measSet_oc hs hu) ?_ measurable_const)
  have h1 : Measurable fun p : X × X3 => tB (s p.1) (N p.1) p.2.1 := meas_tB (hs.comp measurable_fst) (hN.comp measurable_fst) (by fun_prop)
  exact hφ.comp (((hc.comp measurable_fst).add h1).prodMk (by fun_prop))
lemma meas_Gg (hφ : Measurable φ) (hc : Measurable c) (hs : Measurable s) (hu : Measurable u) (hN : Measurable N) :
    Measurable fun x => Gg φ (c x) (s x) (u x) (N x) := (meas_wB hs hu hN).mul (measurable_nexp.comp (meas_JB hφ hc hs hu hN))
end Meas

/-! ## Rules -/

variable {φ : X3 → ℝ≥0∞} {c s t u : ℝ} {N : Measure X3}

lemma measSet_gt (s : ℝ) : MeasurableSet {z : X3 | s < z.1} := measurableSet_lt measurable_const (by fun_prop)
lemma measSet_lt (s : ℝ) : MeasurableSet {z : X3 | z.1 < s} := measurableSet_lt (by fun_prop) measurable_const
lemma measSet_le (s : ℝ) : MeasurableSet {z : X3 | z.1 ≤ s} := measurableSet_le (by fun_prop) measurable_const

lemma int_restrict {A : Set X3} (hA : MeasurableSet A) (h : Nice N) {f : X3 → ℝ≥0∞} (hf : ∀ z ∉ A, f z = 0) :
    ∫⁻ z, f z ∂Kk (N.restrict A) = ∫⁻ z, f z ∂Kk N := by
  rw [Kk_eq h, Kk_eq (h.restrict A)]
  exact setLIntegral_eq_of_support_subset fun z hz => by_contra fun hn => hz (hf z hn)

lemma tB_gt (h : Nice N) : tB s (N.restrict {z | s < z.1}) t = tB s N t :=
  congrArg _ (int_restrict (measSet_gt s) h fun _ hz => ite_eq_right fun h' => hz h'.1)
lemma tB_lt (h : Nice N) : tB s (N.restrict {z | z.1 < t}) t = tB s N t :=
  congrArg _ (int_restrict (measSet_lt t) h fun _ hz => ite_eq_right fun h' => hz h'.2)
lemma wo_lt (h : Nice N) : wo s t (N.restrict {z | z.1 < t}) = wo s t N :=
  congrArg nexp (int_restrict (measSet_lt t) h fun _ hz => ite_eq_right fun h' => hz h'.2)
lemma Gg_gt (h : Nice N) : Gg φ c s u (N.restrict {z | s < z.1}) = Gg φ c s u N := by
  unfold Gg wB JB
  rw [int_restrict (measSet_gt s) h fun _ hz => ite_eq_right fun h' => hz h'.1,
    int_restrict (measSet_gt s) h fun _ hz => ite_eq_right fun h' => hz h'.1]
  simp only [tB_gt h]

/-- Shift of the labels. -/
def sL (s : ℝ) (z : X3) : X3 := (z.1 - s, z.2)
lemma meas_sL (s : ℝ) : Measurable (sL s) := by unfold sL; fun_prop

lemma Gg_shift (hφ : Measurable φ) (h : Nice N) (h' : Nice (N.map (sL s))) : Gg φ c 0 (u - s) (N.map (sL s)) = Gg φ c s u N := by
  have e1 : ∀ t, tB 0 (N.map (sL s)) (t - s) = tB s N t := fun t => by
    unfold tB
    have mo : MeasurableSet {z : X3 | 0 < z.1 ∧ z.1 < t - s} := (measSet_gt 0).inter (measSet_lt _)
    rw [Kk_eq h, Kk_eq h', lintegral_map (.ite mo (by fun_prop) measurable_const) (meas_sL s)]
    simp only [sL, sub_pos, sub_lt_sub_iff_right]
  have mc : MeasurableSet {z : X3 | 0 < z.1 ∧ z.1 ≤ u - s} := (measSet_gt 0).inter (measSet_le _)
  unfold Gg wB JB
  have m0 : Measurable fun z : X3 => tB 0 (N.map (sL s)) z.1 := meas_tB measurable_const measurable_const (by fun_prop)
  have m1 : Measurable fun z : X3 => φ (c + tB 0 (N.map (sL s)) z.1, z.2) := hφ.comp ((measurable_const.add m0).prodMk (by fun_prop))
  rw [Kk_eq h, Kk_eq h', lintegral_map (.ite mc mlz measurable_const) (meas_sL s), lintegral_map (.ite mc m1 measurable_const) (meas_sL s)]
  have e2 : ∀ z : X3, tB 0 (N.map (sL s)) (sL s z).1 = tB s N z.1 := fun z => e1 z.1
  simp only [e2]
  simp only [sL, sub_pos, sub_le_sub_iff_right]

end CriticalFK.P456
