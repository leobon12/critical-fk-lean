import CriticalFK.P456Ker

/-! # P456. Removal of the first bead of a chain, for one list; the effect of one more point -/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped ENNReal NNReal Classical

namespace CriticalFK.P456
open MoT (pointMeasure)
open MoT.POIA (nexp nexp_add nexp_le_one nexp_zero measurable_nexp)

/-- Good lists: different labels, positive numbers, finite sums. -/
structure Gl (r : ℕ → Option X3) : Prop where
  nice : Nice (pointMeasure r)
  inj : ∀ m n z z', r m = some z → r n = some z' → z.1 = z'.1 → m = n
  pos : ∀ n z, r n = some z → 0 < z.1 ∧ 0 < z.2.1 ∧ 0 < z.2.2
  fin : ∀ u, ∫⁻ z, (if 0 < z.1 ∧ z.1 ≤ u then lin z.2 else 0) ∂pointMeasure r < ⊤

lemma sum_opt (r : ℕ → Option X3) (f : X3 → ℝ≥0∞) : ∑' n, (r n).elim 0 f = ∑' i : {n // (r n).isSome}, f ((r i).get i.2) := by
  have h1 : ∑' i : {n | (r n).isSome}, (r i).elim 0 f = ∑' n, (r n).elim 0 f :=
    tsum_subtype_eq_of_support_subset (f := fun n => (r n).elim 0 f) fun n hn => by
      rw [Function.mem_support] at hn
      change (r n).isSome = true
      cases h : r n with
      | none => rw [h] at hn; exact absurd rfl hn
      | some z => rfl
  rw [← h1]
  refine tsum_congr fun i => ?_
  obtain ⟨z, hz⟩ := Option.isSome_iff_exists.1 i.2
  simp only [hz, Option.elim_some, Option.get_some]

variable {r : ℕ → Option X3} {φ : X3 → ℝ≥0∞} {c s t u : ℝ} {N : Measure X3}

lemma lint_pm (r : ℕ → Option X3) {f : X3 → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ z, f z ∂pointMeasure r = ∑' i : {n // (r n).isSome}, f ((r i).get i.2) :=
  (MoT.S04J0.lintegral_pointMeasure r hf).trans (sum_opt r f)

lemma measSet_eq (s : ℝ) : MeasurableSet {z : X3 | z.1 = s} := measurableSet_eq_fun (by fun_prop) measurable_const
lemma mO (s t : ℝ) : MeasurableSet {z : X3 | s < z.1 ∧ z.1 < t} := (measSet_gt s).inter (measSet_lt t)
lemma mC (s t : ℝ) : MeasurableSet {z : X3 | s < z.1 ∧ z.1 ≤ t} := (measSet_gt s).inter (measSet_le t)

lemma Gl.atom (h : Gl r) {n : ℕ} {z : X3} (hz : r n = some z) {f : X3 → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ w, (if w.1 = z.1 then f w else 0) ∂pointMeasure r = f z := by
  rw [MoT.S04J0.lintegral_pointMeasure r (.ite (measSet_eq _) hf measurable_const), tsum_eq_single n]
  · rw [hz]; exact ite_eq_left rfl
  · intro m hm
    cases hm' : r m with
    | none => rfl
    | some w => exact ite_eq_right fun he => hm (h.inj m n w z hm' hz he)

lemma Gl.trunk_fin (h : Gl r) (s t : ℝ) (hs : 0 ≤ s) : ∫⁻ z, (if s < z.1 ∧ z.1 < t then ENNReal.ofReal z.2.2 else 0) ∂pointMeasure r ≠ ⊤ := by
  refine ne_top_of_le_ne_top (h.fin t).ne ?_
  rw [lint_pm r (.ite (mO s t) (by fun_prop) measurable_const), lint_pm r (.ite (mC 0 t) mlz measurable_const)]
  refine ENNReal.tsum_le_tsum fun i => ?_
  obtain ⟨z, hz⟩ := Option.isSome_iff_exists.1 i.2
  have hg : (r i).get i.2 = z := by simp only [hz, Option.get_some]
  rw [hg]
  split_ifs with h1 h2
  · exact ENNReal.ofReal_le_ofReal (le_add_of_nonneg_left (h.pos i z hz).2.1.le)
  · exact absurd ⟨hs.trans_lt h1.1, h1.2.le⟩ h2
  · exact zero_le
  · exact zero_le

/-- The trunk length is additive at a point. -/
lemma Gl.tB_add (h : Gl r) {n : ℕ} {z : X3} (hz : r n = some z) (ht : z.1 < t) :
    tB 0 (pointMeasure r) t = tB 0 (pointMeasure r) z.1 + z.2.2 + tB z.1 (pointMeasure r) t := by
  have hp := h.pos n z hz
  have mt : Measurable fun w : X3 => ENNReal.ofReal w.2.2 := by fun_prop
  have m1 : Measurable fun w : X3 => if 0 < w.1 ∧ w.1 < z.1 then ENNReal.ofReal w.2.2 else 0 := .ite (mO _ _) mt measurable_const
  have m2 : Measurable fun w : X3 => if w.1 = z.1 then ENNReal.ofReal w.2.2 else 0 := .ite (measSet_eq _) mt measurable_const
  have e : ∀ w : X3, (if 0 < w.1 ∧ w.1 < t then ENNReal.ofReal w.2.2 else 0) = (if 0 < w.1 ∧ w.1 < z.1 then ENNReal.ofReal w.2.2 else 0) +
      ((if w.1 = z.1 then ENNReal.ofReal w.2.2 else 0) + if z.1 < w.1 ∧ w.1 < t then ENNReal.ofReal w.2.2 else 0) := by
    intro w
    rcases lt_trichotomy w.1 z.1 with hl | hl | hl
    · have a1 : ¬ w.1 = z.1 := hl.ne
      have a2 : ¬ z.1 < w.1 := hl.not_gt
      have a3 : w.1 < t := hl.trans ht
      simp [a1, a2, a3, hl]
    · simp [hl, hp.1, ht]
    · have a1 : ¬ w.1 = z.1 := hl.ne'
      have a2 : ¬ w.1 < z.1 := hl.not_gt
      have a3 : 0 < w.1 := hp.1.trans hl
      simp [a1, a2, a3, hl]
  have f1 := h.trunk_fin 0 z.1 le_rfl
  have f3 := h.trunk_fin z.1 t hp.1.le
  unfold tB
  rw [Kk_eq h.nice]
  simp only [e]
  rw [lintegral_add_left m1, lintegral_add_left m2, h.atom hz mt, ENNReal.toReal_add f1 (ENNReal.add_ne_top.2 ⟨ENNReal.ofReal_ne_top, f3⟩),
    ENNReal.toReal_add ENNReal.ofReal_ne_top f3, ENNReal.toReal_ofReal hp.2.2.le, add_assoc]

lemma meas_Fin (hφ : Measurable φ) (u : ℝ) : Measurable fun p : X3 × Measure X3 => if 0 < p.1.1 ∧ p.1.1 ≤ u then
    (1 - nexp (φ (tB 0 p.2 p.1.1, p.1.2))) * nexp (JB φ (tB 0 p.2 p.1.1 + p.1.2.2) p.1.1 u p.2) else 0 := by
  have m1 : Measurable fun p : X3 × Measure X3 => tB 0 p.2 p.1.1 := meas_tB measurable_const measurable_snd (by fun_prop)
  refine .ite ((mC 0 u).preimage measurable_fst) (.mul (measurable_const.sub (measurable_nexp.comp (hφ.comp (m1.prodMk (by fun_prop))))) (measurable_nexp.comp ?_)) measurable_const
  exact meas_JB hφ (m1.add (by fun_prop)) (by fun_prop) measurable_const measurable_snd

/-- **Removal of the first bead** for one list. -/
theorem Gl.remove (h : Gl r) (hφ : Measurable φ) {δ : ℝ} (hδ : 0 < δ) (h0 : ∀ z : X3, z.2.2 ≤ δ → φ z = 0) (u : ℝ) :
    nexp (JB φ 0 0 u (pointMeasure r)) + ∫⁻ z, (if 0 < z.1 ∧ z.1 ≤ u then (1 - nexp (φ (tB 0 (pointMeasure r) z.1, z.2))) *
      nexp (JB φ (tB 0 (pointMeasure r) z.1 + z.2.2) z.1 u (pointMeasure r)) else 0) ∂pointMeasure r = 1 := by
  set N := pointMeasure r with hN
  let ι := {n // (r n).isSome}
  let g : ι → X3 := fun i => (r i).get i.2
  have hg : ∀ i : ι, r i = some (g i) := fun i => (Option.some_get i.2).symm
  let v : ι → ℝ := fun i => (g i).1
  have hv : Function.Injective v := fun i j hij => Subtype.ext (h.inj _ _ _ _ (hg i) (hg j) hij)
  let a : ι → ℝ≥0∞ := fun i => if 0 < (g i).1 ∧ (g i).1 ≤ u then φ (tB 0 N (g i).1, (g i).2) else 0
  have hf : {i | a i ≠ 0}.Finite := by
    have h1 : ∑' i : ι, (if 0 < (g i).1 ∧ (g i).1 < u + 1 then ENNReal.ofReal (g i).2.2 else 0) ≠ ⊤ := by
      have := h.trunk_fin 0 (u + 1) le_rfl
      rwa [lint_pm r (.ite (mO _ _) (by fun_prop) measurable_const)] at this
    refine (ENNReal.finite_const_le_of_tsum_ne_top h1 (ENNReal.ofReal_pos.2 hδ).ne').subset fun i hi => ?_
    have hi : a i ≠ 0 := hi
    simp only [a, ne_eq, ite_eq_right_iff, not_forall] at hi
    obtain ⟨hr, hne⟩ := hi
    change _ ≤ if 0 < (g i).1 ∧ (g i).1 < u + 1 then ENNReal.ofReal (g i).2.2 else 0
    rw [ite_eq_left ⟨hr.1, by linarith [hr.2]⟩]
    exact ENNReal.ofReal_le_ofReal (not_le.1 fun hle => hne (h0 _ hle)).le
  have mt : Measurable fun z : X3 => tB 0 N z.1 := meas_tB measurable_const measurable_const (by fun_prop)
  have mt' : ∀ s, Measurable fun z : X3 => tB s N z.1 := fun s => meas_tB measurable_const measurable_const (by fun_prop)
  have mJ : ∀ c s, Measurable fun z : X3 => if s < z.1 ∧ z.1 ≤ u then φ (c + tB s N z.1, z.2) else 0 := fun c s =>
    .ite (mC _ _) (hφ.comp ((measurable_const.add (mt' s)).prodMk (by fun_prop))) measurable_const
  have e1 : JB φ 0 0 u N = ∑' i, a i := by
    unfold JB
    rw [Kk_eq h.nice, hN, lint_pm r (mJ 0 0)]
    simp only [zero_add]
    rfl
  have mF : Measurable fun z : X3 => if 0 < z.1 ∧ z.1 ≤ u then (1 - nexp (φ (tB 0 N z.1, z.2))) * nexp (JB φ (tB 0 N z.1 + z.2.2) z.1 u N) else 0 :=
    (meas_Fin hφ u).comp (measurable_id.prodMk measurable_const)
  rw [e1]
  conv_lhs => rw [hN]
  rw [lint_pm r mF]
  refine Eq.trans ?_ (sum_ord v hv a hf)
  congr 1
  refine tsum_congr fun i => ?_
  change (if 0 < (g i).1 ∧ (g i).1 ≤ u then _ else 0) = _
  by_cases hi : 0 < (g i).1 ∧ (g i).1 ≤ u
  · have ea : a i = φ (tB 0 N (g i).1, (g i).2) := ite_eq_left hi
    rw [ite_eq_left hi, ea]
    congr 2
    unfold JB
    rw [Kk_eq h.nice, lint_pm r (mJ _ _)]
    refine tsum_congr fun j => ?_
    change (if (g i).1 < (g j).1 ∧ (g j).1 ≤ u then _ else 0) = if (g i).1 < (g j).1 then a j else 0
    by_cases hij : (g i).1 < (g j).1
    · rw [ite_eq_left hij]
      by_cases hj : (g j).1 ≤ u
      · have : a j = φ (tB 0 N (g j).1, (g j).2) := ite_eq_left ⟨hi.1.trans hij, hj⟩
        rw [ite_eq_left ⟨hij, hj⟩, this, h.tB_add (hg i) hij]
      · have : a j = 0 := ite_eq_right fun h' => hj h'.2
        rw [ite_eq_right fun h' => hj h'.2, this]
    · rw [ite_eq_right hij, ite_eq_right fun h' => hij h'.1]
  · have ea : a i = 0 := ite_eq_right hi
    rw [ite_eq_right hi, ea, nexp_zero, tsub_self, zero_mul]

/-! ## One more point -/

/-- The integrand of Mecke's formula. -/
def Fg (φ : X3 → ℝ≥0∞) (u : ℝ) (z : X3) (N : Measure X3) : ℝ≥0∞ := wB 0 u N * (if 0 < z.1 ∧ z.1 ≤ u then
    (1 - nexp (φ (tB 0 N z.1, z.2))) * nexp (JB φ (tB 0 N z.1 + z.2.2) z.1 u N) else 0)
lemma meas_Fg (hφ : Measurable φ) (u : ℝ) : Measurable (Function.uncurry (Fg φ u)) :=
  (meas_wB measurable_const measurable_const measurable_snd).mul (meas_Fin hφ u)

/-- One bead between two parts. -/
def HH (φ : X3 → ℝ≥0∞) (s u : ℝ) (x : ℝ × ℝ) (N N' : Measure X3) : ℝ≥0∞ :=
  wo 0 s N * (nexp (lin x) * ((1 - nexp (φ (tB 0 N s, x))) * Gg φ (tB 0 N s + x.2) s u N'))

lemma add_int (h : Nice N) (z : X3) (f : X3 → ℝ≥0∞) : ∫⁻ w, f w ∂Kk (N + Measure.dirac z) = ∫⁻ w, f w ∂Kk N + f z := by
  rw [Kk_eq h, Kk_eq (h.add_dirac z), lintegral_add_measure, lintegral_dirac]

lemma wB_split (h : Nice N) (hs : 0 < s) (hu : s ≤ u) (h0 : N {w | w.1 = s} = 0) : wB 0 u N = wo 0 s N * wB s u N := by
  have ha : ∀ᵐ w ∂N, w.1 ≠ s := ae_iff.2 (by simpa only [ne_eq, not_not] using h0)
  have ml : Measurable fun w : X3 => lin w.2 := mlz
  have m1 : Measurable fun w : X3 => if 0 < w.1 ∧ w.1 < s then lin w.2 else 0 := .ite (mO _ _) ml measurable_const
  unfold wB wo
  rw [← nexp_add, Kk_eq h, ← lintegral_add_left m1]
  refine congrArg _ (lintegral_congr_ae (ha.mono fun w hw => ?_))
  dsimp only
  rcases lt_or_gt_of_ne hw with hl | hl
  · have a2 : ¬ s < w.1 := hl.not_gt
    have a3 : w.1 ≤ u := hl.le.trans hu
    simp [a2, a3, hl]
  · have a2 : ¬ w.1 < s := hl.not_gt
    have a3 : 0 < w.1 := hs.trans hl
    simp [a2, a3, hl]

lemma Fg_add (h : Nice N) {x : ℝ × ℝ} (hs : 0 < s) (hu : s ≤ u) (h0 : N {w | w.1 = s} = 0) :
    Fg φ u (s, x) (N + Measure.dirac (s, x)) = HH φ s u x N N := by
  have t1 : tB 0 (N + Measure.dirac (s, x)) s = tB 0 N s := by
    unfold tB; rw [add_int h, ite_eq_right fun h' => lt_irrefl _ h'.2, add_zero]
  have t2 : ∀ t, tB s (N + Measure.dirac (s, x)) t = tB s N t := fun t => by
    unfold tB; rw [add_int h, ite_eq_right fun h' => lt_irrefl _ h'.1, add_zero]
  have j1 : ∀ c, JB φ c s u (N + Measure.dirac (s, x)) = JB φ c s u N := fun c => by
    unfold JB; rw [add_int h, ite_eq_right fun h' => lt_irrefl _ h'.1, add_zero]; simp only [t2]
  have w1 : wB 0 u (N + Measure.dirac (s, x)) = wB 0 u N * nexp (lin x) := by
    unfold wB; rw [add_int h, ite_eq_left ⟨hs, hu⟩, nexp_add]
  unfold Fg HH Gg
  dsimp only
  rw [ite_eq_left ⟨hs, hu⟩, t1, j1, w1, wB_split h hs hu h0]
  ring

lemma Fg_out {x : ℝ × ℝ} (hu : u < s) : Fg φ u (s, x) N = 0 := by
  unfold Fg; rw [ite_eq_right fun h' => absurd h'.2 (not_le.2 hu), mul_zero]

end CriticalFK.P456
