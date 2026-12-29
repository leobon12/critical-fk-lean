import CriticalFK.P653PlanDefs
import CriticalFK.P908Read
import CriticalFK.P910Regular
import CriticalFK.P660Rays
import CriticalFK.P485Power

/-! P1274: masses and windows of the nodes of a fan as measurable functions of the paths above the node, and the
two pointwise facts about one generation: the sum over the ranks is the sum over the jumps; an escaping jump has a whole rim. -/
noncomputable section
open Set Filter MeasureTheory
open scoped ENNReal NNReal Classical
namespace CriticalFK.P1274
open S07 S48 P653
open CriticalFK.P485 (wt measurable_wt)
open CriticalFK.P908 (rankM rimM Coord toCoord Plain)

abbrev Paths := List ℕ → CornerPath

/-- The weight of the negative steps `b` below `a`. -/
def wgt (p : ℝ) (q : Paths) : List ℕ → List ℕ → ℝ≥0∞
  | _, [] => 1
  | a, i :: b => wt p (rankM (q a) i) (q a) * wgt p q (a ++ [i]) b

theorem wgt_snoc (p : ℝ) (q : Paths) (i : ℕ) : ∀ b a : List ℕ,
    wgt p q a (b ++ [i]) = wgt p q a b * wt p (rankM (q (a ++ b)) i) (q (a ++ b))
  | [], a => by simp [wgt]
  | j :: b, a => by
    have h := wgt_snoc p q i b (a ++ [j])
    simp only [List.cons_append, wgt, h, List.append_assoc, List.nil_append, mul_assoc]

theorem measurable_wgt (p : ℝ) : ∀ b a : List ℕ, Measurable fun q : Paths => wgt p q a b
  | [], _ => measurable_const
  | i :: b, a => by
    have h : Measurable fun q : Paths => wt p (rankM (q a) i) (q a) :=
      P564.measurable_varying (f := fun (q : Paths) n => wt p n (q a))
        (fun n => (measurable_wt p n).comp (measurable_pi_apply a)) ((P908.measurable_rankM i).comp (measurable_pi_apply a))
    exact h.mul (measurable_wgt p b (a ++ [i]))

theorem wgt_congr (p : ℝ) {q q' : Paths} : ∀ b a : List ℕ, (∀ c, c <+: b → c ≠ b → q (a ++ c) = q' (a ++ c)) →
    wgt p q a b = wgt p q' a b
  | [], _, _ => rfl
  | i :: b, a, h => by
    have h0 : q a = q' a := by simpa using h [] List.nil_prefix (by simp)
    unfold wgt
    rw [h0, wgt_congr p b (a ++ [i]) fun c hc hc' => by simpa using h (i :: c) (by simpa using hc) (by simpa using hc')]

/-- The window of `u` for the start rim `c`. -/
def win (c : Coord) (u : List ℕ) (q : Paths) : Window :=
  (((rimM q [] c u).2.1 - (rimM q [] c u).2.2.2.1) * (rimM q [] c u).2.2.2.2,
    ((rimM q [] c u).2.2.1 - (rimM q [] c u).2.2.2.1) * (rimM q [] c u).2.2.2.2)

theorem measurable_win (c : Coord) (u : List ℕ) : Measurable (win c u) := by
  have h : Measurable fun q : Paths => rimM q [] c u := (P908.measurable_rimM u []).comp (measurable_const.prodMk measurable_id)
  unfold win
  fun_prop

theorem win_congr (c : Coord) {u : List ℕ} {q q' : Paths} (h : ∀ d, d <+: u → d ≠ u → q d = q' d) : win c u q = win c u q' := by
  unfold win
  rw [P908.rimM_congr u [] c fun d hd hd' => by simpa using h d hd hd']

theorem measurableSet_escapes (n : ℕ) : MeasurableSet {x : Window × CornerPath | Escapes x.1 x.2 n} := by
  have hj : Measurable fun x : Window × CornerPath => P660.jumpAt x.2 n := (P660.measurable_jumpAt n).comp measurable_snd
  have hh : Measurable fun x : Window × CornerPath => sideJump x.2 (P660.jumpAt x.2 n).2 (P660.jumpAt x.2 n).1 :=
    (P660.measurable_height n).comp measurable_snd
  have h0 : Measurable fun x : Window × CornerPath => sidePath x.2 .left 0 := (P142.measurable_side .left 0).comp measurable_snd
  have h1 (a : Side) : Measurable fun x : Window × CornerPath => sidePath x.2 a (P660.jumpAt x.2 n).1 :=
    (P142.measurable_side_joint a).comp (measurable_snd.prodMk hj.fst)
  have e : {x : Window × CornerPath | Escapes x.1 x.2 n} =
      {x | (jumpEnumeration x.2 n).isSome} ∩ ({x | sideJump x.2 (P660.jumpAt x.2 n).2 (P660.jumpAt x.2 n).1 < 0} ∩
        (({x | (P660.jumpAt x.2 n).2 = .left} ∩ {x | sidePath x.2 .left 0 - sidePath x.2 .left (P660.jumpAt x.2 n).1 ≤ x.1.1}) ∪
        ({x | (P660.jumpAt x.2 n).2 = .right} ∩ {x | x.1.2 ≤ sidePath x.2 .left 0 + sidePath x.2 .right (P660.jumpAt x.2 n).1}))) := by
    ext ⟨w, v⟩
    simp only [mem_ofPred_eq, mem_inter_iff, mem_union, Escapes, P660.jumpAt]
    cases h : jumpEnumeration v n with
    | none => simp
    | some j => obtain ⟨t, s⟩ := j; cases s <;> simp
  rw [e]
  exact (measurable_snd (P908.measurableSet_some n)).inter ((measurableSet_lt hh measurable_const).inter
    (((hj.snd (measurableSet_singleton _)).inter (measurableSet_le (h0.sub (h1 _)) measurable_fst.fst)).union
      ((hj.snd (measurableSet_singleton _)).inter (measurableSet_le measurable_fst.snd (h0.add (h1 _))))))

theorem measurable_escapePower (p : ℝ) : Measurable fun x : Window × CornerPath => escapePower p x.1 x.2 :=
  Measurable.tsum fun n => Measurable.ite (measurableSet_escapes n)
    (((P156.measurable_jumpSize n).comp measurable_snd).pow_const p).ennreal_ofReal measurable_const

/-! ### Reading one sample -/

/-- A path on which all the readings are right. -/
def Nice (v : CornerPath) : Prop := Plain v ∧ v.1 < ⊤

variable {Ω Z : Type} [MeasurableSpace Ω] [MeasurableSpace Z] {T : TreeSpace Ω}

theorem nice_ae {Φ : FanSpace T Z} (h : IsFan Φ) : ∀ᵐ z ∂Φ.law, ∀ a, Nice (Φ.path z a) := by
  filter_upwards [P660.fan_good h, P908.paths_ae h] with z h1 h2 a
  exact ⟨h2 a, (h1 a).1.2.2.1.1.2.1⟩

theorem jumpSize_nonneg (v : CornerPath) (n : ℕ) : 0 ≤ jumpSize v n := by
  by_cases h : (jumpEnumeration v n).isSome
  · exact (P660.jump_pos h).le
  · exact (P660.jump_zero h).ge

theorem size_nonneg (Φ : FanSpace T Z) (z : Z) : ∀ b a : List ℕ, 0 ≤ Φ.sizeFrom z a b
  | [], _ => zero_le_one
  | _ :: b, _ => mul_nonneg (jumpSize_nonneg _ _) (size_nonneg Φ z b _)

theorem not_positive_wt {p : ℝ} (hp : 0 < p) (v : CornerPath) (n : ℕ) :
    wt p n v = if positiveJump v n then 0 else ENNReal.ofReal (jumpSize v n ^ p) := by
  unfold wt
  by_cases h : (jumpEnumeration v n).isSome
  · obtain ⟨j, hj⟩ := Option.isSome_iff_exists.1 h
    have h0 : sideJump v j.2 j.1 ≠ 0 := (((P142.isJumpEnumeration.2 v).1 j).2 ⟨_, hj⟩).2.2
    have h1 : positiveJump v n ↔ 0 < sideJump v j.2 j.1 := by simp [positiveJump, hj]
    have h2 : negativeJump v n ↔ sideJump v j.2 j.1 < 0 := by simp [negativeJump, hj]
    rcases lt_or_gt_of_ne h0 with h3 | h3
    · rw [ite_eq_left (h2.2 h3), ite_eq_right fun h => h3.not_gt (h1.1 h)]
    · rw [ite_eq_right fun h => h3.not_gt (h2.1 h), ite_eq_left (h1.2 h3)]
  · rw [P660.jump_zero h, Real.zero_rpow hp.ne']
    simp

theorem negative_cons (Φ : FanSpace T Z) (z : Z) (a b : List ℕ) (i : ℕ) : Negative Φ z a (i :: b) ↔
    ¬ positiveJump (Φ.path z a) (bySize (Φ.path z a) i) ∧ Negative Φ z (a ++ [i]) b := by
  have h0 : Φ.positive z (a ++ [i]) = false ↔ ¬ positiveJump (Φ.path z a) (bySize (Φ.path z a) i) := by
    simp [FanSpace.positive]
  rw [← h0]
  constructor
  · intro h
    refine ⟨h [i] (by simp) (by simp), fun c hc hb => ?_⟩
    simpa using h (i :: c) (by simp) (by simpa using hb)
  · rintro ⟨h1, h2⟩ c hc hb
    cases c with
    | nil => exact absurd rfl hc
    | cons j c =>
      obtain ⟨rfl, hb'⟩ := List.cons_prefix_cons.1 hb
      by_cases h : c = []
      · subst h; exact h1
      · simpa using h2 c h hb'

theorem mass_eq {p : ℝ} (hp : 0 < p) (Φ : FanSpace T Z) {z : Z} (hz : ∀ a, Nice (Φ.path z a)) : ∀ b a : List ℕ,
    mass p Φ a b z = wgt p (Φ.path z) a b
  | [], a => by
    have h : Negative Φ z a [] := fun c hc hb => absurd (List.prefix_nil.1 hb) hc
    simp [mass, h, FanSpace.sizeFrom, wgt]
  | i :: b, a => by
    unfold wgt
    rw [← mass_eq hp Φ hz b (a ++ [i]), ← P908.bySize_eq (hz a).1.2, not_positive_wt hp]
    unfold mass
    simp only [negative_cons, FanSpace.sizeFrom]
    by_cases h1 : positiveJump (Φ.path z a) (bySize (Φ.path z a) i)
    · simp [h1]
    · by_cases h2 : Negative Φ z (a ++ [i]) b
      · simp only [h1, h2, not_false_eq_true, and_self, ite_true, ite_false]
        rw [Real.mul_rpow (jumpSize_nonneg _ _) (size_nonneg _ _ _ _),
          ENNReal.ofReal_mul (Real.rpow_nonneg (jumpSize_nonneg _ _) _)]
      · simp [h2]

theorem window_eq (Φ : FanSpace T Z) {z : Z} (hz : ∀ a, Nice (Φ.path z a)) (u : List ℕ) :
    ownWindow Φ z u = win (toCoord (startRim Φ.start)) u (Φ.path z) := by
  unfold win
  rw [P908.rimM_eq (fun a => (hz a).1) u [] (startRim Φ.start)]
  rfl

/-- Every jump is read at exactly one rank. -/
theorem sum_ranks {v : CornerPath} (hv : Nice v) {F : ℕ → ℝ≥0∞} (hF : ∀ n, ¬ (jumpEnumeration v n).isSome → F n = 0) :
    ∑' i, F (rankM v i) = ∑' n, F n := by
  have h := P910.bySize_spec hv.2 hv.1.2
  simp_rw [← P908.bySize_eq hv.1.2]
  refine h.1.tsum_eq fun n hn => ?_
  exact h.2.2 n (by by_contra h'; exact hn (hF n h'))

theorem wt_zero {p : ℝ} {v : CornerPath} {n : ℕ} (h : ¬ (jumpEnumeration v n).isSome) : wt p n v = 0 := by
  refine ite_eq_right ?_
  rintro ⟨j, hj, -⟩
  exact h (by simp [hj])

theorem sum_offspring (p : ℝ) {v : CornerPath} (hv : Nice v) : ∑' i, wt p (rankM v i) v = offspringPower false p v := by
  rw [sum_ranks hv (F := fun n => wt p n v) fun n hn => wt_zero hn]
  refine tsum_congr fun n => ?_
  simp only [wt, Bool.false_eq_true, ite_false]
  rfl

theorem rate_nonneg : ∀ (q : Paths) (u b : List ℕ) (R : Rim), 0 ≤ R.rate → 0 ≤ (rimFrom q b R u).rate
  | _, [], _, _, h => h
  | q, i :: u, b, R, h => by
    refine rate_nonneg q u _ _ ?_
    unfold Rim.child
    split
    · exact zero_le_one
    · split_ifs
      · exact zero_le_one
      · unfold Rim.pass
        simp only []
        split_ifs
        · exact div_nonneg h (abs_nonneg _)
        · exact zero_le_one

theorem rate_pos (Φ : FanSpace T Z) {z : Z} {u : List ℕ} (h : ValidWindow (ownWindow Φ z u)) : 0 < (Φ.rim z u).rate := by
  have h0 : 0 ≤ (startRim Φ.start).rate := by
    cases Φ.start <;> exact zero_le_one
  refine lt_of_le_of_ne (rate_nonneg _ u [] _ h0) fun he => ?_
  have h1 := h.2.1
  simp only [ownWindow, Rim.own] at h1
  rw [show (Φ.rim z u).rate = 0 from he.symm] at h1
  simp at h1

/-- An escaping jump gives a child with the whole window. -/
theorem escape_window (Φ : FanSpace T Z) {z : Z} {u : List ℕ} (h : ValidWindow (ownWindow Φ z u)) {i : ℕ}
    (he : Escapes (ownWindow Φ z u) (Φ.path z u) (bySize (Φ.path z u) i)) : ownWindow Φ z (u ++ [i]) = (0, 1) := by
  have hr := rate_pos Φ h
  have hw : Φ.rim z (u ++ [i]) = Rim.whole (u ++ [i]) := by
    rw [P660.rim_snoc]
    unfold Rim.child
    unfold Escapes at he
    cases hj : jumpEnumeration (Φ.path z u) (bySize (Φ.path z u) i) with
    | none => rfl
    | some j =>
      obtain ⟨t, s⟩ := j
      simp only [hj] at he ⊢
      rw [ite_eq_right he.1.not_gt]
      cases s
      · exact pass_left_fresh hr _ _ _ he.2
      · exact pass_right_fresh hr _ _ _ he.2
  simp [ownWindow, hw, Rim.whole, Rim.own]

theorem escape_le (p : ℝ) (Φ : FanSpace T Z) {z : Z} (hz : ∀ a, Nice (Φ.path z a)) {u : List ℕ}
    (h : ValidWindow (ownWindow Φ z u)) : escapePower p (ownWindow Φ z u) (Φ.path z u) ≤
      ∑' i, wt p (rankM (Φ.path z u) i) (Φ.path z u) * if ownWindow Φ z (u ++ [i]) = (0, 1) then 1 else 0 := by
  unfold escapePower
  have h0 : ∀ n, ¬ (jumpEnumeration (Φ.path z u) n).isSome → ¬ Escapes (ownWindow Φ z u) (Φ.path z u) n := by
    intro n hn he
    rw [Option.not_isSome_iff_eq_none] at hn
    simp [Escapes, hn] at he
  rw [← sum_ranks (hz u) fun n hn => ite_eq_right (h0 n hn)]
  refine ENNReal.tsum_le_tsum fun i => ?_
  split_ifs with h1 h2 h2
  · rw [mul_one]
    refine le_of_eq (ite_eq_left ?_).symm
    unfold Escapes at h1
    cases hj : jumpEnumeration (Φ.path z u) (rankM (Φ.path z u) i) with
    | none => simp [hj] at h1
    | some j => simp only [hj] at h1; exact ⟨j, hj, h1.1⟩
  · rw [← P908.bySize_eq (hz u).1.2] at h1
    exact absurd (escape_window Φ h h1) h2
  · exact zero_le
  · exact zero_le

end CriticalFK.P1274
#print axioms CriticalFK.P1274.escape_le
#print axioms CriticalFK.P1274.mass_eq
