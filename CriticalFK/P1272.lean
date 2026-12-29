import CriticalFK.P1272Resample
import CriticalFK.P653Plan

/-! P1272: given the paths above it, the target at an address of a fan is uniform in the window which is left (Gap 4 of P653).
The samples are cut by the places `(list, index)` of all targets on the ray. The last place is unread before, so it may be drawn again;
both sides of the claim then have the same integral over the new number. No series is summed. -/
noncomputable section
open Set Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Classical
namespace CriticalFK.P1272
open S48 S07 P660 P908 P653

/-! The window of a rim. -/

theorem child_or (R : Rim) (v : CornerPath) (i : ℕ) (b : List ℕ) :
    R.child v i b = Rim.whole b ∨ ((R.child v i b).birth = R.birth ∧ R.lo ≤ (R.child v i b).lo ∧
      (R.child v i b).lo < (R.child v i b).hi ∧ (R.child v i b).hi ≤ R.hi) := by
  unfold Rim.child
  split
  · exact Or.inl rfl
  · split_ifs
    · exact Or.inl rfl
    · unfold Rim.pass
      dsimp only
      split_ifs with h
      · exact Or.inr ⟨rfl, le_max_left _ _, h, min_le_left _ _⟩
      · exact Or.inl rfl

def Inside (R : Rim) : Prop := 0 ≤ R.lo ∧ R.lo < R.hi ∧ R.hi ≤ 1

theorem inside_whole (b : List ℕ) : Inside (Rim.whole b) := ⟨le_rfl, zero_lt_one, le_rfl⟩

theorem inside_from (v : List ℕ → CornerPath) : ∀ (a b : List ℕ) (R : Rim), Inside R → Inside (rimFrom v b R a)
  | [], _, _, h => h
  | i :: a, b, R, h => by
    unfold rimFrom
    refine inside_from v a _ _ ?_
    rcases child_or R (v b) i (b ++ [i]) with h1 | ⟨-, h1, h2, h3⟩
    · rw [h1]; exact inside_whole _
    · exact ⟨h.1.trans h1, h2, h3.trans h.2.2⟩

variable {Ω Z : Type} [MeasurableSpace Ω] [MeasurableSpace Z] {T : TreeSpace Ω}

theorem inside_rim {Φ : FanSpace T Z} (h : IsFan Φ) (z : Z) (a : List ℕ) : Inside (Φ.rim z a) := by
  refine inside_from _ _ _ _ ?_
  cases hs : Φ.start with
  | none => exact inside_whole _
  | some w => exact h.2.2.1 w hs

theorem birth_len (Φ : FanSpace T Z) (z : Z) (a : List ℕ) : ∀ d ≤ a.length, (Φ.rim z (a.take d)).birth.length ≤ d := by
  intro d
  induction d with
  | zero =>
    intro _
    change (startRim Φ.start).birth.length ≤ 0
    cases Φ.start <;> simp [startRim, Rim.whole]
  | succ d ih =>
    intro hd
    have ih := ih (by omega)
    rw [take_step (by omega), rim_snoc]
    rcases child_or (Φ.rim z (a.take d)) (Φ.path z (a.take d)) (a.getD d 0) (a.take d ++ [a.getD d 0]) with h | ⟨h, -⟩
    · rw [h]
      change (a.take d ++ [a.getD d 0]).length ≤ d + 1
      rw [List.length_append, List.length_take]; simp
    · rw [h]; omega

/-- With the same list, a later window lies in an earlier one. -/
theorem nested (Φ : FanSpace T Z) (z : Z) (a : List ℕ) {j : ℕ} : ∀ d ≤ a.length, j ≤ d →
    (Φ.rim z (a.take j)).birth = (Φ.rim z (a.take d)).birth →
    Ioo (Φ.rim z (a.take d)).lo (Φ.rim z (a.take d)).hi ⊆ Ioo (Φ.rim z (a.take j)).lo (Φ.rim z (a.take j)).hi := by
  intro d
  induction d with
  | zero => intro _ hj _; rw [Nat.le_zero.1 hj]
  | succ d ih =>
    intro hd hj hb
    rcases hj.lt_or_eq with hj | rfl
    · have hj' : j ≤ d := by omega
      have h0 := birth_len Φ z a j (by omega)
      rw [take_step (show d < a.length by omega), rim_snoc] at hb ⊢
      rcases child_or (Φ.rim z (a.take d)) (Φ.path z (a.take d)) (a.getD d 0) (a.take d ++ [a.getD d 0]) with h | ⟨h, h1, -, h2⟩
      · rw [hb, h] at h0
        have : (a.take d ++ [a.getD d 0]).length ≤ j := h0
        rw [List.length_append, List.length_take] at this
        simp only [List.length_singleton] at this
        omega
      · exact (Ioo_subset_Ioo h1 h2).trans (ih (by omega) hj' (hb.trans h))
    · exact subset_rfl

/-! The uniform law of a window. -/

theorem own_lt {R : Rim} (h : 0 < R.rate) {p q : ℝ} : R.own p < R.own q ↔ p < q := own_mono h

theorem vol_own {R : Rim} (hR : Inside R) :
    volume (Ioo (R.own R.lo) (R.own R.hi)) = volume (Ioo R.lo R.hi) * ENNReal.ofReal R.rate := by
  rw [Real.volume_Ioo, Real.volume_Ioo, ← ENNReal.ofReal_mul (by linarith [hR.2.1])]
  congr 1; unfold Rim.own; ring

theorem seed_window {R : Rim} (hR : Inside R) (G : ℝ → ℝ≥0∞) :
    ∫⁻ t, (if t ∈ Ioo R.lo R.hi then G t else 0) ∂I01.seedLaw = ∫⁻ t in Ioo R.lo R.hi, G t := by
  have e : (fun t => if t ∈ Ioo R.lo R.hi then G t else 0) = (Ioo R.lo R.hi).indicator G := by
    funext t; simp [indicator]
  rw [e, lintegral_indicator measurableSet_Ioo, I01.seedLaw, Measure.restrict_restrict measurableSet_Ioo]
  congr 2
  refine inter_eq_left.2 fun t ht => ?_
  exact ⟨(hR.1.trans_lt ht.1).le, ht.2.trans_le hR.2.2⟩

theorem window_lint {R : Rim} (h : 0 < R.rate) (hR : Inside R) {F : ℝ → ℝ≥0∞} (hF : Measurable F) :
    ∫⁻ t, (if t ∈ Ioo R.lo R.hi then F (R.own t) else 0) ∂I01.seedLaw =
      volume (Ioo R.lo R.hi) * ∫⁻ θ, F θ ∂windowLaw (R.own R.lo, R.own R.hi) := by
  rw [seed_window hR]
  let G : ℝ → ℝ≥0∞ := (Ioo (R.own R.lo) (R.own R.hi)).indicator F
  have hG : Measurable G := hF.indicator measurableSet_Ioo
  have e1 : ∫⁻ t in Ioo R.lo R.hi, F (R.own t) = ∫⁻ t, G (R.own t) := by
    rw [← lintegral_indicator measurableSet_Ioo]
    refine lintegral_congr fun t => ?_
    simp only [G, indicator, mem_Ioo, own_lt h]
  have e2 : ∫⁻ t, G (R.own t) = ENNReal.ofReal R.rate⁻¹ * ∫⁻ θ, G θ := by
    change ∫⁻ t, (fun s => G (s * R.rate)) (t - R.origin) = _
    rw [lintegral_sub_right_eq_self (fun s => G (s * R.rate)) R.origin, ← lintegral_map hG (show Measurable fun s : ℝ => s * R.rate from measurable_id.mul_const R.rate)]
    have := Real.map_volume_mul_right h.ne'
    change ∫⁻ s, G s ∂Measure.map (fun s => s * R.rate) volume = _
    rw [this, lintegral_smul_measure, abs_of_pos (inv_pos.2 h), smul_eq_mul]
  have e3 : ∫⁻ θ, G θ = ∫⁻ θ in Ioo (R.own R.lo) (R.own R.hi), F θ := lintegral_indicator measurableSet_Ioo _
  have hV : volume (Ioo R.lo R.hi) ≠ 0 := by
    rw [Real.volume_Ioo]; exact (ENNReal.ofReal_pos.2 (by linarith [hR.2.1])).ne'
  have hV' : volume (Ioo R.lo R.hi) ≠ ⊤ := by rw [Real.volume_Ioo]; exact ENNReal.ofReal_ne_top
  rw [e1, e2, e3, windowLaw, lintegral_smul_measure, smul_eq_mul, vol_own hR, ← mul_assoc]
  congr 1
  rw [ENNReal.mul_inv (Or.inl hV) (Or.inl hV'), ← mul_assoc, ENNReal.mul_inv_cancel hV hV', one_mul, ENNReal.ofReal_inv_of_pos h]

theorem window_mass {R : Rim} (h : 0 < R.rate) (hR : Inside R) : windowLaw (R.own R.lo, R.own R.hi) univ = 1 := by
  have h1 : volume (Ioo (R.own R.lo) (R.own R.hi)) ≠ 0 := by
    rw [Real.volume_Ioo]; exact (ENNReal.ofReal_pos.2 (by linarith [(own_lt h).2 hR.2.1])).ne'
  have h2 : volume (Ioo (R.own R.lo) (R.own R.hi)) ≠ ⊤ := by rw [Real.volume_Ioo]; exact ENNReal.ofReal_ne_top
  rw [windowLaw, Measure.smul_apply, Measure.restrict_apply_univ, smul_eq_mul]
  exact ENNReal.inv_mul_cancel h1 h2

/-- The own coordinates of a window whose points have own coordinates in `(0,1)`. -/
theorem valid_own {R : Rim} (h : 0 < R.rate) (hR : Inside R) (hi : ∀ u ∈ Ioo R.lo R.hi, R.own u ∈ Ioo (0 : ℝ) 1) :
    ValidWindow (R.own R.lo, R.own R.hi) := by
  have hb : ∀ s, R.own (R.back s) = s := own_back h.ne'
  have hlt := (own_lt h).2 hR.2.1
  have key : ∀ s ∈ Ioo (R.own R.lo) (R.own R.hi), s ∈ Ioo (0 : ℝ) 1 := fun s hs => by
    have := hi (R.back s) ⟨(own_lt h).1 (by rw [hb]; exact hs.1), (own_lt h).1 (by rw [hb]; exact hs.2)⟩
    rwa [hb] at this
  refine ⟨?_, hlt, ?_⟩
  · by_contra! hc
    obtain ⟨s, h1, h2⟩ := exists_between (lt_min hc hlt)
    exact absurd (key s ⟨h1, h2.trans_le (min_le_right _ _)⟩).1 (not_lt.2 (h2.trans_le (min_le_left _ _)).le)
  · by_contra! hc
    obtain ⟨s, h1, h2⟩ := exists_between (max_lt hc hlt)
    exact absurd (key s ⟨(le_max_right _ _).trans_lt h1, h2⟩).2 (not_lt.2 ((le_max_left _ _).trans_lt h1).le)

theorem measurable_window {X : Type} [MeasurableSpace X] {w : X → Window} (hw : Measurable w) {G : X × ℝ → ℝ≥0∞} (hG : Measurable G) :
    Measurable fun x => ∫⁻ θ, G (x, θ) ∂windowLaw (w x) := by
  have e : (fun x => ∫⁻ θ, G (x, θ) ∂windowLaw (w x)) = fun x => (ENNReal.ofReal ((w x).2 - (w x).1))⁻¹ *
      ∫⁻ θ, if (w x).1 < θ ∧ θ < (w x).2 then G (x, θ) else 0 := by
    funext x
    rw [windowLaw, lintegral_smul_measure, smul_eq_mul, Real.volume_Ioo, ← lintegral_indicator measurableSet_Ioo]
    refine congrArg _ (lintegral_congr fun θ => ?_)
    simp [indicator]
  rw [e]
  refine (ENNReal.measurable_ofReal.comp (hw.snd.sub hw.fst)).inv.mul (Measurable.lintegral_prod_right' (f := fun p : X × ℝ =>
    if (w p.1).1 < p.2 ∧ p.2 < (w p.1).2 then G p else 0) ?_)
  exact Measurable.ite ((measurableSet_lt (hw.comp measurable_fst).fst measurable_snd).inter
    (measurableSet_lt measurable_snd (hw.comp measurable_fst).snd)) hG measurable_const

/-! The readouts of the past. -/

def histX (T : TreeSpace Ω) (a : List ℕ) (x : Past Ω) : History a := fun b => T.path (x.1 b.1.length)

theorem measurable_histX (hT : IsDiskTree T) (a : List ℕ) : Measurable (histX T a) :=
  Measurable.of_eval fun b => hT.2.2.1.comp ((measurable_pi_apply b.1.length).comp measurable_fst)

theorem histX_past (Φ : FanSpace T Z) (a : List ℕ) (ω0 : Ω) (z : Z) : histX T a (past Φ a ω0 a.length z) = history Φ a z := by
  funext b
  have := past_node Φ a ω0 a.length z (c := b.1) (by rw [List.take_length]; exact b.2.1) (by rw [List.take_length]; exact b.2.2)
  exact congrArg T.path this

theorem rimX_past {Φ : FanSpace T Z} (a : List ℕ) (ω0 : Ω) {j d : ℕ} (hj : j ≤ d) {z : Z} (hz : ∀ b, Plain (Φ.path z b)) :
    rimX T (start Φ) a j (past Φ a ω0 d z) = toCoord (Φ.rim z (a.take j)) := by
  have h1 : rimX T (start Φ) a j (past Φ a ω0 d z) = rimX T (start Φ) a j (past Φ a ω0 j z) :=
    rimX_congr T _ a fun i hi => by simp [past, hi, hi.trans_le hj]
  rw [h1]
  refine Eq.trans ?_ (rimM_eq (p := Φ.path z) hz (a.take j) [] (startRim Φ.start))
  exact rimM_congr (a.take j) [] _ fun c hc hn => by
    simp only [List.nil_append]
    exact congrArg T.path (past_node Φ a ω0 j z hc hn)

/-- The place of the target at depth `j`. -/
def place (Φ : FanSpace T Z) (a : List ℕ) (z : Z) (j : ℕ) : List ℕ × ℕ := (scriptOf Φ a z j).2.2

theorem hit_iff {Φ : FanSpace T Z} (a : List ℕ) (ω0 : Ω) {j d : ℕ} (hj : j ≤ d) {z : Z} (hz : ∀ b, Plain (Φ.path z b)) (ha : Aims Φ z)
    (q : List ℕ × ℕ) : Hit T (start Φ) a j q (past Φ a ω0 d z) ↔ q = place Φ a z j := by
  obtain ⟨u, ⟨k, hk, hu, hn⟩, -⟩ := ha (a.take j)
  have hs := first_spec (R := Φ.rim z (a.take j)) (m := fun j' => Φ.marks z (Φ.rim z (a.take j)).birth (j' + 1)) ⟨k, by rw [← hk] at hu; exact hu⟩
  have h2 : firstIndex (Φ.rim z (a.take j)) (fun j' => Φ.marks z (Φ.rim z (a.take j)).birth (j' + 1)) = k := by
    rw [← idxM_eq]
    exact idx_of (by rw [← hk] at hu; exact hu) hn
  unfold Hit
  rw [rimX_past a ω0 hj hz]
  change (_ = q.1 ∧ Φ.marks z _ _ ∈ Ioo _ _ ∧ ∀ i < q.2, Φ.marks z _ _ ∉ Ioo _ _) ↔ _
  constructor
  · rintro ⟨h3, h4, h5⟩
    refine Prod.ext h3.symm ?_
    change q.2 = firstIndex _ _
    rw [h2]
    rcases lt_trichotomy q.2 k with h | h | h
    · exact absurd h4 (hn _ h)
    · exact h
    · exact absurd (by rw [← hk] at hu; exact hu) (h5 k h)
  · rintro rfl
    refine ⟨rfl, ?_, ?_⟩
    · change Φ.marks z _ (firstIndex _ _ + 1) ∈ _
      rw [h2]; rw [← hk] at hu; exact hu
    · change ∀ i < firstIndex _ _, _
      rw [h2]; exact hn

/-- The places of the targets on a ray: a finite table. -/
abbrev Table (d : ℕ) := Fin (d + 1) → List ℕ × ℕ
def spread {d : ℕ} (i : Table d) (j : ℕ) : List ℕ × ℕ := if h : j < d + 1 then i ⟨j, h⟩ else ([], 0)

theorem run_iff {Φ : FanSpace T Z} (a : List ℕ) (ω0 : Ω) {d : ℕ} {z : Z} (hz : ∀ b, Plain (Φ.path z b)) (ha : Aims Φ z)
    (i : Table d) : Run T (start Φ) a (spread i) (d + 1) (past Φ a ω0 d z) ↔ i = fun j : Fin (d + 1) => place Φ a z j := by
  constructor
  · intro h; funext j
    have := (hit_iff a ω0 (Nat.lt_succ_iff.1 j.2) hz ha _).1 (h j j.2)
    unfold spread at this
    rwa [dite_eq_left j.2] at this
  · rintro rfl j hj
    refine (hit_iff a ω0 (Nat.lt_succ_iff.1 hj) hz ha _).2 ?_
    simp [spread, hj]

theorem run_succ {c0 : Coord} {a : List ℕ} {l : ℕ → List ℕ × ℕ} {d : ℕ} {x : Past Ω} :
    Run T c0 a l (d + 1) x ↔ Run T c0 a l d x ∧ Hit T c0 a d (l d) x := by
  constructor
  · intro h; exact ⟨fun j hj => h j (by omega), h d (by omega)⟩
  · rintro ⟨h1, h2⟩ j hj
    rcases (Nat.lt_succ_iff.1 hj).lt_or_eq with h | rfl
    · exact h1 j h
    · exact h2

/-- An integral over the past is the sum over the tables. -/
theorem table_sum {Φ : FanSpace T Z} (h : IsFan Φ) (a : List ℕ) (ω0 : Ω) (d : ℕ) {f : Past Ω → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ z, f (past Φ a ω0 d z) ∂Φ.law = ∑' i : Table d,
      ∫⁻ z, (if Run T (start Φ) a (spread i) (d + 1) (past Φ a ω0 d z) then f (past Φ a ω0 d z) else 0) ∂Φ.law := by
  have hx := measurable_past h a ω0 d
  have hm : ∀ i : Table d, Measurable fun z =>
      if Run T (start Φ) a (spread i) (d + 1) (past Φ a ω0 d z) then f (past Φ a ω0 d z) else 0 := fun i =>
    (Measurable.ite (measurableSet_run h.1 (start Φ) a (spread i) (d + 1)) hf measurable_const).comp hx
  rw [← lintegral_tsum fun i => (hm i).aemeasurable]
  refine lintegral_congr_ae ?_
  filter_upwards [plain_ae h] with z ⟨h1, h2, _⟩
  simp only [run_iff a ω0 h1 h2]
  rw [tsum_eq_single (fun j : Fin (d + 1) => place Φ a z j) fun i hi => ite_eq_right hi, ite_eq_left rfl]

/-- What is used of one sample at the address `a`. -/
theorem good_ae {Φ : FanSpace T Z} (h : IsFan Φ) (a : List ℕ) :
    ∀ᵐ z ∂Φ.law, (∀ b, Plain (Φ.path z b)) ∧ Aims Φ z ∧ State Φ a (scriptOf Φ a z) z a.length := by
  filter_upwards [plain_ae h, ray_ae h a a.length fun j _ => node_law h _] with z ⟨h1, h2, _⟩ ⟨h3, _, _⟩
  exact ⟨h1, h2, state h.2.2.1 le_rfl h3 h2 _ le_rfl⟩

/-- The place of the last target comes after the earlier ones. -/
theorem place_later {Φ : FanSpace T Z} {a : List ℕ} {z : Z} (ha : Aims Φ z) (hs : State Φ a (scriptOf Φ a z) z a.length)
    {j : ℕ} (hj : j < a.length) : Later (place Φ a z j) ((place Φ a z a.length).1, (place Φ a z a.length).2 + 1) := by
  intro hb
  change (Φ.rim z (a.take j)).birth = (Φ.rim z (a.take a.length)).birth at hb
  change (place Φ a z j).2 + 1 < (place Φ a z a.length).2 + 1
  have h1 := (aim ha a a.length).1
  have h2 := hs.old j hj hb
  have h3 := nested Φ z a a.length le_rfl hj.le hb h1
  change Φ.marks z (Φ.rim z (a.take a.length)).birth ((place Φ a z a.length).2 + 1) ∈ _ at h1 h3
  change Φ.marks z (Φ.rim z (a.take j)).birth ((place Φ a z j).2 + 1) ∉ _ at h2
  rw [← hb] at h1 h3
  by_contra hlt
  rcases (show (place Φ a z a.length).2 ≤ (place Φ a z j).2 by omega).lt_or_eq with hk | hk
  · obtain ⟨u, ⟨k, hk', hu, hn⟩, -⟩ := ha (a.take j)
    have h4 : (place Φ a z j).2 = k := by
      change firstIndex _ _ = k
      rw [← idxM_eq]
      exact idx_of (by rw [← hk'] at hu; exact hu) hn
    exact hn _ (h4 ▸ hk) h3
  · rw [hk] at h1; exact h2 h1

end CriticalFK.P1272
