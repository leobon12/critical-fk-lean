import CriticalFK.P187Frame

/-! Transmission between limiting states, and the position of a followed occurrence. -/
noncomputable section
open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal Classical
namespace CriticalFK.P187
open S08 S09 P165

variable {U : Ultrafilter ℕ} {P : ℕ → ℝ} {b : ℕ → SideLengths}
  {H : ℝ≥0} {l : ℕ → ℝ≥0 ≃o ℝ≥0} {D : Type} {β : S07.Branch D} {r : ℕ → OccurrenceReadout}

lemma right_tendsto (v : S07.CornerPath) (a : S07.Side) (t : ℝ≥0) :
    Tendsto (S07.sidePath v a) (𝓝[>] t) (𝓝 (S07.sidePath v a t)) := by
  have h2 : ContinuousWithinAt v.2.val (Ioi t) t := v.2.2.isRightContinuous t
  cases a
  · exact continuous_fst.continuousAt.comp_continuousWithinAt h2
  · exact continuous_snd.continuousAt.comp_continuousWithinAt h2

/-- A height which is sustained between two states has one position. -/
theorem pass {w : ℕ → PeelingSequence} (F : Frame U P b w (S07.branchPath β) H l)
    (hb : LabelInput β) {i j : ℕ → ℕ}
    {t s : ℝ≥0} {p q : Bool} (hi : At U P H l i t p) (hj : At U P H l j s q)
    (hij : ∀ᶠ n in U, i n ≤ j n) (a : F14.Side) {x : ℕ → ℝ} {h : ℝ} (h0 : 0 ≤ h)
    (hx : Tendsto x U (𝓝 h))
    (H1 : ∀ᶠ n in U, ∀ m, i n ≤ m → m ≤ j n → x n ≤ sd (P n) (b n) (w n) a m) :
    Bstate β (cs a) t p h = Bstate β (cs a) s q h := by
  set v := S07.branchPath β
  have hbef := at_before hi hj hij
  have hsT : (s : ℝ≥0∞) < v.1 := lt_trans (by exact_mod_cast hj.1) F.life
  have htT : (t : ℝ≥0∞) < v.1 := lt_trans (by exact_mod_cast hi.1) F.life
  have inner : ∀ c, t < c → c < s → h ≤ S07.sidePath v (cs a) c := by
    intro c h1 h2
    refine le_of_forall_pos_le_add fun ε hε => ?_
    refine le_of_tendsto hx ?_
    filter_upwards [F.value hε, H1, hi.2.1.eventually (gt_mem_nhds h1),
      hj.2.1.eventually (lt_mem_nhds h2)] with n e1 e2 e3 e4
    have e5 := (abs_lt.1 (e1 c (h2.trans hj.1).le a)).2
    have e6 : i n ≤ count (P n) (l n c) :=
      (le_count (F.one n)).2 ((l n).symm_apply_le.1 e3.le)
    have e7 : count (P n) (l n c) ≤ j n := by
      rw [← count_tm (F.one n) (j n)]
      exact count_mono _ ((l n).le_symm_apply.1 e4.le)
    have e8 := e2 _ e6 e7
    linarith
  have hiE : h ≤ stateHeight v (cs a) t p := le_of_tendsto_of_tendsto hx (F.at_limit hi a) (by
    filter_upwards [H1, hij] with n e1 e2 using e1 _ le_rfl e2)
  have hjE : h ≤ stateHeight v (cs a) s q := le_of_tendsto_of_tendsto hx (F.at_limit hj a) (by
    filter_upwards [H1, hij] with n e1 e2 using e1 _ e2 le_rfl)
  refine transmit hb (cs a) (zero_le_one.trans (P183.coordinate_mem hb (cs a) p htT).1)
    (coordinate_le v (cs a) hbef) (P183.coordinate_mem hb (cs a) q hsT).2.le h0
    (height_ge hb (cs a) hsT hbef hi.pos ?_ ?_)
  · intro c h1 h2 h3
    rcases lt_or_eq_of_le h1 with h4 | rfl
    · have : (𝓝[<] c).NeBot := nhdsLT_neBot_of_exists_lt ⟨t, h4⟩
      refine ge_of_tendsto (P183.tendsto_sideLeft v (cs a) c) ?_
      filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (Ioi_mem_nhds h4)]
        with c' h5 h6
      exact inner c' h6 (lt_of_lt_of_le h5 h2)
    · obtain rfl : p = false := h3.resolve_left (lt_irrefl _)
      simpa [stateHeight] using hiE
  · intro c h1 h2 h3
    rcases lt_or_eq_of_le h2 with h4 | rfl
    · rcases lt_or_eq_of_le h1 with h5 | rfl
      · exact inner c h5 h4
      · refine ge_of_tendsto (right_tendsto v (cs a) t) ?_
        filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds h4)]
          with c' h5 h6
        exact inner c' h5 h6
    · obtain rfl : q = true := h3.resolve_left (lt_irrefl _)
      simpa [stateHeight] using hjE

/-- The position of an occurrence along the ultrafilter. -/
def Loc (U : Ultrafilter ℕ) (P : ℕ → ℝ) (b : ℕ → SideLengths) (r : ℕ → OccurrenceReadout)
    (H : ℝ≥0) (l : ℕ → ℝ≥0 ≃o ℝ≥0) (i : ℕ → ℕ) (o : ℕ → F14.Occurrence)
    (t : ℝ≥0) (p : Bool) (a : F14.Side) (h : ℝ) : Prop :=
  At U P H l i t p ∧ (∀ᶠ n in U, ValidOccurrence (b n) (r n) (i n) (o n) ∧ (o n).side = a) ∧
  Tendsto (fun n => ((o n).height : ℝ) / P n) U (𝓝 h)

abbrev FR (U : Ultrafilter ℕ) (P : ℕ → ℝ) (b : ℕ → SideLengths) (r : ℕ → OccurrenceReadout)
    (β : S07.Branch D) (H : ℝ≥0) (l : ℕ → ℝ≥0 ≃o ℝ≥0) : Prop :=
  Frame U P b (fun n => (r n).word) (S07.branchPath β) H l

lemma Loc.range (F : FR U P b r β H l) {i : ℕ → ℕ} {o : ℕ → F14.Occurrence}
    {t : ℝ≥0} {p : Bool} {a : F14.Side} {h : ℝ} (L : Loc U P b r H l i o t p a h) :
    0 ≤ h ∧ h ≤ stateHeight (S07.branchPath β) (cs a) t p := by
  have hP : ∀ n, 0 < P n := fun n => zero_lt_one.trans (F.one n)
  refine ⟨ge_of_tendsto' L.2.2 fun n => div_nonneg (Nat.cast_nonneg _) (hP n).le,
    le_of_tendsto_of_tendsto L.2.2 (F.at_limit L.1 a) ?_⟩
  filter_upwards [L.2.1] with n hn
  have := (valid_iff.1 hn.1).2
  rw [hn.2] at this
  exact div_le_div_of_nonneg_right (by exact_mod_cast this) (hP n).le

lemma exists_side (f : ℕ → F14.Side) : ∃ a, ∀ᶠ n in U, f n = a := by
  by_cases h : ∀ᶠ n in U, f n = .left
  · exact ⟨_, h⟩
  · refine ⟨.right, (Ultrafilter.eventually_not.2 h).mono fun n hn => ?_⟩
    cases h : f n
    · exact absurd h hn
    · rfl

lemma exists_loc (F : FR U P b r β H l) {i : ℕ → ℕ} {o : ℕ → F14.Occurrence} {t : ℝ≥0}
    {p : Bool} (hi : At U P H l i t p)
    (ho : ∀ᶠ n in U, ValidOccurrence (b n) (r n) (i n) (o n)) :
    ∃ a h, Loc U P b r H l i o t p a h := by
  obtain ⟨a, ha⟩ := exists_side (U := U) fun n => (o n).side
  have hP : ∀ n, 0 < P n := fun n => zero_lt_one.trans (F.one n)
  have h1 := F.at_limit hi a
  set M := stateHeight (S07.branchPath β) (cs a) t p
  obtain ⟨h, -, hh⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := M + 1)).ultrafilter_le_nhds
    (U.map fun n => ((o n).height : ℝ) / P n) (by
      simp only [le_principal_iff, Ultrafilter.mem_coe, Ultrafilter.mem_map]
      filter_upwards [ho, ha, h1.eventually (gt_mem_nhds (lt_add_one M))] with n h2 h3 h4
      have := (valid_iff.1 h2).2
      rw [h3] at this
      exact ⟨div_nonneg (Nat.cast_nonneg _) (hP n).le,
        (div_le_div_of_nonneg_right (by exact_mod_cast this) (hP n).le).trans h4.le⟩)
  exact ⟨a, h, hi, ho.and ha, hh⟩

/-- The tip has the position of the trunk. -/
lemma tip (F : FR U P b r β H l) (hb : LabelInput β) {i : ℕ → ℕ} {t : ℝ≥0} {p : Bool}
    (hi : At U P H l i t p) (a : F14.Side) :
    Bstate β (cs a) t p (stateHeight (S07.branchPath β) (cs a) t p) =
      β.exploration.geometry.trunk t :=
  (P183.D5_B_of D β hb).2.2.2.1 _ t p (lt_trans (by exact_mod_cast hi.1) F.life) hi.pos

/-- Completed switches take a negligible time. -/
def Short (U : Ultrafilter ℕ) (P : ℕ → ℝ) (b : ℕ → SideLengths) (w : ℕ → PeelingSequence)
    (H : ℝ≥0) (l : ℕ → ℝ≥0 ≃o ℝ≥0) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ᶠ n in U, ∀ s₀ s₁ e, clock (l n) (P n) s₁ ≤ H →
    Chain (ht (b n) (w n)) s₀ s₁ e → ((s₁ : ℝ) - s₀) / F05.peelingTime (P n) < ε

lemma inv_zero (F : FR U P b r β H l) : Tendsto (fun n => 1 / P n) U (𝓝 0) := by
  simpa [Pi.inv_def] using F.lim.inv_tendsto_atTop

/-- An occurrence whose vertex is seen at a later state has a copy there with the same
position. -/
theorem follow (F : FR U P b r β H l) (hb : LabelInput β)
    (hr : ∀ n, IncidenceReadout (b n) (r n))
    (hS : Short U P b (fun n => (r n).word) H l) {i j : ℕ → ℕ} {o : ℕ → F14.Occurrence}
    {t s : ℝ≥0} {p q : Bool} {a : F14.Side} {h : ℝ} (L : Loc U P b r H l i o t p a h)
    (hj : At U P H l j s q) (hij : ∀ᶠ n in U, i n ≤ j n)
    (hq : ∀ᶠ n in U, ∃ q, ValidOccurrence (b n) (r n) (j n) q ∧
      (r n).vertex (j n) q = (r n).vertex (i n) (o n)) :
    ∃ o' a' h', Loc U P b r H l j o' s q a' h' ∧
      (∀ᶠ n in U, (r n).vertex (j n) (o' n) = (r n).vertex (i n) (o n)) ∧
      Bstate β (cs a) t p h = Bstate β (cs a') s q h' := by
  have hP : ∀ n, 0 < P n := fun n => zero_lt_one.trans (F.one n)
  have key : ∀ᶠ n in U, ∃ o', Track (b n) (r n) (i n) (o n) (j n) o' := by
    filter_upwards [hq, L.2.1, hij] with n ⟨q, h1, h2⟩ h3 h4
    exact exists_track (hr n) h4 h3.1 h1 h2
  obtain ⟨o', ho'⟩ : ∃ o' : ℕ → F14.Occurrence, ∀ᶠ n in U,
      Track (b n) (r n) (i n) (o n) (j n) (o' n) := by
    refine ⟨fun n => if h : ∃ o', Track (b n) (r n) (i n) (o n) (j n) o' then h.choose else o n, ?_⟩
    filter_upwards [key] with n hn
    simp only [hn, dite_true]
    exact hn.choose_spec
  obtain ⟨a', h', L'⟩ := exists_loc F hj (ho'.mono fun n hn => hn.1)
  refine ⟨o', a', h', L', ho'.mono fun n hn => hn.2.1, ?_⟩
  have hrange := L.range F
  have hrange' := L'.range F
  rcases Ultrafilter.eventually_or.1 (ho'.mono fun n hn => hn.2.2) with hc | hc
  · obtain rfl : a' = a := by
      obtain ⟨n, h1, h2, h3⟩ := (hc.and (L.2.1.and L'.2.1)).exists
      rw [← h2.2, ← h3.2, h1.1]
    obtain rfl : h' = h := tendsto_nhds_unique L'.2.2 (L.2.2.congr' (by
      filter_upwards [hc] with n hn; rw [hn.1]))
    refine pass F hb L.1 hj hij a' hrange.1 L.2.2 ?_
    filter_upwards [hc, L.2.1] with n h1 h2 m h3 h4
    have := h1.2 m h3 h4
    rw [h2.2] at this
    exact div_le_div_of_nonneg_right (by exact_mod_cast this) (hP n).le
  · obtain ⟨s₀, s₁, hs⟩ : ∃ s₀ s₁ : ℕ → ℕ, ∀ᶠ n in U, i n < s₀ n ∧ s₀ n ≤ s₁ n ∧ s₁ n ≤ j n ∧
        (∀ m, i n ≤ m → m < s₀ n → ((o n).height : ℤ) ≤ ht (b n) (r n).word (o n).side m) ∧
        ((o n).height : ℤ) = ht (b n) (r n).word (o n).side (s₀ n) + 1 ∧
        Chain (ht (b n) (r n).word) (s₀ n) (s₁ n) (o' n).side ∧
        ((o' n).height : ℤ) = ht (b n) (r n).word (o' n).side (s₁ n) ∧
        ∀ m, s₁ n ≤ m → m ≤ j n → ((o' n).height : ℤ) ≤ ht (b n) (r n).word (o' n).side m := by
      have h1 : ∀ n, ∃ x : ℕ × ℕ, (∃ s₀ s₁, i n < s₀ ∧ s₀ ≤ s₁ ∧ s₁ ≤ j n ∧
          (∀ m, i n ≤ m → m < s₀ → ((o n).height : ℤ) ≤ ht (b n) (r n).word (o n).side m) ∧
          ((o n).height : ℤ) = ht (b n) (r n).word (o n).side s₀ + 1 ∧
          Chain (ht (b n) (r n).word) s₀ s₁ (o' n).side ∧
          ((o' n).height : ℤ) = ht (b n) (r n).word (o' n).side s₁ ∧
          ∀ m, s₁ ≤ m → m ≤ j n → ((o' n).height : ℤ) ≤ ht (b n) (r n).word (o' n).side m) →
          (i n < x.1 ∧ x.1 ≤ x.2 ∧ x.2 ≤ j n ∧
          (∀ m, i n ≤ m → m < x.1 → ((o n).height : ℤ) ≤ ht (b n) (r n).word (o n).side m) ∧
          ((o n).height : ℤ) = ht (b n) (r n).word (o n).side x.1 + 1 ∧
          Chain (ht (b n) (r n).word) x.1 x.2 (o' n).side ∧
          ((o' n).height : ℤ) = ht (b n) (r n).word (o' n).side x.2 ∧
          ∀ m, x.2 ≤ m → m ≤ j n → ((o' n).height : ℤ) ≤ ht (b n) (r n).word (o' n).side m) := by
        intro n
        by_cases h : ∃ s₀ s₁, i n < s₀ ∧ s₀ ≤ s₁ ∧ s₁ ≤ j n ∧
          (∀ m, i n ≤ m → m < s₀ → ((o n).height : ℤ) ≤ ht (b n) (r n).word (o n).side m) ∧
          ((o n).height : ℤ) = ht (b n) (r n).word (o n).side s₀ + 1 ∧
          Chain (ht (b n) (r n).word) s₀ s₁ (o' n).side ∧
          ((o' n).height : ℤ) = ht (b n) (r n).word (o' n).side s₁ ∧
          ∀ m, s₁ ≤ m → m ≤ j n → ((o' n).height : ℤ) ≤ ht (b n) (r n).word (o' n).side m
        · obtain ⟨x, y, h⟩ := h
          exact ⟨(x, y), fun _ => h⟩
        · exact ⟨(0, 0), fun h' => absurd h' h⟩
      choose x hx using h1
      exact ⟨fun n => (x n).1, fun n => (x n).2, hc.mono fun n hn => hx n hn⟩
    obtain ⟨t₁, p₁, A1, -⟩ := exists_at_le (i := s₁) hj (hs.mono fun n hn => hn.2.2.1)
    obtain ⟨t₀, p₀, A0, -⟩ := exists_at_le (i := s₀) A1 (hs.mono fun n hn => hn.2.1)
    obtain rfl : t₀ = t₁ := by
      have e0 := (F.time_limit A0.1).1 A0.2.1
      have e1 := (F.time_limit A1.1).1 A1.2.1
      have e2 : Tendsto (fun n => (s₁ n : ℝ) / F05.peelingTime (P n) -
          (s₀ n : ℝ) / F05.peelingTime (P n)) U (𝓝 0) := by
        rw [Metric.tendsto_nhds]
        intro ε hε
        filter_upwards [hS ε hε, hs, A1.2.1.eventually (gt_mem_nhds A1.1)] with n h1 h2 h3
        have h4 := h1 _ _ _ h3.le h2.2.2.2.2.2.1
        have h5 : (0 : ℝ) ≤ (s₁ n : ℝ) - s₀ n := sub_nonneg.2 (by exact_mod_cast h2.2.1)
        rw [Real.dist_eq, sub_zero, ← sub_div,
          abs_of_nonneg (div_nonneg h5 (time_pos (F.one n)).le)]
        exact h4
      have := tendsto_nhds_unique e2 (e1.sub e0)
      exact NNReal.coe_injective (by linarith)
    have hlast : ∀ᶠ n in U, i n ≤ s₀ n := hs.mono fun n hn => hn.1.le
    have hx : Tendsto (fun n => ((o n).height : ℝ) / P n - 1 / P n) U (𝓝 h) := by
      simpa using L.2.2.sub (inv_zero F)
    have e1 := pass F hb L.1 A0 hlast a hrange.1 hx (by
      filter_upwards [hs, L.2.1] with n h1 h2 m h3 h4
      rw [← sub_div]
      refine div_le_div_of_nonneg_right ?_ (hP n).le
      rcases lt_or_eq_of_le h4 with h5 | rfl
      · have := h1.2.2.2.1 m h3 h5
        rw [h2.2] at this
        have : ((o n).height : ℝ) ≤ ht (b n) (r n).word a m := by exact_mod_cast this
        linarith
      · have := h1.2.2.2.2.1
        rw [h2.2] at this
        have : ((o n).height : ℝ) = ht (b n) (r n).word a (s₀ n) + 1 := by exact_mod_cast this
        linarith)
    have h1 : h = stateHeight (S07.branchPath β) (cs a) t₀ p₀ := by
      refine tendsto_nhds_unique hx ((F.at_limit A0 a).congr' ?_)
      filter_upwards [hs, L.2.1] with n h1 h2
      have := h1.2.2.2.2.1
      rw [h2.2] at this
      have : ((o n).height : ℝ) = ht (b n) (r n).word a (s₀ n) + 1 := by exact_mod_cast this
      rw [sd, this, ← sub_div]; ring
    have h2 : h' = stateHeight (S07.branchPath β) (cs a') t₀ p₁ := by
      refine tendsto_nhds_unique L'.2.2 ((F.at_limit A1 a').congr' ?_)
      filter_upwards [hs, L'.2.1] with n h1 h2
      have := h1.2.2.2.2.2.2.1
      rw [h2.2] at this
      have : ((o' n).height : ℝ) = ht (b n) (r n).word a' (s₁ n) := by exact_mod_cast this
      rw [sd, this]
    have e2 := pass F hb A1 hj (hs.mono fun n hn => hn.2.2.1) a' hrange'.1 L'.2.2 (by
      filter_upwards [hs, L'.2.1] with n h1 h2 m h3 h4
      have := h1.2.2.2.2.2.2.2 m h3 h4
      rw [h2.2] at this
      exact div_le_div_of_nonneg_right (by exact_mod_cast this) (hP n).le)
    rw [e1, ← e2, h1, h2, tip F hb A0, tip F hb A1]

end CriticalFK.P187
