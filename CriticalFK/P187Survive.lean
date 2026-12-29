import CriticalFK.P187Frame

/-! Before the limiting lifetime the word is alive, and side lengths are bounded. -/
noncomputable section
open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal Classical
namespace CriticalFK.P187
open S08 S09 P165

lemma dead_none {b : SideLengths} {w : PeelingSequence} (hw : Legal b w) :
    ∀ {m : ℕ}, ¬ Alive b w m → ∀ j, m ≤ j → w j = none := by
  intro m
  induction m with
  | zero => intro h; exact absurd (by simp [Alive, beforeLengths]) h
  | succ m ih =>
    intro h j hj
    by_cases hm : Alive b w m
    · obtain ⟨c, hc⟩ := Option.isSome_iff_exists.1 hm
      cases ha : w m with
      | none => exact hw.1 m j (by omega) ha
      | some a =>
        refine absurd ?_ h
        have := hw.2 m c a hc ha
        rw [Alive, before_succ, hc, ha]
        exact this
    · exact ih hm j (by omega)

lemma ht_const {b : SideLengths} {w : PeelingSequence} {m : ℕ} (h : ∀ j, m ≤ j → w j = none)
    (a : F14.Side) {j : ℕ} (hj : m ≤ j) : ht b w a j = ht b w a m := by
  induction j, hj using Nat.le_induction with
  | base => rfl
  | succ j hj ih =>
    rw [← ih, ht, ht, disp_succ]
    simp [sequenceMove, h j hj]

variable {U : Ultrafilter ℕ} {P : ℕ → ℝ} {b : ℕ → SideLengths} {w : ℕ → PeelingSequence}
  {H : ℝ≥0} {l : ℕ → ℝ≥0 ≃o ℝ≥0} {D : Type} {β : S07.Branch D}

/-- A dead word has a constant path, which the limit excludes: it has no level linkage
between two real times. -/
theorem survive (F : Frame U P b w (S07.branchPath β) H l) (hb : LabelInput β)
    (hpol : S07.Polarity (S07.branchPath β)) (hw : ∀ n, Legal (b n) (w n)) {H' : ℝ≥0}
    (hH : H' < H) : ∀ᶠ n in U, ∀ i, clock (l n) (P n) i ≤ H' → Alive (b n) (w n) i := by
  by_contra hcon
  have h1 := Ultrafilter.eventually_not.2 hcon
  push Not at h1
  obtain ⟨m, hm⟩ : ∃ m : ℕ → ℕ, ∀ᶠ n in U, clock (l n) (P n) (m n) ≤ H' ∧
      ¬ Alive (b n) (w n) (m n) := by
    refine ⟨fun n => if h : ∃ i, clock (l n) (P n) i ≤ H' ∧ ¬ Alive (b n) (w n) i
      then h.choose else 0, ?_⟩
    filter_upwards [h1] with n hn
    simp only [hn, dite_true]
    exact hn.choose_spec
  obtain ⟨t, ht, hlim⟩ := exists_limit (hm.mono fun n hn => hn.1)
  set v := S07.branchPath β
  have hconst : ∀ a, ∀ s s', t < s → t < s' → s ≤ H → s' ≤ H →
      S07.sidePath v (cs a) s = S07.sidePath v (cs a) s' := by
    intro a s s' hs hs' hsH hsH'
    refine eq_of_forall_dist_le fun ε hε => ?_
    obtain ⟨n, e1, e2, e3, e4⟩ := ((F.value (half_pos hε)).and (hm.and
      ((hlim.eventually (gt_mem_nhds hs)).and (hlim.eventually (gt_mem_nhds hs'))))).exists
    have hd := dead_none (hw n) e2.2
    have g : ∀ s, clock (l n) (P n) (m n) < s →
        sd (P n) (b n) (w n) a (count (P n) (l n s)) = sd (P n) (b n) (w n) a (m n) := by
      intro s h
      rw [sd, sd, ht_const hd a ((le_count (F.one n)).2 ((l n).symm_apply_le.1 h.le))]
    have f1 := e1 s hsH a
    have f2 := e1 s' hsH' a
    rw [g s e3] at f1
    rw [g s' e4] at f2
    rw [abs_lt] at f1 f2
    rw [Real.dist_eq, abs_le]
    constructor <;> linarith [f1.1, f1.2, f2.1, f2.2]
  obtain ⟨s₁, h2, h3⟩ := exists_between (ht.trans_lt hH)
  obtain ⟨s₂, h4, h5⟩ := exists_between h3
  have hT : ∀ s, s < H → (s : ℝ≥0∞) < v.1 := fun s hs =>
    lt_trans (by exact_mod_cast hs) F.life
  set a := cs .left
  set κ := S07.sidePath v a s₁
  have hR : ∀ s, s₁ ≤ s → s ≤ s₂ → S07.sidePath v a s = κ := fun s e1 e2 =>
    hconst .left s s₁ (h2.trans_le e1) h2 (e2.trans h5.le) h3.le
  have hL : ∀ s, s₁ < s → s ≤ s₂ → S07.sideLeft v a s = κ := by
    intro s e1 e2
    have : (𝓝[<] s).NeBot := nhdsLT_neBot_of_exists_lt ⟨s₁, e1⟩
    refine tendsto_nhds_unique (P183.tendsto_sideLeft v a s)
      (tendsto_const_nhds.congr' ?_)
    filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (Ioi_mem_nhds e1)]
      with s' e3 e4
    exact (hR s' (le_of_lt e4) ((le_of_lt e3).trans e2)).symm
  have m1 := P183.coordinate_mem hb a true (hT s₁ h3)
  have m2 := P183.coordinate_mem hb a false (hT s₂ h5)
  have g1 := P183.height_state hb a true (hT s₁ h3) (by simp)
  have g2 := P183.height_state hb a false (hT s₂ h5) (fun _ => zero_le.trans_lt h4)
  simp only [stateCoordinate, stateHeight, Bool.false_eq_true, ite_true, ite_false] at m1 m2 g1 g2
  rw [hL s₂ h4 le_rfl] at g2
  have hle := P183.after_lt_before v a h4
  have hge := height_ge hb a (t := s₁) (w := s₂) (p := true) (q := false) (h := κ) (hT s₂ h5)
    (Or.inl h4) (by simp) (fun s e1 e2 e3 => (hL s (e3.resolve_right (by simp)) e2).ge)
    (fun s e1 e2 _ => (hR s e1 e2).ge)
  simp only [stateCoordinate, Bool.false_eq_true, ite_true, ite_false] at hge
  refine absurd (hpol.1 a s₁ s₂ ⟨⟨(a, S07.contourAfter v a s₁), by linarith [m1.1], m1.2.le⟩,
    ⟨(a, S07.contourBefore v a s₂), by linarith [m2.1], m2.2.le⟩, rfl, rfl,
    ⟨hT s₁ h3, Or.inr rfl⟩, ⟨hT s₂ h5, Or.inl rfl⟩, rfl, ?_, ?_⟩) h4.ne
  · simp only [S07.occurrenceHeight]; rw [g1, g2]
  · intro c hc
    simp only [S07.occurrenceHeight] at hc ⊢
    rw [min_eq_left hle.le, max_eq_right hle.le] at hc
    rw [g1]
    exact hge c hc

/-- Both sides are bounded and bounded below before the lifetime. -/
theorem bounds {v : S07.CornerPath} (hv : S07.CornerRegular v) (hH : (H : ℝ≥0∞) < v.1) :
    ∃ c M : ℝ, 0 < c ∧ ∀ t ≤ H, ∀ a, c ≤ S07.sidePath v a t ∧ S07.sidePath v a t ≤ M := by
  by_contra hcon
  push Not at hcon
  have h1 : ∀ k : ℕ, ∃ t ≤ H, ∃ a, S07.sidePath v a t < 1 / ((k : ℝ) + 1) ∨
      (k : ℝ) < S07.sidePath v a t := by
    intro k
    obtain ⟨t, ht, a, h⟩ := hcon (1 / ((k : ℝ) + 1)) k (by positivity)
    refine ⟨t, ht, a, ?_⟩
    by_cases h2 : 1 / ((k : ℝ) + 1) ≤ S07.sidePath v a t
    · exact Or.inr (h h2)
    · exact Or.inl (not_le.1 h2)
  choose s hs a ha using h1
  let V : Ultrafilter ℕ := hyperfilter ℕ
  have hV : (V : Filter ℕ) ≤ atTop := Nat.hyperfilter_le_atTop
  obtain ⟨t, ht, hlim⟩ := exists_limit (U := V) (Eventually.of_forall hs)
  obtain ⟨p, hp⟩ := exists_copy (U := V) (s := s) (t := t)
  have htT : (t : ℝ≥0∞) < v.1 := lt_of_le_of_lt (by exact_mod_cast ht) hH
  obtain ⟨a₀, ha₀⟩ : ∃ a₀, ∀ᶠ k in V, a k = a₀ := by
    by_cases h : ∀ᶠ k in V, a k = .left
    · exact ⟨_, h⟩
    · refine ⟨.right, (Ultrafilter.eventually_not.2 h).mono fun n hn => ?_⟩
      cases h : a n
      · exact absurd h hn
      · rfl
  have h2 := side_limit v a₀ hlim hp
  have hpos : 0 < stateHeight v a₀ t p := by
    rcases hp with ⟨rfl, -⟩ | ⟨rfl, hp⟩
    · simpa [stateHeight] using P183.sidePath_pos hv a₀ htT
    · obtain ⟨n, hn⟩ := hp.exists
      simpa [stateHeight] using hv.2.2.2.2.1 a₀ t (zero_le.trans_lt hn) htT
  rcases Ultrafilter.eventually_or.1 (Eventually.of_forall ha : ∀ᶠ k in V, _) with h3 | h3
  · have h4 : Tendsto (fun k : ℕ => 1 / ((k : ℝ) + 1)) V (𝓝 0) :=
      tendsto_one_div_add_atTop_nhds_zero_nat.mono_left hV
    refine absurd (le_of_tendsto_of_tendsto h2 h4 ?_) (not_le.2 hpos)
    filter_upwards [h3, ha₀] with n h5 h6
    rw [h6] at h5; exact h5.le
  · have h4 : Tendsto (fun k : ℕ => (k : ℝ)) V atTop := tendsto_natCast_atTop_atTop.mono_left hV
    obtain ⟨n, h5, h6, h7, h8⟩ := (h3.and (ha₀.and ((h2.eventually (gt_mem_nhds
      (lt_add_one _))).and (h4.eventually (eventually_ge_atTop
        (stateHeight v a₀ t p + 1)))))).exists
    rw [h6] at h5
    linarith

end CriticalFK.P187
