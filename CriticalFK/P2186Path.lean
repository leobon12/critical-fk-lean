import CriticalFK.P2114Defs
import CriticalFK.P2066Side
import CriticalFK.P1676Low
import CriticalFK.P1675

/-! P2186, part 1: the sides of a caller, deterministic. If no value and no left limit of a side is equal to a given level g, then every passage of g is a jump: the first passage below g after a time (`first_below`), and the
last passage above g before a cut (`last_below`). With positive rational levels this gives `P2114.Sides` (`sides_of`). -/
noncomputable section
open Set MeasureTheory Filter Topology
open scoped ENNReal NNReal Classical
namespace CriticalFK.P2186
open I01 P2114 P1645 P143 P1676 P2066
open P1153 (path tot G)
open P2036 (nd jmp)

variable {f : ℝ≥0 → ℝ}

/-- An infimum between two cuts is a value: if it is not below g and g is no value, it is above g. -/
theorem low_gt (hf : IsCadlag f) {c c' : Cut} {g : ℝ} (hne : (lset f c c').Nonempty) (h : ∀ x ∈ lset f c c', g ≤ x) (hg : ∀ r ∈ Icc c.1 c'.1, ¬ Val f r g) :
    g < sInf (lset f c c') := by
  refine lt_of_le_of_ne (le_csInf hne h) fun e => ?_
  obtain ⟨v, -, h1, h2⟩ := exists_seq_tendsto_sInf hne ⟨g, h⟩
  choose u hu hv using fun n => lset_val (h2 n)
  obtain ⟨t, ht, h3⟩ := lim_val hf hu hv h1
  exact hg t ht (e ▸ h3)

/-- **The first passage below g is a jump.** -/
theorem first_below (hf : IsCadlag f) {t₀ r : ℝ≥0} {g : ℝ} (h0 : g < f t₀) (hr : t₀ ≤ r) (h1 : f r < g) (hg : ∀ s, t₀ < s → s ≤ r → ¬ Val f s g) :
    ∃ ρ, t₀ < ρ ∧ ρ ≤ r ∧ f ρ < g ∧ g < Function.leftLim f ρ ∧ ∀ s, t₀ ≤ s → s < ρ → g ≤ f s := by
  set A := {s | t₀ ≤ s ∧ f s < g} with hA
  have hb : BddBelow A := ⟨t₀, fun s hs => hs.1⟩
  have hn : A.Nonempty := ⟨r, hr, h1⟩
  have h2 : ∀ s, t₀ ≤ s → s < sInf A → g ≤ f s := fun s h3 h4 => not_lt.1 fun h5 => not_le.2 h4 (csInf_le hb ⟨h3, h5⟩)
  have h3 : t₀ ≤ sInf A := le_csInf hn fun s hs => hs.1
  have h4 : sInf A ≤ r := csInf_le hb ⟨hr, h1⟩
  have h5 : f (sInf A) ≤ g := by
    by_contra h5
    have hc : ContinuousWithinAt f (Ioi (sInf A)) (sInf A) := hf.1 _
    obtain ⟨u, hu, hs⟩ := (mem_nhdsGT_iff_exists_Ioo_subset' (lt_add_one (sInf A))).1 (hc.eventually_const_lt (not_le.1 h5))
    obtain ⟨s, hs1, hs2⟩ := exists_lt_of_csInf_lt hn hu
    rcases (csInf_le hb hs1).eq_or_lt with e | e
    · exact h5 (e ▸ hs1.2.le)
    · exact lt_asymm hs1.2 (hs ⟨e, hs2⟩)
  have h6 : t₀ < sInf A := h3.lt_of_ne fun e => by rw [← e] at h5; exact not_le.2 h0 h5
  have h7 := hg _ h6 h4
  refine ⟨_, h6, h4, lt_of_le_of_ne h5 fun e => h7 (.inl e), lt_of_le_of_ne ?_ fun e => h7 (.inr e.symm), h2⟩
  exact le_leftLim_of hf h6 fun s hs => h2 s hs.1.le hs.2

/-- **The last passage above g is a jump**, seen from a cut. -/
theorem last_below (hf : IsCadlag f) {t : Cut} {g : ℝ} (h0 : t.2 = false → 0 < t.1) (h1 : g < if t.2 then f t.1 else Function.leftLim f t.1) (hg : ∀ s ≤ t.1, ¬ Val f s g) :
    g < sInf (lset f (0, true) t) ∨ ∃ σ, 0 < σ ∧ σ ≤ t.1 ∧ Le (σ, true) t ∧ Function.leftLim f σ < g ∧ g < f σ ∧ g < sInf (lset f (σ, true) t) := by
  set A := {s | s ≤ t.1 ∧ (s = t.1 → t.2 = true) ∧ f s < g} with hA
  rcases A.eq_empty_or_nonempty with he | hn
  · refine .inl (low_gt hf ?_ ?_ fun r hr => hg r hr.2)
    · cases hb : t.2 with
      | true => exact ⟨_, .inl ⟨t.1, zero_le, le_rfl, fun _ => hb, rfl⟩⟩
      | false => exact ⟨_, .inl ⟨0, le_rfl, zero_le, fun e => absurd e (h0 hb).ne, rfl⟩⟩
    · rintro x (⟨r, -, h2, h3, rfl⟩ | ⟨h2, -⟩)
      · exact not_lt.1 fun h4 => (he ▸ (show r ∈ A from ⟨h2, h3, h4⟩) : r ∈ (∅ : Set ℝ≥0))
      · cases h2
  · have hb : BddAbove A := ⟨t.1, fun s hs => hs.1⟩
    set σ := sSup A with hσ
    have h2 : σ ≤ t.1 := csSup_le hn fun s hs => hs.1
    have h3 : ∀ s, σ < s → s ≤ t.1 → (s = t.1 → t.2 = true) → g ≤ f s := fun s a b c => not_lt.1 fun d => not_le.2 a (le_csSup hb ⟨b, c, d⟩)
    -- the left limit, if the supremum is not reached
    have h4 : σ ∉ A → 0 < σ ∧ Function.leftLim f σ ≤ g := fun hs => by
      obtain ⟨s₀, hs₀⟩ := hn
      have lt : ∀ s ∈ A, s < σ := fun s hs' => (show s ≤ σ from le_csSup hb hs').lt_of_ne fun e => hs (by rw [← e]; exact hs')
      refine ⟨zero_le.trans_lt (lt _ hs₀), not_lt.1 fun h5 => ?_⟩
      have := leftNeBot (zero_le.trans_lt (lt _ hs₀))
      obtain ⟨l, hl, hsub⟩ := (mem_nhdsLT_iff_exists_Ioo_subset' (lt _ hs₀)).1 ((hf.tendsto_nhdsLT_leftLim σ).eventually_const_lt h5)
      obtain ⟨s, h6, h7⟩ := exists_lt_of_lt_csSup ⟨s₀, hs₀⟩ hl
      exact lt_asymm h6.2.2 (hsub ⟨h7, lt s h6⟩)
    have key : g < f σ ∧ Le (σ, true) t := by
      rcases h2.lt_or_eq with h5 | h5
      · refine ⟨lt_of_le_of_ne (le_value_of hf h5 fun r hr => h3 r hr.1 hr.2.le fun e => absurd e hr.2.ne) fun e => hg σ h2 (.inl e.symm), .inl h5⟩
      · cases hbit : t.2 with
        | true => rw [hbit] at h1; exact ⟨by rw [h5]; simpa using h1, .inr ⟨h5, fun _ => hbit⟩⟩
        | false =>
          exfalso
          rw [hbit] at h1
          have := (h4 fun h => by have := h.2.1 h5; rw [hbit] at this; cases this).2
          rw [h5] at this
          exact not_lt.2 this (by simpa using h1)
    obtain ⟨h5, h6⟩ := h4 fun h => lt_asymm h.2.2 key.1
    refine .inr ⟨σ, h5, h2, key.2, lt_of_le_of_ne h6 fun e => hg σ h2 (.inr e), key.1, low_gt hf ?_ ?_ fun r hr => hg r hr.2⟩
    · exact ⟨_, .inl ⟨σ, le_rfl, h2, fun e => key.2.elim (fun h => absurd e (ne_of_lt h)) fun h => h.2 rfl, rfl⟩⟩
    · rintro x (⟨r, h7, h8, h9, rfl⟩ | ⟨h7, -⟩)
      · rcases (show σ ≤ r from h7).eq_or_lt with e | e
        · rw [← e]; exact key.1.le
        · exact h3 r e h8 h9
      · cases h7

/-- **A jump of a side before the end is the birth of a child on this side.** -/
theorem kid_of {v : SurfaceInput} (F : Facts v) {b : S12.Address} {s : F14.Side} {τ : ℝ≥0} (hl : (τ : ℝ≥0∞) < P598.lifeOf (nd v b))
    (hj : sideVal (path (nd v b)) s τ - Function.leftLim (sideVal (path (nd v b)) s) τ ≠ 0) :
    ∃ n, Kid v b n s τ (decide (0 < sideVal (path (nd v b)) s τ - Function.leftLim (sideVal (path (nd v b)) s) τ)) |sideVal (path (nd v b)) s τ - Function.leftLim (sideVal (path (nd v b)) s) τ| := by
  set d := sideVal (path (nd v b)) s τ - Function.leftLim (sideVal (path (nd v b)) s) τ with hd
  have hdj : jmp (path (nd v b)) (ix s) τ = d := rfl
  have h0 : 0 < τ := pos_iff_ne_zero.2 fun e => hj (by rw [← hdj, e]; exact jmp_zero _ _)
  have one := F.one b τ hl
  have hG : G (path (nd v b)) τ = d := by
    rw [G_sum _ h0, ← hdj]
    cases s <;> simp only [ix] at hdj ⊢ <;> rcases one with h | h <;> first | exact absurd (hdj.symm.trans h) hj | (rw [h]; first | exact add_zero _ | exact zero_add _)
  have hG0 : G (path (nd v b)) τ ≠ 0 := by rwa [hG]
  obtain ⟨n, hn⟩ := F.tree.jump b τ hG0
  obtain ⟨k, hk⟩ := F.born_of hG0 hn
  have hkid := kid_child b n
  have hks : k = ix s := by
    by_contra hne
    have hz : jmp (path (nd v b)) k τ = 0 := by
      cases s <;> simp only [ix] at hdj hne <;> fin_cases k <;> first | exact absurd rfl hne | (rcases one with h | h <;> first | exact h | exact absurd (hdj.symm.trans h) hj)
    obtain ⟨p, c, a1, a2, a3, -, -, a6⟩ := hk
    cases Option.some.inj ((F.node_at b).symm.trans a1)
    have := leftNeBot h0
    have e := tendsto_nhds_unique a6 (P1311.cd_left (path (nd v b)) k τ)
    have e' : P1311.cd (path (nd v b)) k τ = P598.sideOf (nd v b) k τ := rfl
    unfold jmp at hz
    rw [← e, e'] at hz
    split_ifs at hz <;> linarith
  subst hks
  refine ⟨n, hk, nd v (P873.child b n), by rw [hkid]; exact F.node_at _, by rw [F.sign b n τ hG0 hn, hG], by rw [F.perim, hn, hG]⟩

/-- What is used of the paths: sides are positive, and positive rational levels are no values after the start. -/
structure Free (v : SurfaceInput) : Prop where
  pos : ∀ b s (t : ℝ≥0), (t : ℝ≥0∞) < P598.lifeOf (nd v b) → 0 < sideVal (path (nd v b)) s t
  miss : ∀ b s (t : ℝ≥0), (t : ℝ≥0∞) < P598.lifeOf (nd v b) → 0 < t → ∀ q : ℚ, 0 < q → ¬ Val (sideVal (path (nd v b)) s) t q

/-- **The sides**, from the free levels. -/
theorem sides_of {v : SurfaceInput} (F : Facts v) (H : Free v) : Sides v := by
  have node : ∀ {b p}, P598.nodeAt v b = some p → p = nd v b := fun h => (Option.some.inj ((F.node_at _).symm.trans h)).symm
  have reg := fun b s => P1675.cadlag_val (path (nd v b)) s
  refine ⟨fun b p s t hp ht h0 h h' hh hlt hle => ?_, fun b p s t₀ t hp ht h01 h h1 h2 => ?_, fun b p s t hp ht => by cases node hp; exact H.pos b s t ht⟩
  · cases node hp
    set f := sideVal (path (nd v b)) s with hf
    obtain ⟨g, g1, g2, g3⟩ : ∃ g : ℚ, h < g ∧ (g : ℝ) < h' ∧ f 0 ≠ g := by
      obtain ⟨g, g1, g2⟩ := exists_rat_btwn hlt
      obtain ⟨g', g3, g4⟩ := exists_rat_btwn g2
      by_cases e : f 0 = g
      · exact ⟨g', g1.trans g3, g4, e ▸ g3.ne⟩
      · exact ⟨g, g1, g2, e⟩
    have hg0 : 0 < g := by exact_mod_cast hh.trans_lt g1
    have miss : ∀ r ≤ t.1, ¬ Val f r g := fun r hr => by
      rcases eq_or_lt_of_le (zero_le (a := r)) with e | e
      · rw [← e]; rintro (h | h)
        · exact g3 h
        · rw [leftLim_zero] at h; exact g3 h
      · exact H.miss b s r (lt_of_le_of_lt (by exact_mod_cast hr) ht) e g hg0
    have hval : (g : ℝ) < if t.2 then f t.1 else Function.leftLim f t.1 := g2.trans_le hle
    refine ⟨g, ⟨g1, g2⟩, ?_⟩
    rcases last_below (reg b s) h0 hval miss with h3 | ⟨σ, h3, h4, h5, h6, h7, h8⟩
    · exact .inl h3
    · have hd : 0 < f σ - Function.leftLim f σ := by linarith
      obtain ⟨n, hn⟩ := kid_of F (b := b) (s := s) (τ := σ) (lt_of_le_of_lt (by exact_mod_cast h4) ht) hd.ne'
      rw [← hf, decide_eq_true hd, abs_of_pos hd] at hn
      exact .inr ⟨n, σ, _, hn, h5, by rw [sub_sub_cancel]; exact h6, h7, h8⟩
  · cases node hp
    set f := sideVal (path (nd v b)) s with hf
    obtain ⟨g, g1, g2⟩ := exists_rat_btwn h1
    have hne : (lset f (t₀, true) t).Nonempty :=
      ⟨_, .inl ⟨t₀, le_rfl, h01.elim (fun h => (show t₀ < t.1 from h).le) fun h => (show t₀ = t.1 from h.1).le, fun e => h01.elim (fun h => absurd e (ne_of_lt h)) fun h => h.2 rfl, rfl⟩⟩
    have hval : ∀ x ∈ lset f (t₀, true) t, 0 < x := by
      rintro x (⟨r, -, h4, -, rfl⟩ | ⟨h3, -⟩)
      · exact H.pos b s r (lt_of_le_of_lt (by exact_mod_cast h4) ht)
      · cases h3
    have hg0 : 0 < g := by exact_mod_cast (Real.sInf_nonneg fun x hx => (hval x hx).le : 0 ≤ sInf (lset f (t₀, true) t)).trans_lt g1
    obtain ⟨x, hx, hxg⟩ := exists_lt_of_csInf_lt hne g1
    obtain ⟨r, h3, h4, h5, rfl⟩ | ⟨h3, -⟩ := hx
    swap
    · cases h3
    obtain ⟨ρ, k1, k2, k3, k4, k5⟩ := first_below (reg b s) (g2.trans h2) h3 hxg fun u u1 u2 =>
      H.miss b s u (lt_of_le_of_lt (by exact_mod_cast u2.trans h4) ht) (zero_le.trans_lt u1) g hg0
    have hd : f ρ - Function.leftLim f ρ < 0 := by linarith
    obtain ⟨n, hn⟩ := kid_of F (b := b) (s := s) (τ := ρ) (lt_of_le_of_lt (by exact_mod_cast k2.trans h4) ht) hd.ne
    rw [← hf, decide_eq_false (not_lt.2 hd.le)] at hn
    refine ⟨n, ρ, _, hn, k1, ?_, k3.trans g2, k3.trans_le (le_csInf ⟨_, .inl ⟨t₀, le_rfl, k1.le, fun e => absurd e k1.ne, rfl⟩⟩ ?_)⟩
    · rcases (k2.trans h4).lt_or_eq with e | e
      · exact .inl e
      · exact .inr ⟨e, fun _ => h5 (le_antisymm h4 (e ▸ k2))⟩
    · rintro x (⟨u, u1, u2, u3, rfl⟩ | ⟨u1, -⟩)
      · exact k5 u u1 (lt_of_le_of_ne u2 fun e => by cases u3 e)
      · cases u1

end CriticalFK.P2186
#print axioms CriticalFK.P2186.sides_of
