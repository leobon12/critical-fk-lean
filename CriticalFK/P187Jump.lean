import CriticalFK.P187Same

/-! The state just before a negative jump. -/
noncomputable section
open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal Classical
namespace CriticalFK.P187
open S08 S09 P165

variable {U : Ultrafilter ℕ} {P : ℕ → ℝ} {b : ℕ → SideLengths}
  {H : ℝ≥0} {l : ℕ → ℝ≥0 ≃o ℝ≥0} {D : Type} {β : S07.Branch D} {r : ℕ → OccurrenceReadout}

/-- Shortly before a real time there is no big bridge. -/
lemma no_big (F : FR U P b r β H l) {t : ℝ≥0} (ht0 : 0 < t) {A : ℝ} (hA : 0 < A) :
    ∃ q : ℚ, ∀ I, At U P H l I t false → (∀ᶠ n in U, Alive (b n) (r n).word (I n)) →
      ∀ᶠ n in U, count (P n) (Real.toNNReal q) ≤ I n ∧
        ∀ m, count (P n) (Real.toNNReal q) ≤ m → m < I n → ¬ Big (r n).word (A * P n) m := by
  set v := S07.branchPath β
  have h1 : ∀ᶠ c in 𝓝[<] t, ∀ s : F14.Side,
      |S07.sidePath v (cs s) c - S07.sideLeft v (cs s) t| < A / 4 := by
    have h2 : ∀ s : F14.Side, ∀ᶠ c in 𝓝[<] t,
        |S07.sidePath v (cs s) c - S07.sideLeft v (cs s) t| < A / 4 := fun s =>
      (Metric.tendsto_nhds.1 (P183.tendsto_sideLeft v (cs s) t)) (A / 4) (by positivity)
    filter_upwards [h2 .left, h2 .right] with c e1 e2 s
    cases s
    · exact e1
    · exact e2
  obtain ⟨u, hu, hsub⟩ := (mem_nhdsLT_iff_exists_Ioo_subset' ht0).1 h1
  obtain ⟨q, -, hq1, hq2⟩ := (NNReal.lt_iff_exists_rat_btwn _ _).1 (show u < t from hu)
  refine ⟨q, fun I hI hal => ?_⟩
  obtain ⟨p', hj⟩ := at_rat F (hq2.trans hI.1)
  refine ((le_of_clock hq2 hj.2.1 hI.2.1).mono fun n hn => hn.le).and ?_
  have key := forall_between (U := U) (i := fun n => count (P n) (Real.toNNReal q)) (j := I)
    (C := fun n m => m < I n → ¬ Big (r n).word (A * P n) m) (fun m hm => ?_)
  · filter_upwards [key] with n hn m h1 h2 using hn m h1 h2.le h2
  have hm' : ∀ᶠ n in U, count (P n) (Real.toNNReal q) ≤ m n ∧ m n + 1 ≤ I n ∧
      Big (r n).word (A * P n) (m n) := by
    filter_upwards [hm] with n hn
    obtain ⟨h1, -, h2⟩ := hn
    push Not at h2
    exact ⟨h1, h2.1, h2.2⟩
  obtain ⟨t₁, p₁, A1, B1⟩ := exists_at_le (i := fun n => m n + 1) hI (hm'.mono fun n hn => hn.2.1)
  obtain ⟨t₀, p₀, A0, B0⟩ := exists_at_le (i := m) hI
    (hm'.mono fun n hn => (Nat.le_succ _).trans hn.2.1)
  obtain rfl : t₀ = t₁ := tendsto_nhds_unique (next_time F A0.1 A0.2.1) A1.2.1
  have hqt : u < t₀ := by
    refine hq1.trans_le ?_
    rcases at_before hj A0 (hm'.mono fun n hn => hn.1) with h | h
    exacts [h.le, h.1.le]
  have hval : ∀ px s, Before t₀ px t false →
      |stateHeight v (cs s) t₀ px - S07.sideLeft v (cs s) t| ≤ A / 4 := by
    intro px s hB
    rcases hB with h | ⟨rfl, h⟩
    · cases px with
      | true => simpa [stateHeight] using (hsub ⟨hqt, h⟩ s).le
      | false =>
        have : (𝓝[<] t₀).NeBot := nhdsLT_neBot_of_exists_lt ⟨u, hqt⟩
        simp only [stateHeight, Bool.false_eq_true, ite_false]
        refine le_of_tendsto ((P183.tendsto_sideLeft v (cs s) t₀).sub_const _).abs ?_
        filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (Ioi_mem_nhds hqt)]
          with c e3 e4
        exact (hsub ⟨e4, (show c < t₀ from e3).trans h⟩ s).le
    · have : px = false := by
        by_contra h'; have := h (by simpa using h'); simp at this
      simp [this, stateHeight]; positivity
  obtain ⟨s, hs⟩ : ∃ s : F14.Side, ∀ᶠ n in U, A ≤ sd (P n) (b n) (r n).word s (m n) -
      sd (P n) (b n) (r n).word s (m n + 1) := by
    have h2 : ∀ᶠ n in U, (A ≤ sd (P n) (b n) (r n).word .left (m n) -
        sd (P n) (b n) (r n).word .left (m n + 1)) ∨ (A ≤ sd (P n) (b n) (r n).word .right (m n) -
        sd (P n) (b n) (r n).word .right (m n + 1)) := by
      filter_upwards [hm', hal] with n ⟨_, h3, s, j, h4, h5⟩ h6
      have hP : 0 < P n := zero_lt_one.trans (F.one n)
      obtain ⟨c, c', a, e1, e2, e3, e4⟩ := alive_succ (alive_mono h3 h6)
      obtain rfl : a = .bridge s j := Option.some.inj (e2.symm.trans h4)
      have h7 := step_get e4 s
      rw [ht_eq e1, ht_eq e3] at h7
      simp only [F14.Step.side, F14.Step.increment, ite_true] at h7
      have h8 : A ≤ sd (P n) (b n) (r n).word s (m n) - sd (P n) (b n) (r n).word s (m n + 1) := by
        rw [sd, sd, ← sub_div, le_div_iff₀ hP]
        have : (ht (b n) (r n).word s (m n + 1) : ℝ) = ht (b n) (r n).word s (m n) + (-j - 2) := by
          exact_mod_cast h7
        linarith
      cases s
      · exact Or.inl h8
      · exact Or.inr h8
    rcases Ultrafilter.eventually_or.1 h2 with h | h
    exacts [⟨_, h⟩, ⟨_, h⟩]
  have h3 := ge_of_tendsto ((F.at_limit A0 s).sub (F.at_limit A1 s)) hs
  have h4 := abs_le.1 (hval p₀ s B0)
  have h5 := abs_le.1 (hval p₁ s B1)
  linarith [h4.2, h5.1]

/-- Same vertex at the state just before a negative jump. -/
theorem same_jump (G : Hyp U P b r β H l) {I : ℕ → ℕ} {o o' : ℕ → F14.Occurrence}
    {t : ℝ≥0} {a a₁ a₂ : F14.Side} {h₁ h₂ : ℝ}
    (hJ : At U P H l (fun n => I n + 1) t true)
    (hjump : S07.sidePath (S07.branchPath β) (cs a) t < S07.sideLeft (S07.branchPath β) (cs a) t)
    (L₁ : Loc U P b r H l I o t false a₁ h₁) (L₂ : Loc U P b r H l I o' t false a₂ h₂)
    (hv : ∀ᶠ n in U, (r n).vertex (I n) (o n) = (r n).vertex (I n) (o' n)) :
    Bstate β (cs a₁) t false h₁ = Bstate β (cs a₂) t false h₂ := by
  have F := G.F
  have hP : ∀ n, 0 < P n := fun n => zero_lt_one.trans (F.one n)
  have hI := L₁.1
  have h1P := inv_zero F
  by_cases c₁ : h₁ < stateHeight (S07.branchPath β) (cs a₁) t false ∧
      h₁ < S07.sidePath (S07.branchPath β) (cs a₁) t
  · exact same_persist G L₁ L₂ hv c₁.1 c₁.2
  by_cases c₂ : h₂ < stateHeight (S07.branchPath β) (cs a₂) t false ∧
      h₂ < S07.sidePath (S07.branchPath β) (cs a₂) t
  · exact (same_persist G L₂ L₁ (hv.mono fun n hn => hn.symm) c₂.1 c₂.2).symm
  have hstate : ∀ a, stateHeight (S07.branchPath β) (cs a) t false =
      S07.sideLeft (S07.branchPath β) (cs a) t := fun a => by simp [stateHeight]
  have hpost : ∀ a, stateHeight (S07.branchPath β) (cs a) t true =
      S07.sidePath (S07.branchPath β) (cs a) t := fun a => by simp [stateHeight]
  have trunk_of : ∀ {o a₀ h₀}, Loc U P b r H l I o t false a₀ h₀ →
      ¬ (h₀ < stateHeight (S07.branchPath β) (cs a₀) t false ∧
        h₀ < S07.sidePath (S07.branchPath β) (cs a₀) t) →
      h₀ ≤ S07.sidePath (S07.branchPath β) (cs a₀) t →
      Bstate β (cs a₀) t false h₀ = β.exploration.geometry.trunk t := by
    intro o a₀ h₀ L hn hle
    have hR := (L.range F).2
    rcases lt_or_eq_of_le hR with h | h
    · have h3 : S07.sidePath (S07.branchPath β) (cs a₀) t ≤ h₀ := not_lt.1 fun h4 => hn ⟨h, h4⟩
      obtain rfl := le_antisymm hle h3
      exact sink F G.hb hI hJ a₀ (by rw [← hstate]; exact hR)
    · rw [h]; exact tip F G.hb hI a₀
  have halJ : ∀ᶠ n in U, Alive (b n) (r n).word (I n + 1) := by
    obtain ⟨H', e1, e2⟩ := exists_between hJ.1
    filter_upwards [G.hal H' e2, hJ.2.1.eventually (gt_mem_nhds e1)] with n h1 h2 using h1 _ h2.le
  by_cases hs : ∀ᶠ n in U, ∃ q, ValidOccurrence (b n) (r n) (I n + 1) q ∧
      (r n).vertex (I n + 1) q = (r n).vertex (I n) (o n)
  · -- the vertex is retained
    have ret : ∀ {o : ℕ → F14.Occurrence} {a₀ h₀}, Loc U P b r H l I o t false a₀ h₀ →
        (∀ᶠ n in U, ∃ q, ValidOccurrence (b n) (r n) (I n + 1) q ∧
          (r n).vertex (I n + 1) q = (r n).vertex (I n) (o n)) →
        h₀ ≤ S07.sidePath (S07.branchPath β) (cs a₀) t := by
      intro o a₀ h₀ L hs
      have h1 := (F.at_limit hJ a₀).add h1P
      rw [add_zero, hpost] at h1
      refine le_of_tendsto_of_tendsto L.2.2 h1 ?_
      filter_upwards [halJ, L.2.1, hs] with n h2 h3 ⟨q, h4, h5⟩
      obtain ⟨c, c', act, e1, e2, e3, e4⟩ := alive_succ h2
      have h6 := (valid_iff.1 h3.1).2
      rw [← ht_eq e1] at h6
      have h6 : (o n).height ≤ c.get (o n).side := by exact_mod_cast h6
      have h7 : (o n).height ≤ c'.get a₀ + 1 := by
        cases hn : nextOccurrence c act (o n) with
        | none => exact absurd h5 (((G.hr n).2.1 _ c act (o n) e1 e2
            (valid_get.2 h6)).2 hn _ (Nat.lt_succ_self _) q h4)
        | some q =>
          rw [← h3.2]
          rcases next_some e4 h6 hn with ⟨-, h⟩ | ⟨-, h⟩ <;> omega
      rw [sd, ← add_div, ← ht_eq e3]
      exact div_le_div_of_nonneg_right (by exact_mod_cast h7) (hP n).le
    rw [trunk_of L₁ c₁ (ret L₁ hs), trunk_of L₂ c₂ (ret L₂ (by
      filter_upwards [hs, hv] with n ⟨q, h1, h2⟩ h3 using ⟨q, h1, h2.trans h3⟩))]
  -- the vertex is detached
  have hs := Ultrafilter.eventually_not.2 hs
  set v := S07.branchPath β
  set Δ := S07.sideLeft v (cs a) t - S07.sidePath v (cs a) t with hΔ
  have hΔ0 : 0 < Δ := sub_pos.2 hjump
  have limL := F.at_limit hI a
  have limR := F.at_limit hJ a
  rw [hstate] at limL
  rw [hpost] at limR
  let j : ℕ → ℕ := fun n =>
    (ht (b n) (r n).word a (I n) - ht (b n) (r n).word a (I n + 1) - 2).toNat
  have base : ∀ᶠ n in U, ∃ c, beforeLengths (b n) (r n).word (I n) = some c ∧
      (r n).word (I n) = some (.bridge a (j n)) ∧ (j n : ℤ) + 2 =
        ht (b n) (r n).word a (I n) - ht (b n) (r n).word a (I n + 1) ∧
      (o n).side = a ∧ (o' n).side = a ∧ c.get a - j n ≤ (o n).height ∧
      c.get a - j n ≤ (o' n).height ∧ (o n).height ≤ c.get a ∧ (o' n).height ≤ c.get a ∧
      j n + 2 ≤ c.get a := by
    filter_upwards [halJ, hs, L₁.2.1, L₂.2.1, hv, (limL.sub limR).eventually
      (lt_mem_nhds (half_lt_self hΔ0)), (h1P.const_mul 2).eventually
      (gt_mem_nhds (show 2 * (0 : ℝ) < Δ / 2 by simpa using hΔ0))] with n h2 h3 h4 h5 h6 h7 h8
    obtain ⟨c, c', act, e1, e2, e3, e4⟩ := alive_succ h2
    have h9 : (2 : ℝ) < ht (b n) (r n).word a (I n) - ht (b n) (r n).word a (I n + 1) := by
      have := h8.trans h7
      rw [sd, sd, ← sub_div, mul_one_div, div_lt_div_iff_of_pos_right (hP n)] at this
      exact this
    have h9 : 2 < ht (b n) (r n).word a (I n) - ht (b n) (r n).word a (I n + 1) := by
      exact_mod_cast h9
    have h10 := h9
    rw [← ht_eq e1, ← ht_eq e3] at h10
    obtain ⟨j', rfl, hj'⟩ := drop_bridge (s := a) e4 (by omega)
    have hjj : j n = j' := by
      simp only [j]; rw [← ht_eq e1, ← ht_eq e3]; omega
    have fin : ∀ x : F14.Occurrence, ValidOccurrence (b n) (r n) (I n) x →
        (r n).vertex (I n) x = (r n).vertex (I n) (o n) →
        x.side = a ∧ c.get a - j' ≤ x.height ∧ x.height ≤ c.get a := by
      intro x hx hxo
      have h6 := (valid_iff.1 hx).2
      rw [← ht_eq e1] at h6
      have h6 : x.height ≤ c.get x.side := by exact_mod_cast h6
      cases hn : nextOccurrence c (.bridge a j') x with
      | some q =>
        refine absurd ⟨q, ?_, ?_⟩ h3
        · refine valid_iff.2 ⟨h2, ?_⟩
          rw [← ht_eq e3]
          rcases next_some e4 h6 hn with ⟨rfl, h⟩ | ⟨rfl, h⟩
          · exact_mod_cast h
          · exact le_rfl
        · rw [← hxo]
          exact ((G.hr n).2.1 _ c _ x e1 e2 (valid_get.2 h6)).1 q hn
      | none =>
        obtain ⟨k, k1, k2, k3⟩ := next_none e4 hn
        injection k1 with k4 k5
        subst k5
        rw [← k4] at k3 h6
        exact ⟨k4.symm, k3, h6⟩
    have f1 := fin _ h4.1 rfl
    have f2 := fin _ h5.1 h6.symm
    refine ⟨c, e1, by rw [hjj]; exact e2, ?_, f1.1, f2.1, by rw [hjj]; exact f1.2.1,
      by rw [hjj]; exact f2.2.1, f1.2.2, f2.2.2, by omega⟩
    rw [hjj, ← ht_eq e1, ← ht_eq e3]; omega
  obtain ⟨rfl, rfl⟩ : a₁ = a ∧ a₂ = a := by
    obtain ⟨n, ⟨c, h1⟩, h2, h3⟩ := (base.and (L₁.2.1.and L₂.2.1)).exists
    exact ⟨h2.2.symm.trans h1.2.2.2.1, h3.2.symm.trans h1.2.2.2.2.1⟩
  have dj : Tendsto (fun n => (j n : ℝ) / P n) U (𝓝 Δ) := by
    have := (limL.sub limR).sub (h1P.const_mul 2)
    rw [mul_zero, sub_zero] at this
    refine this.congr' ?_
    filter_upwards [base] with n ⟨c, h1⟩
    have h2 : (j n : ℝ) + 2 = ht (b n) (r n).word a₂ (I n) - ht (b n) (r n).word a₂ (I n + 1) := by
      exact_mod_cast h1.2.2.1
    rw [sd, sd, ← sub_div, ← h2]; ring
  let x : (ℕ → F14.Occurrence) → ℕ → ℕ := fun o n =>
    (ht (b n) (r n).word a₂ (I n)).toNat - (o n).height
  have dx : ∀ {o : ℕ → F14.Occurrence} {h₀}, Loc U P b r H l I o t false a₂ h₀ →
      Tendsto (fun n => (x o n : ℝ) / P n) U (𝓝 (S07.sideLeft v (cs a₂) t - h₀)) := by
    intro o h₀ L
    refine (limL.sub L.2.2).congr' ?_
    filter_upwards [L.2.1] with n h1
    have h2 := (valid_iff.1 h1.1).2
    rw [h1.2] at h2
    have h3 : ((x o n : ℕ) : ℤ) = ht (b n) (r n).word a₂ (I n) - (o n).height := by
      simp only [x]; omega
    have h3 : (x o n : ℝ) = ht (b n) (r n).word a₂ (I n) - (o n).height := by exact_mod_cast h3
    rw [h3, sd, sub_div]
  obtain ⟨A, hA0, hA⟩ := exists_rat_btwn hΔ0
  have hA0' : (0 : ℚ) < A := by exact_mod_cast hA0
  obtain ⟨q₁, hq₁⟩ := no_big F (hI.pos rfl) hA0
  obtain ⟨q₂, -, hq₂, hq₂'⟩ := (NNReal.lt_iff_exists_rat_btwn _ _).1 hI.1
  obtain ⟨p₂, hat₂⟩ := at_rat F hq₂'
  have hbig := hq₁ I hI (halJ.mono fun n hn => alive_mono (Nat.le_succ _) hn)
  have hcyc := cyc_limit hP dj (dx L₁) (dx L₂) (fun ε hε => by
    filter_upwards [base, hv, halJ, hbig, G.dp q₁ q₂ A hA0' ε hε,
      le_of_clock hq₂ hI.2.1 hat₂.2.1, dj.eventually (lt_mem_nhds hA),
      dj.eventually (lt_mem_nhds hΔ0)] with n ⟨c, h1⟩ h2 h3 h4 h5 h6 h7 h8
    obtain ⟨e1, e2, e3, e4, e5, e6, e7, e8, e9, e10⟩ := h1
    have hx1 : x o n = c.get a₂ - (o n).height := by simp only [x]; rw [← ht_eq e1]; rfl
    have hx2 : x o' n = c.get a₂ - (o' n).height := by simp only [x]; rw [← ht_eq e1]; rfl
    have hj0 : 0 < j n := by
      by_contra h
      rw [Nat.eq_zero_of_not_pos h] at h8; simp at h8
    obtain ⟨E, hE⟩ := G.pe n (I n) a₂ (j n) h3 e2
    refine ⟨hj0, by omega, by omega, E, ?_, ?_⟩
    · rw [hx1, hx2]
      refine ((G.hr n).2.2.2 (I n) c a₂ (j n) ⟨j n, E⟩ e1 e2 hE _ _ e6 e8 e7 e9).1 ?_
      have e : ∀ x : F14.Occurrence, x.side = a₂ → (⟨a₂, x.height⟩ : F14.Occurrence) = x := by
        rintro ⟨s, k⟩ rfl; rfl
      rw [e _ e4, e _ e5]; exact h2
    · refine h5 (I n) ⟨h4.1, h6, ⟨a₂, j n, e2, ?_⟩, h4.2⟩ h3 _ hE
      rw [lt_div_iff₀ (hP n)] at h7
      exact h7.le)
  have hlow : ∀ {o : ℕ → F14.Occurrence} {h₀}, Loc U P b r H l I o t false a₂ h₀ →
      (∀ᶠ n in U, x o n ≤ j n) → S07.sidePath v (cs a₂) t ≤ h₀ := by
    intro o h₀ L h
    have := le_of_tendsto_of_tendsto (dx L) dj (h.mono fun n hn =>
      div_le_div_of_nonneg_right (by exact_mod_cast hn) (hP n).le)
    linarith
  have l1 := hlow L₁ (by
    filter_upwards [base] with n ⟨c, e1, e2, e3, e4, e5, e6, e7, e8, e9, e10⟩
    have : x o n = c.get a₂ - (o n).height := by simp only [x]; rw [← ht_eq e1]; rfl
    omega)
  have l2 := hlow L₂ (by
    filter_upwards [base] with n ⟨c, e1, e2, e3, e4, e5, e6, e7, e8, e9, e10⟩
    have : x o' n = c.get a₂ - (o' n).height := by simp only [x]; rw [← ht_eq e1]; rfl
    omega)
  have u1 := (L₁.range F).2
  have u2 := (L₂.range F).2
  have tipI := tip F G.hb hI a₂
  have low := sink F G.hb hI hJ a₂ hjump.le
  rw [hstate] at u1 u2 tipI
  rcases hcyc with h | h
  · rw [show h₁ = h₂ by linarith]
  · rcases le_abs.1 h with h | h
    · rw [show h₁ = S07.sidePath v (cs a₂) t by linarith,
        show h₂ = S07.sideLeft v (cs a₂) t by linarith, low, tipI]
    · rw [show h₂ = S07.sidePath v (cs a₂) t by linarith,
        show h₁ = S07.sideLeft v (cs a₂) t by linarith, low, tipI]

end CriticalFK.P187
