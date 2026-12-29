import CriticalFK.P2065Event
import CriticalFK.P2065Coins
import CriticalFK.P505Measurable

/-! P2065: for a fixed disk the word of the targeted exploration with a list of coins has at most the law of the word of the peeling with the signs of the
loops. -/
noncomputable section
open Set MeasureTheory
open scoped Classical ENNReal
namespace CriticalFK.P2065
open I01 S03 S08 S48 P490 P656 P659 F14 P1498

variable {k : ℕ} {M : ST1.F (ST4.size k)}

theorem wd_measurable (m : ST1.MarkTriple (ST1.representative M).1.val) (f : ℕ) (z : PeelState (ST1.representative M)) (w : List Step) :
    MeasurableSet {s | wd m (seedOf s) f z = w} := by
  have h := (P505.peelTrace_measurable (k := k) (⟨M, m⟩ : ST1.Sample (ST4.size k)) f z).comp seedOf_measurable
  exact h (MeasurableSpace.measurableSet_top (s := {L : List (PeelEvent (ST1.representative M)) | L.map (·.step) = w}))

/-- The words of the targeted exploration. -/
def tw (n : ℕ) (T : Filling) (x : ℕ) (c : List Bool) : List Step := (targetedSteps n T x c).1.map Prod.fst

/-- A step is possible with the coin `σ`. -/
def Can (T : Filling) (x : ℕ) (σ : Bool) (g : Step) (C N : Filling) (y : ℕ) : Prop := TargetSplit T σ x g C N ∧ slotDestination T.1 x [g] = some (1, y)

theorem tw_none {n : ℕ} {T : Filling} {x : ℕ} {c : List Bool} (h : ¬ ∃ g C N y, Can T x (c.headD false) g C N y) : tw n T x c = [] := by
  cases n with
  | zero => rfl
  | succ n =>
    unfold tw targetedSteps
    split_ifs with h1
    · dsimp only
      split
      · rename_i y hy
        exact absurd ⟨_, _, _, y, h1.choose_spec, hy⟩ h
      · rfl
    · rfl

theorem tw_cons {n : ℕ} {T C N : Filling} {x y : ℕ} {c : List Bool} {g : Step} (h : Can T x (c.headD false) g C N y) :
    tw (n+1) T x c = g :: tw n N y (c.drop (uses g)) := by
  unfold tw; rw [steps_split h.1 h.2]; rfl

theorem side_sd (s : Side) : ∃ σ, s = sd σ := by cases s; exacts [⟨false, rfl⟩, ⟨true, rfl⟩]

theorem sd_inj {a b : Bool} (h : sd a = sd b) : a = b := by cases a <;> cases b <;> first | rfl | cases h

section step
variable {m : ST1.MarkTriple (ST1.representative M).1.val} {z : PeelState (ST1.representative M)} {F : Filling}
  {r : DiskDart F.2 ≃ DiskDart z.disk.filling.2}

theorem wd_stop (hl : Located z.disk) (hr : Rooted z F r) {u : Seeds} {σ : Bool} (hσ : rootCoin (sam m u) (atRoot z.disk F r) = sd σ) (f : ℕ)
    (h : ¬ ∃ g C N y, Can F (z.frame.lengths.left + 1) σ g C N y) : wd m u f z = [] := by
  refine wd_none ?_
  rintro ⟨a, ha⟩
  obtain ⟨N, h1, h2⟩ := step_of hl hr ha hσ
  exact h ⟨_, _, _, _, h1, h2⟩

/-- The state behind an admissible step, the same for all seeds with the same coin; behind a ring the steps do not see the sign of the ring. -/
theorem wd_go (hl : Located z.disk) (hv : z.Valid) (hr : Rooted z F r) {f : ℕ} (hf : Fintype.card (DiskDart F.2) < f + 1) {σ : Bool} {g : Step}
    {C N : Filling} {y : ℕ} (h : Can F (z.frame.lengths.left + 1) σ g C N y) :
    ∃ z' : PeelState (ST1.representative M), z'.Valid ∧ Located z'.disk ∧ (∃ r', Rooted z' N r') ∧ z'.frame.lengths.left + 1 = y ∧
      Fintype.card (DiskDart N.2) < f ∧
      (∀ u, ((∃ s j, g = .bridge s j) ∨ loopSign u (rk (atRoot z.disk F r)) = σ) → wd m u (f+1) z = g :: wd m u f z') ∧
      ((∃ s q, g = .face s q) → ∀ s b, wd m (seedOf (Function.update s (rk (atRoot z.disk F r)) b)) f z' = wd m (seedOf s) f z') := by
  obtain ⟨hA, hs, c, hc⟩ := attach_of (hr.per.trans (valid_perimeter hv)) h.1 h.2
  have hy : c.left + 1 = y := by
    have := dest_of hc (hr.per.trans (valid_perimeter hv))
    rw [h.2] at this
    exact (congrArg Prod.snd (Option.some.inj this)).symm
  have hcard : Fintype.card (DiskDart F.2) = Fintype.card (DiskDart z.disk.filling.2) := Fintype.card_congr r
  have fit : P480.Fits (rootCoin (sam m (seedOf fun _ => σ)) (atRoot z.disk F r)) g := by
    rcases g with ⟨s, j⟩ | ⟨s, q⟩
    · trivial
    · rw [face_coin hl hv hr hA, sign_seedOf]; exact hs
  obtain ⟨a, ha, h1, h2, r', h3⟩ := event_of hl hv hr hA hc fit
  have hN : Fintype.card (DiskDart N.2) = Fintype.card (DiskDart a.after.disk.filling.2) := Fintype.card_congr r'
  have hsm := event_smaller ha
  dsimp only at hsm
  refine ⟨a.after, ha.2.1, (event_located hl ha).2, ⟨r', h3⟩, by rw [h2, hy], by omega, fun u hu => ?_, ?_⟩
  · have ha' : IsPeelEvent (sam m u) z a := event_transfer hl hr ha (by
      rw [h1, sign_seedOf]
      exact hu.imp id Eq.symm)
    rw [wd_event hl ha' (by omega), h1]
  · rintro ⟨s, q, hg⟩ w b
    refine wd_congr ha.2.1 ha.2.1 (event_located hl ha).2 (event_located hl ha).2 (by omega) (by omega) (state_refl fun d => ?_) rfl
    cases hd : a.after.disk.dart d with
    | inr _ => rfl
    | inl t =>
      have := after_off hl hr ha (h1.trans hg) d hd
      change sd (loopSign _ _) = sd (loopSign _ _)
      dsimp only at this ⊢
      rw [sign_seedOf, sign_seedOf, Function.update_of_ne this]

end step

/-- **The word law of a fixed disk.** -/
theorem word_law (m : ST1.MarkTriple (ST1.representative M).1.val) (f : ℕ) : ∀ (z : PeelState (ST1.representative M)) (F : Filling)
    (r : DiskDart F.2 ≃ DiskDart z.disk.filling.2) (n l : ℕ), z.Valid → Located z.disk → Rooted z F r → Fintype.card (DiskDart F.2) < f →
    Fintype.card (DiskDart F.2) < n → diskLoops F.2 ≤ l → ∀ w,
    tape l {c | tw n F (z.frame.lengths.left + 1) c = w} ≤ signLaw {s | wd m (seedOf s) f z = w} := by
  induction f with
  | zero => intro z F r n l _ _ _ hf; omega
  | succ f ih =>
    intro z F r n l hv hl hr hf hn hL w
    obtain ⟨n, rfl⟩ : ∃ n', n = n' + 1 := ⟨n - 1, by omega⟩
    set x := z.frame.lengths.left + 1 with hx
    set i := rk (atRoot z.disk F r) with hi
    by_cases hB : ∃ s j C N y, Can F x false (.bridge s j) C N y
    · obtain ⟨s, j, C, N, y, h⟩ := hB
      obtain ⟨z', h1, h2, ⟨r', h3⟩, h4, h5, h6, -⟩ := wd_go (m := m) hl hv hr hf h
      have hstat := (split_stats (T := F.2) (N := N.2) h.1).1
      have hE := (split_stats (T := F.2) (N := N.2) h.1).2.2
      have hall : ∀ σ, Can F x σ (.bridge s j) C N y := fun σ => ⟨by cases s <;> exact h.1, h.2⟩
      have e1 : ∀ c, tw (n+1) F x c = .bridge s j :: tw n N y c := fun c => tw_cons (hall _)
      have e2 : ∀ q, wd m (seedOf q) (f+1) z = .bridge s j :: wd m (seedOf q) f z' := fun q => h6 _ (.inl ⟨s, j, rfl⟩)
      simp only [e1, e2]
      refine cons_le _ _ _ _ (fun w' => ?_) _ w
      have hdN := card_darts N.2
      have hdF := card_darts F.2
      rw [Nat.card_eq_fintype_card] at hdN hdF
      have := ih z' N r' n l h1 h2 h3 h5 (by omega) (by rw [hstat] at hL; omega) w'
      rw [h4] at this
      exact this
    · have hB' : ∀ σ s j C N y, ¬ Can F x σ (.bridge s j) C N y := fun σ s j C N y h => hB ⟨s, j, C, N, y, by cases s <;> exact h.1, h.2⟩
      by_cases hS : ∃ σ g C N y, Can F x σ g C N y
      · obtain ⟨σ₀, g₀, C₀, N₀, y₀, h₀⟩ := hS
        have hface : ∃ s q, g₀ = .face s q := by
          rcases g₀ with ⟨s, j⟩ | ⟨s, q⟩
          · exact absurd h₀ (hB' _ _ _ _ _ _)
          · exact ⟨s, q, rfl⟩
        obtain ⟨s₀, q₀, rfl⟩ := hface
        have hcoin : ∀ u, rootCoin (sam m u) (atRoot z.disk F r) = sd (loopSign u i) :=
          face_coin hl hv hr (attach_of (hr.per.trans (valid_perimeter hv)) h₀.1 h₀.2).1
        obtain ⟨l, rfl⟩ : ∃ l', l = l' + 1 := by
          have := (split_stats (T := F.2) (N := N₀.2) h₀.1).1
          simp only [uses] at this
          exact ⟨l - 1, by omega⟩
        have key : ∀ b, tape l {c | tw (n+1) F x (b :: c) = w} ≤ signLaw {s | wd m (seedOf (Function.update s i b)) (f+1) z = w} := by
          intro b
          have hb : ∀ s, loopSign (seedOf (Function.update s i b)) i = b := fun s => by rw [sign_seedOf, Function.update_self]
          by_cases hC : ∃ g C N y, Can F x b g C N y
          · obtain ⟨g, C, N, y, h⟩ := hC
            have hg : ∃ s q, g = .face s q := by
              rcases g with ⟨s, j⟩ | ⟨s, q⟩
              · exact absurd h (hB' _ _ _ _ _ _)
              · exact ⟨s, q, rfl⟩
            obtain ⟨z', h1, h2, ⟨r', h3⟩, h4, h5, h6, h7⟩ := wd_go (m := m) hl hv hr hf h
            have hu : uses g = 1 := by obtain ⟨s, q, rfl⟩ := hg; rfl
            have hstat := (split_stats (T := F.2) (N := N.2) h.1).1
            have hE := (split_stats (T := F.2) (N := N.2) h.1).2.2
            have e1 : ∀ c, tw (n+1) F x (b :: c) = g :: tw n N y c := fun c => by rw [tw_cons (c := b :: c) h, hu]; rfl
            have e2 : ∀ s, wd m (seedOf (Function.update s i b)) (f+1) z = g :: wd m (seedOf s) f z' := fun s => by
              rw [h6 _ (.inr (hb s)), h7 hg]
            simp only [e1, e2]
            refine cons_le _ _ _ _ (fun w' => ?_) _ w
            have hdN := card_darts N.2
            have hdF := card_darts F.2
            rw [Nat.card_eq_fintype_card] at hdN hdF
            have := ih z' N r' n l h1 h2 h3 h5 (by omega) (by rw [hstat, hu] at hL; omega) w'
            rw [h4] at this
            exact this
          · have e1 : ∀ c, tw (n+1) F x (b :: c) = [] := fun c => tw_none hC
            have e2 : ∀ s, wd m (seedOf (Function.update s i b)) (f+1) z = [] := fun s => wd_stop hl hr (by rw [hcoin, hb]) _ hC
            simp only [e1, e2]
            by_cases hw : [] = w <;> simp [hw]
        rw [tape_split, sign_split i (wd_measurable m (f+1) z w)]
        exact add_le_add (mul_le_mul_right (key false) _) (mul_le_mul_right (key true) _)
      · have hS' : ∀ σ, ¬ ∃ g C N y, Can F x σ g C N y := fun σ ⟨g, C, N, y, h⟩ => hS ⟨σ, g, C, N, y, h⟩
        have e1 : ∀ c, tw (n+1) F x c = [] := fun c => tw_none (hS' _)
        have e2 : ∀ s, wd m (seedOf s) (f+1) z = [] := fun s => by
          obtain ⟨σ, hσ⟩ := side_sd (rootCoin (sam m (seedOf s)) (atRoot z.disk F r))
          exact wd_stop hl hr hσ _ (hS' σ)
        simp only [e1, e2]
        by_cases hw : [] = w <;> simp [hw]

end CriticalFK.P2065
