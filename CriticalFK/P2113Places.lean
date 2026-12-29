import CriticalFK.P2113Spots

/-! P2113: every marked place is one pair of readings of the two runs: the induction. -/
noncomputable section
open Set MeasureTheory Filter Topology
open scoped Classical ENNReal NNReal
namespace CriticalFK.P2113
open I01 S08 P965 P1645 P1995 P2069 P1153 P1374 P1513

section duo
variable {Ω Ω' : Type} [MeasurableSpace Ω] [MeasurableSpace Ω'] {p : PrimaryData Ω} {z : Ω × MosaicMarks} {h : ℕ} {p' : PrimaryData Ω'} {z' : Ω' × MosaicMarks} {h' : ℕ}
variable (D : Duo p z h p' z' h')
include D

theorem Duo.spots (q : Spot) : ∀ (l : Loc) (n n' : S12.Address), Name h h' n n' →
    ∃ y y', Both (run p z h) (run p' z' h') (Rings p z h p' z' h') n n' y y' ∧ Twin (run p z h).stage (run p' z' h').stage q l n n' y y' := by
  induction q with
  | root => exact fun l n n' hn => ⟨_, _, .const n n' 0, .of_forall fun j v w a b => by cases a; cases b; exact ⟨rfl, rfl⟩⟩
  | full => exact fun l n n' hn => ⟨_, _, D.rims hn, .of_forall fun j v w a b => by cases a; cases b; exact ⟨rfl, rfl⟩⟩
  | source => exact fun l n n' hn => ⟨_, _, .source n n', .of_forall fun j v w a b => by cases a; cases b; exact ⟨rfl, rfl⟩⟩
  | target =>
    intro l n n' hn
    by_cases hQ : ∃ᶠ j in atTop, ∃ v w, Reads ((run p z h).stage j) .target n l v ∧ Reads ((run p' z' h').stage j) .target n' l w
    · obtain ⟨j, v, w, a, b⟩ := hQ.exists
      cases a with | target a =>
      cases b with | target b =>
      obtain ⟨r, r', H, k⟩ := D.target hn fun _ => ⟨a, b⟩
      exact ⟨r, r', H, k.mono fun j hj v w a b => by cases a; cases b; exact hj⟩
    · exact ⟨_, _, .const n n' 0, (not_frequently.1 hQ).mono fun j hj v w a b => (hj ⟨v, w, a, b⟩).elim⟩
  | loose =>
    intro l n n' hn
    obtain ⟨N1, N2⟩ := D.caller hn
    refine ⟨_, _, (Both.low .left .start .start).addc 1, ?_⟩
    filter_upwards [rim_ev D.one.site.ready N1, rim_ev D.two.site.ready N2] with j r1 r2 v w a b
    cases a with | loose a =>
    cases b with | loose b =>
    have one : ∀ {T S L R l : ℤ}, l = L + R + 2 → T = (S + L + 1) % l → S = 0 → 0 ≤ L → 0 ≤ R → T = L + 1 := by
      rintro T S L R l h1 h2 rfl h4 h5
      rw [h2, zero_add]; exact Int.emod_eq_of_lt (by omega) (by omega)
    rw [side_low, side_low]
    exact ⟨one r1.1 r1.2 (source_of_not_fresh a.2) (Nat.cast_nonneg _) (Nat.cast_nonneg _), one r2.1 r2.2 (source_of_not_fresh b.2) (Nat.cast_nonneg _) (Nat.cast_nonneg _)⟩
  | low s t u c =>
    intro l n n' hn
    by_cases hQ : ∃ᶠ j in atTop, ∃ v w, Reads ((run p z h).stage j) (.low s t u c) n l v ∧ Reads ((run p' z' h').stage j) (.low s t u c) n' l w
    swap
    · exact ⟨_, _, .const n n' 0, (not_frequently.1 hQ).mono fun j hj v w a b => (hj ⟨v, w, a, b⟩).elim⟩
    obtain ⟨j, v, w, a, b⟩ := hQ.exists
    cases a with | low a₁ a₂ a₃ a₄ a₅ a₆ =>
    cases b with | low b₁ b₂ b₃ b₄ b₅ b₆ =>
    obtain ⟨t₁, t₁', T, k1, k2⟩ := twin_tick a₂ b₂
    obtain ⟨u₁, u₁', U, k3, k4⟩ := twin_tick a₃ b₃
    refine ⟨_, _, .low s T U, ?_⟩
    filter_upwards [D.one.site.adm, D.two.site.adm] with j hA hA' v w a b
    cases a; cases b
    rw [k1 j hA, k2 j hA', k3 j hA, k4 j hA']
    exact ⟨rfl, rfl⟩
  | slice i b =>
    intro l n n' hn
    by_cases hQ : ∃ᶠ j in atTop, ∃ v w, Reads ((run p z h).stage j) (.slice i b) n l v ∧ Reads ((run p' z' h').stage j) (.slice i b) n' l w
    swap
    · exact ⟨_, _, .const n n' 0, (not_frequently.1 hQ).mono fun j hj v w a b => (hj ⟨v, w, a, b⟩).elim⟩
    obtain ⟨j, v, w, a, b⟩ := hQ.exists
    cases a with | @slice _ _ _ _ _ s _ r a₁ a₂ a₃ _ _ =>
    cases b with | @slice _ _ _ _ _ _ _ r' b₁ b₂ b₃ _ _ =>
    obtain ⟨_, c, rfl, hj⟩ := a₃
    cases a₁.symm.trans c
    obtain ⟨_, c', rfl, hj'⟩ := b₃
    cases b₁.symm.trans c'
    have hr := ring_chunk hj a₂
    obtain ⟨s₀, k1, k2, -⟩ := D.ring_data a₁ b₁ hr
    obtain ⟨y, y', H, k3⟩ := D.slice_pair a₁ b₁ hr b
    have m := jump_moves hj
    have m' := jump_moves hj'
    refine ⟨_, _, ((Both.low s₀ (.last a₁ b₁ rfl rfl m m') (.last a₁ b₁ rfl rfl m m')).addc 2).sub H, ?_⟩
    filter_upwards [k1, k2, k3, D.one.site.adm, D.two.site.adm] with j k1 k2 k3 hA hA' v w q q'
    cases q with | slice q₁ q₂ q₃ q₄ q₅ =>
    cases q' with | slice o₁ o₂ o₃ o₄ o₅ =>
    have e := k1 _ _ _ _ q₄ q₅
    subst e
    have l1 := P2113.ring_len (A := run p z h) hA a₁ hj q₄ q₅
    have l2 := P2113.ring_len (A := run p' z' h') hA' b₁ hj' o₄ o₅
    rw [k3.1, k3.2]
    omega
  | blue i b =>
    intro l n n' hn
    by_cases hQ : ∃ᶠ j in atTop, ∃ v w, Reads ((run p z h).stage j) (.blue i b) n l v ∧ Reads ((run p' z' h').stage j) (.blue i b) n' l w
    swap
    · exact ⟨_, _, .const n n' 0, (not_frequently.1 hQ).mono fun j hj v w a b => (hj ⟨v, w, a, b⟩).elim⟩
    obtain ⟨j, v, w, a, b⟩ := hQ.exists
    cases a with | blue a =>
    cases b with | blue b =>
    obtain ⟨⟨y, y', H, k⟩, -⟩ := D.central_pair a b ‹Bool›
    exact ⟨y, y', H, k.mono fun j hj v w q q' => by cases q; cases q'; exact hj⟩
  | red i b =>
    intro l n n' hn
    by_cases hQ : ∃ᶠ j in atTop, ∃ v w, Reads ((run p z h).stage j) (.red i b) n l v ∧ Reads ((run p' z' h').stage j) (.red i b) n' l w
    swap
    · exact ⟨_, _, .const n n' 0, (not_frequently.1 hQ).mono fun j hj v w a b => (hj ⟨v, w, a, b⟩).elim⟩
    obtain ⟨j, v, w, a, b⟩ := hQ.exists
    cases a with | red a =>
    cases b with | red b =>
    obtain ⟨y, y', H, k⟩ := (D.central_pair a b ‹Bool›).2 hn
    exact ⟨y, y', H, k.mono fun j hj v w q q' => by cases q; cases q'; exact hj⟩
  | inside i b =>
    intro l n n' hn
    by_cases hQ : ∃ᶠ j in atTop, ∃ v w, Reads ((run p z h).stage j) (.inside i b) n l v ∧ Reads ((run p' z' h').stage j) (.inside i b) n' l w
    swap
    · exact ⟨_, _, .const n n' 0, (not_frequently.1 hQ).mono fun j hj v w a b => (hj ⟨v, w, a, b⟩).elim⟩
    obtain ⟨j, v, w, a, b'⟩ := hQ.exists
    cases a with | @inside m _ _ _ _ _ _ _ r a₁ a₂ a₃ _ _ =>
    cases b' with | @inside m' _ _ _ _ _ _ _ r' b₁ b₂ b₃ _ _ =>
    obtain ⟨_, c, rfl, hj⟩ := a₃
    cases a₁.symm.trans c
    obtain ⟨_, c', rfl, hj'⟩ := b₃
    cases b₁.symm.trans c'
    have hr := ring_chunk hj a₂
    obtain ⟨s₀, k1, k2, -⟩ := D.ring_data a₁ b₁ hr
    have own : ∀ j {x x'}, (∃ r, ((run p z h).stage j).req i = some r ∧ r.address = x ∧ r.isJump = true) → (∃ r, ((run p' z' h').stage j).req i = some r ∧ r.address = x' ∧ r.isJump = true) → x = r.address ∧ x' = r'.address := by
      rintro j x x' ⟨_, d, rfl, -⟩ ⟨_, d', rfl, -⟩
      cases a₁.symm.trans d; cases b₁.symm.trans d'; exact ⟨rfl, rfl⟩
    obtain ⟨g1, g2⟩ := D.settle a₁ b₁ hj hn (hQ.mono fun j ⟨v, w, a, b⟩ => by
      cases a with | inside _ _ e₁ e₂ _ =>
      cases b with | inside _ _ e₁' _ _ =>
      obtain ⟨rfl, -⟩ := own j e₁ e₁'
      exact ⟨_, _, e₂⟩)
    obtain ⟨y, y', H, k3, k4⟩ := D.inner_pair a₁ b₁ hr hn g1 g2 b
    refine ⟨fun j => if s₀ = .left then (run p z h).rim n j - y j else y j, fun j => if s₀ = .left then (run p' z' h').rim n' j - y' j else y' j, ?_, ?_⟩
    · by_cases hs : s₀ = .left
      · simp only [hs, ite_true]; exact (D.rims hn).sub H
      · simp only [hs, ite_false]; exact H
    · filter_upwards [k1, k2, k3, k4, D.one.site.adm, D.two.site.adm, D.long hn 0 |>.1, D.long hn 0 |>.2] with j k1 k2 k3 k4 hA hA' L1 L2 v w q q'
      cases q with | inside q₁ q₂ q₃ q₄ q₅ =>
      cases q' with | inside o₁ o₂ o₃ o₄ o₅ =>
      obtain ⟨rfl, rfl⟩ := own j q₃ o₃
      have e := k1 _ _ _ _ q₄.1 q₅
      have e' := k2 _ _ _ _ o₄.1 o₅
      subst e e'
      have l1 := (inside_le (S := (run p z h).stage j) hA a₁ hj q₄ q₅ a₂ L1 b).2.1
      have l2 := (inside_le (S := (run p' z' h').stage j) hA' b₁ hj' o₄ o₅ b₂ L2 b).2.1
      rw [show (innerBefore (facePanel ((run p z h).stage j).x.2.1 _ _) (((run p z h).stage j).slice i b) : ℤ) = _ from k3 _ _ q₄.1,
        show (innerBefore (facePanel ((run p' z' h').stage j).x.2.1 _ _) (((run p' z' h').stage j).slice i b) : ℤ) = _ from k4 _ _ o₄.1, l1, l2]
      exact ⟨rfl, rfl⟩
  | fall s q ih =>
    intro l n n' hn
    by_cases hQ : ∃ᶠ j in atTop, ∃ v w, Reads ((run p z h).stage j) (.fall s q) n l v ∧ Reads ((run p' z' h').stage j) (.fall s q) n' l w
    swap
    · exact ⟨_, _, .const n n' 0, (not_frequently.1 hQ).mono fun j hj v w a b => (hj ⟨v, w, a, b⟩).elim⟩
    obtain ⟨y, y', H, T⟩ := ih .rim n n' hn
    obtain ⟨j, v, w, a, b⟩ := hQ.exists
    have key : ((run p z h).stage j).Explored n → ((run p' z' h').stage j).Explored n' → (∃ y, Reads ((run p z h).stage j) q n .rim y) → l = .side s .start → _ := fun e₁ e₂ ⟨y₀, e₃⟩ hl =>
      hl ▸ D.fall hn H T (by rintro rfl; cases e₃ with | loose e => exact e.1 e₁) (fun _ => ⟨e₁, e₂⟩) s
    cases a with
    | fall_left a₁ a₂ => cases b with | fall_left b₁ b₂ => exact key a₁ b₁ ⟨_, a₂⟩ rfl
    | fall_right a₁ a₂ => cases b with | fall_right b₁ b₂ => exact key a₁ b₁ ⟨_, a₂⟩ rfl
  | stay u q ih =>
    intro l n n' hn
    cases l with
    | rim => exact ⟨_, _, .const n n' 0, .of_forall fun j v w a b => by cases a⟩
    | side s u' =>
      obtain ⟨y, y', H, T⟩ := ih (.side s (tickOf q)) n n' hn
      refine ⟨y, y', H, T.mono fun j hj v w a b => ?_⟩
      cases a with | stay _ a _ =>
      cases b with | stay _ b _ =>
      cases tick_read a
      cases tick_read b
      exact hj _ _ a b
  | born i q ih =>
    intro l n n' hn
    by_cases hQ : ∃ᶠ j in atTop, ∃ v w, Reads ((run p z h).stage j) (.born i q) n l v ∧ Reads ((run p' z' h').stage j) (.born i q) n' l w
    swap
    · exact ⟨_, _, .const n n' 0, (not_frequently.1 hQ).mono fun j hj v w a b => (hj ⟨v, w, a, b⟩).elim⟩
    -- the caller of the jump
    have out : ∀ {S : Stage} {n v}, Reads S (.born i q) n l v → l = .rim ∧ ∃ r w e s k, S.req i = some r ∧ r.isJump = true ∧ P965.BornAt S.x S.P S.h S.m r.address n i w e ∧ e.step = .bridge s k ∧
        ∃ y, Reads S q r.address (.side s (.first i)) y ∧ v = if s = .left then ((w.frame.sideList .left).length : ℤ) - 1 - y else y - (w.frame.sideList .right).length + k := by
      intro S n v H
      cases H with
      | born_left a b c d _ _ => obtain ⟨r, a₁, rfl, a₂⟩ := a; exact ⟨rfl, r, _, _, _, _, a₁, a₂, b, c, _, d, rfl⟩
      | born_right a b c d _ _ => obtain ⟨r, a₁, rfl, a₂⟩ := a; exact ⟨rfl, r, _, _, _, _, a₁, a₂, b, c, _, d, by rw [ite_eq_right (by simp)]; simp only [SlotFrame.sideList]; ring⟩
    obtain ⟨j, v, w, a, b⟩ := hQ.exists
    obtain ⟨rfl, r, -, -, -, -, a₁, hj, -⟩ := out a
    obtain ⟨-, r', -, -, -, -, b₁, hj', -⟩ := out b
    obtain ⟨B1, B2⟩ := D.bridge a₁ b₁ hj hn (hQ.mono fun j ⟨v, w, a, _⟩ => by
      obtain ⟨-, r₂, w₂, e, s, k, c, -, c₂, c₃, -⟩ := out a
      cases a₁.symm.trans c
      exact ⟨w₂, e, s, k, c₂, c₃⟩)
    obtain ⟨s₀, k1, k2⟩ := D.jump_side a₁ b₁ hj
    obtain ⟨y, y', H, T⟩ := ih (.side s₀ (.first i)) _ _ (name_of D a₁ b₁)
    have m := jump_moves hj
    have m' := jump_moves hj'
    have F := fun s => Both.low (A := run p z h) (B := run p' z' h') (L := Rings p z h p' z' h') s (.first a₁ b₁ rfl rfl m m') (.first a₁ b₁ rfl rfl m m')
    -- the length of the side just before the jump
    have len : ∀ {A : Run} {j : ℕ} {r : MosaicRequest} {n w e s}, r.isJump = true → P965.BornAt (A.X j) (A.P j) A.h A.m r.address n i w e → ((w.frame.sideList s).length : ℤ) = A.low r.address (P1983.beg i r) (P1983.beg i r) s j := by
      intro A j r n w e s hj H
      rw [(beg_jump hj).1, point_low]
      have hz : mosaicState (A.X j) r.address (Stp (A.stage j) r.address (.beforeJump i)) = some w := H.1.1
      simp only [sideLen, hz]; rfl
    have kid : ∀ {x : PalmSample} {P h m n₁ n w e s k}, P965.BornAt x P h m n₁ n i w e → e.step = .bridge s k → (k : ℤ) = rimLen x n := by
      rintro x P h m n₁ n w e s k ⟨⟨hz, he⟩, c, -, hc'⟩ hs
      rw [rimLen_eq hc', P505.detachedCaller_disk, (step_lengths hz he).1 _ _ hs]
    refine ⟨fun j => if s₀ = .left then (run p z h).low r.address (P1983.beg i r) (P1983.beg i r) .left j - 1 - y j else y j - (run p z h).low r.address (P1983.beg i r) (P1983.beg i r) .right j + (run p z h).rim n j,
      fun j => if s₀ = .left then (run p' z' h').low r'.address (P1983.beg i r') (P1983.beg i r') .left j - 1 - y' j else y' j - (run p' z' h').low r'.address (P1983.beg i r') (P1983.beg i r') .right j + (run p' z' h').rim n' j, ?_, ?_⟩
    · by_cases hs : s₀ = .left
      · simp only [hs, ite_true]
        exact Both.up (((F .left).sub (.const _ _ 1)).sub H) B1 B2
      · simp only [hs, ite_false]
        exact (Both.up (H.sub (F .right)) B1 B2).add (D.rims hn)
    · filter_upwards [T, k1, k2] with j T k1 k2 v w a b
      obtain ⟨-, r₂, w₂, e, s, k, c, -, c₂, c₃, y₂, c₄, c₅⟩ := out a
      cases a₁.symm.trans c
      obtain ⟨-, r₃, w₃, e', s', k', d, -, d₂, d₃, y₃, d₄, d₅⟩ := out b
      cases b₁.symm.trans d
      have e1 : s = s₀ := by have := k1 _ _ c₂.1; rwa [c₃] at this
      have e2 : s' = s₀ := by have := k2 _ _ d₂.1; rwa [d₃] at this
      subst e1 e2
      obtain ⟨rfl, rfl⟩ := T _ _ c₄ d₄
      rw [c₅, d₅, len (A := run p z h) hj c₂, len (A := run p z h) hj c₂, len (A := run p' z' h') hj' d₂, len (A := run p' z' h') hj' d₂, kid c₂ c₃, kid d₂ d₃]
      exact ⟨rfl, rfl⟩
end duo

end CriticalFK.P2113
#print axioms CriticalFK.P2113.Duo.spots
