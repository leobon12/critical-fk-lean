import CriticalFK.P2287Units

/-! P2287: **marked places scale** (`P2286.EvenLimits1`). Induction over the name of the place; every reading of v' comes from the same reading of v. -/
noncomputable section
open Set MeasureTheory Filter Topology
open scoped ENNReal NNReal Classical
namespace CriticalFK.P2287
open I01 P2069 P1995 P598 P2067 P1645 P2114 P2286
open P1153 (path)

variable {r : ℝ} {v v' : SurfaceInput} {m : ℕ} {θ : S12.Address → ℝ≥0 ≃o ℝ≥0} {q q' : MosaicRequests} {u u' : MosaicMarks} {C C' : ℕ → Bool → ℝ}

theorem node_back (hr : 0 < r) (S : Shrunk r m v v') {b : S12.Address} (hb : Encodable.encode b < m) {p' : S12.PrimaryNode} (h : nodeAt v' b = some p') : ∃ p, nodeAt v b = some p ∧ Like r p p' := by
  have e := S.node b hb
  rw [h, Option.map_some] at e
  obtain ⟨p, h1, h2⟩ := Option.map_eq_some_iff.1 e.symm
  exact ⟨p, h1, like_of hr h2.symm⟩

theorem tick_back (T : ClockScaled r m v θ) (P : CutPair v v' q u C q' u' C' m id θ (fun _ => id)) {b : S12.Address} (hb : Encodable.encode b < m) {t : Tick} {c' : Cut} (h : TickIs v' q' u' C' b t c') :
    ∃ c, TickIs v q u C b t c ∧ Mate r c c' := by
  obtain ⟨c, h1, rfl⟩ := P.tick b t c' hb h
  obtain ⟨p, h2, h3⟩ := h1.1
  exact ⟨c, h1, T b p c.1 hb h2 h3, rfl⟩

/-- The designated child of v' is the designated child of v. -/
theorem jump_back (hr : 0 < r) (S : Shrunk r m v v') (T : ClockScaled r m v θ) (P : CutPair v v' q u C q' u' C' m id θ (fun _ => id)) {b : S12.Address} (hb : Encodable.encode b < m) {i : ℕ} {R' : MosaicRequest}
    {n : ℕ} {s : F14.Side} {τ' : ℝ≥0} {f : Bool} {L' : ℝ} (h : Picked v' q' u' i R' b n s τ') (k : Kid v' b n s τ' f L') :
    ∃ R τ L, Picked v q u i R b n s τ ∧ R.isChunk = R'.isChunk ∧ Kid v b n s τ f L ∧ L' = L / r ∧ ∀ e, Mate r (τ,e) (τ',e) := by
  obtain ⟨R, n', τ, h1, h2, rfl, h3, h4⟩ := P.jump i R' b n s τ' hb h
  obtain rfl : n' = n := kid_inj h3
  obtain ⟨-, c', k1, k2, rfl⟩ := k
  obtain ⟨c, k3, k4⟩ := node_back hr S h4 k1
  have B : BornAt v b n' (ix s) τ := by obtain ⟨-, -, -, -, -, -, -, -, -, -, B⟩ := h1; exact B
  have life : ∃ p, nodeAt v b = some p ∧ (τ : ℝ≥0∞) < lifeOf p := by obtain ⟨p, -, a, -, -, -, a', -⟩ := B; exact ⟨p, a, a'⟩
  obtain ⟨p, a, a'⟩ := life
  exact ⟨R, τ, _, h1, h2, ⟨B, c, k3, k4.sign.symm.trans k2, rfl⟩, k4.perim, fun e => ⟨T b p τ hb a a', rfl⟩⟩

theorem reads_back (hr : 0 < r) (S : Shrunk r m v v') (T : ClockScaled r m v θ) (P : CutPair v v' q u C q' u' C' m id θ (fun _ => id)) (f : Spot) :
    ∀ (b : S12.Address) (l : Loc) (W : ℝ), Encodable.encode b < m → LReads v' q' u' C' f b l W → ∃ V, LReads v q u C f b l V ∧ W = V / r := by
  induction f with
  | root =>
    intro b l W hb H
    cases H with | root h =>
    obtain ⟨p, a, -⟩ := node_back hr S hb h
    exact ⟨_, .root a, (zero_div r).symm⟩
  | full =>
    intro b l W hb H
    cases H with | full h =>
    obtain ⟨p, a, A⟩ := node_back hr S hb h
    exact ⟨_, .full a, A.perim⟩
  | source =>
    intro b l W hb H
    cases H with | source h =>
    obtain ⟨p, a, A⟩ := node_back hr S hb h
    exact ⟨_, .source a, A.src⟩
  | target =>
    intro b l W hb H
    cases H with | target h =>
    obtain ⟨p, a, A⟩ := node_back hr S hb h
    exact ⟨_, .target a, A.aim⟩
  | loose =>
    intro b l W hb H
    cases H with | loose h =>
    obtain ⟨p, a, A⟩ := node_back hr S hb h
    exact ⟨_, .loose a, A.aim⟩
  | low s t₁ t₂ t₃ =>
    intro b l W hb H
    cases H with | low h a1 a2 a3 l1 l2 =>
    obtain ⟨p, a, A⟩ := node_back hr S hb h
    obtain ⟨c₁, b1, M1⟩ := tick_back T P hb a1
    obtain ⟨c₂, b2, M2⟩ := tick_back T P hb a2
    obtain ⟨c₃, b3, M3⟩ := tick_back T P hb a3
    exact ⟨_, .low a b1 b2 b3 ((M1.le hr M3).1 l1) ((M3.le hr M2).1 l2), A.low s M1 M2⟩
  | slice i e =>
    intro b l W hb H
    cases H with | slice hc h a1 a2 a3 =>
    obtain ⟨p, a, A⟩ := node_back hr S hb h
    obtain ⟨R, τ, L, b1, b2, b3, rfl, M⟩ := jump_back hr S T P hb a1 a2
    obtain ⟨c, b4, rfl⟩ := P.slice i R _ b _ _ τ e _ hb hc b1 a1.1 a3
    refine ⟨_, .slice (b2.trans hc) a b1 b3 b4, ?_⟩
    rw [A.sideAt _ (M true)]
    exact (by intro x y z; ring : ∀ x y z : ℝ, x / r - y * (z / r) = (x - y * z) / r) _ _ _
  | blue i e =>
    intro b l W hb H
    cases H with | blue h0 h a1 =>
    obtain ⟨p, a, A⟩ := node_back hr S hb h
    obtain ⟨t, t', b1, b2⟩ := P.central i _ _ h0
    obtain ⟨c, b3, rfl⟩ := b2 e _ a1
    refine ⟨_, .blue b1 a b3, ?_⟩
    rw [A.perim]
    exact (mul_div_assoc _ _ _).symm
  | red i e =>
    intro b l W hb H
    cases H with | red h0 h a1 =>
    obtain ⟨p, a, A⟩ := node_back hr S hb h
    obtain ⟨t, t', b1, b2⟩ := P.central i _ _ h0
    obtain ⟨c, b3, rfl⟩ := b2 e _ a1
    refine ⟨_, .red b1 a b3, ?_⟩
    rw [A.perim]
    exact (mul_div_assoc _ _ _).symm
  | inside i e =>
    intro b l W hb H
    cases H with | @inside _ _ b n _ _ _ _ _ hc a1 a2 a3 =>
    have hb' := (encode_kid b n).trans hb
    obtain ⟨R, τ, L, b1, b2, b3, rfl, M⟩ := jump_back hr S T P hb' a1 a2
    obtain ⟨c, b4, rfl⟩ := P.slice i R _ b _ _ τ e _ hb' hc b1 a1.1 a3
    exact ⟨_, .inside (b2.trans hc) b1 b3 b4, onRing_div _ _ _⟩
  | fall s f ih =>
    intro b l W hb H
    cases H with
    | fall h a1 a2 =>
      obtain ⟨p, a, A⟩ := node_back hr S hb h
      obtain ⟨y, b1, rfl⟩ := ih _ _ _ hb a1
      refine ⟨_, .fall a b1 fun e => a2 (by rw [e, A.aim]), ?_⟩
      rw [A.perim, A.aim, fall_div hr]
    | aim h =>
      obtain ⟨p, a, A⟩ := node_back hr S hb h
      exact ⟨_, .aim a, A.perim⟩
  | stay t f ih =>
    intro b l W hb H
    cases H with | stay h a1 a2 a3 a4 =>
    obtain ⟨p, a, A⟩ := node_back hr S hb h
    obtain ⟨c₁, b1, M1⟩ := tick_back T P hb a1
    obtain ⟨c₂, b2, M2⟩ := tick_back T P hb a2
    obtain ⟨y, b3, rfl⟩ := ih _ _ _ hb a3
    refine ⟨y, .stay a b1 b2 b3 ?_, rfl⟩
    rw [M1.le hr M2, M2.le hr M1, A.low _ M1 M2, A.low _ M2 M1, div_le_div_iff_of_pos_right hr, div_le_div_iff_of_pos_right hr] at a4
    exact a4
  | born i f ih =>
    intro b l W hb H
    cases H with | @born _ _ b _ n _ _ _ _ _ h a1 a2 a3 l1 l2 =>
    have hb' := (encode_kid b n).trans hb
    obtain ⟨p, a, A⟩ := node_back hr S hb' h
    obtain ⟨R, τ, L, b1, b2, b3, rfl, M⟩ := jump_back hr S T P hb' a1 a2
    obtain ⟨y, b4, rfl⟩ := ih _ _ _ hb' a3
    rw [A.sideAt _ (M true), div_le_div_iff_of_pos_right hr] at l1
    rw [A.valAt _ (M false), div_le_div_iff_of_pos_right hr] at l2
    refine ⟨_, .born a b1 b3 b4 l1 l2, ?_⟩
    rw [A.sideAt _ (M true), A.valAt _ (M false), onKid_div]

/-- **Marked places scale.** -/
theorem EvenLimits1_of : P2286.EvenLimits1 :=
  fun _ _ _ _ _ _ _ _ _ _ _ hr _ _ S T P f b l W hb H => reads_back hr S T P f b l W hb H

end CriticalFK.P2287
#print axioms CriticalFK.P2287.EvenLimits1_of
