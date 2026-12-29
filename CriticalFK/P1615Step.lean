import CriticalFK.P1615Face

/-! P1615: one step of the peeling in two maps with the same outside. -/
noncomputable section
open Set
open scoped Classical
namespace CriticalFK.P1615
open I01 S03 S08 S48 P490 P656 P659 P1158 F14

/-- The decomposition at the root: a bridge, or a ring with the coin of its loop. -/
def Dc {y : PalmSample} (T A B : ED y) : Option (Side × List ℕ) → Prop
  | none => ∃ e, BrDec T A B e
  | some (s,runs) => s = rootCoin y.2.1 T ∧ ∃ e, FcDec T A B s runs e

variable {x x' : PalmSample} {D : ED x} {D' : ED x'} {ρ : Sd x → Sd x' → Prop}

theorem dc_lift (h : Outside x x' D D' ρ) (ht : Tape x x' ρ) {T A B : ED x} {T' A' B' : ED x'}
    (gT : Good T) (gT' : Good T') (hT : Big D D' ρ T T') {τ τ'} (hb : Dc T A B τ) (hb' : Dc T' A' B' τ')
    (hD : rg D ⊆ rg A ∨ rg D ⊆ rg B) : τ = τ' ∧ DiskLift D D' ρ A A' ∧ DiskLift D D' ρ B B' := by
  rcases τ with _ | ⟨s, runs⟩ <;> rcases τ' with _ | ⟨s', runs'⟩
  · obtain ⟨e, hb⟩ := hb
    obtain ⟨e', hb'⟩ := hb'
    exact ⟨rfl, br_br h gT gT' hT hb hb' hD⟩
  · obtain ⟨e, hb⟩ := hb
    obtain ⟨-, e', hb'⟩ := hb'
    exact (br_fc h gT gT' hT hb hb' hD).elim
  · obtain ⟨-, e, hb⟩ := hb
    obtain ⟨e', hb'⟩ := hb'
    exact (fc_br h gT gT' hT hb hb' hD).elim
  · obtain ⟨hs, e, hb⟩ := hb
    obtain ⟨hs', e', hb'⟩ := hb'
    obtain rfl : s = s' := hs.trans ((fc_coin h ht gT gT' hT hb hb' hD).trans hs'.symm)
    obtain ⟨rfl, h1⟩ := fc_fc h gT gT' hT hb hb' hD
    exact ⟨rfl, h1⟩

def kind : Step → Option (Side × List ℕ)
  | .bridge _ _ => none
  | .face s runs => some (s,runs)

/-- The piece counted first at the root. -/
def one {α : Type} : Step → α → α → α
  | .bridge .right _, _, R => R
  | _, C, _ => C
def two {α : Type} : Step → α → α → α
  | .bridge .right _, C, _ => C
  | _, _, R => R

theorem dc_exists {y : PalmSample} {T : ED y} (gT : Good T) : ∃ A B τ, Dc T A B τ := by
  obtain ⟨p, K⟩ : ∃ p : ℕ, p = T.filling.1 := ⟨_, rfl⟩
  have h2 := gT.two
  have hpos : ∃ R : PositiveDisk T.filling.1, T.filling = ⟨T.filling.1, .inr R⟩ := by
    generalize T.filling = F at h2
    obtain ⟨p, u | R⟩ := F
    · have := u.2; simp only at h2; omega
    · exact ⟨R, rfl⟩
  obtain ⟨R, hR⟩ := hpos
  by_cases hb : P73.IsBridgeDisk R
  · obtain ⟨b, hb⟩ := P73.bridgeRel_exists ⟨R, hb⟩
    have h3 := (P480.brJ_iff R b.2.1 b.2.2).2 hb
    rw [← hR] at h3
    obtain ⟨e, he⟩ := h3
    refine ⟨⟨⟨_,b.2.1⟩, fun a => T.dart (e (.inl (.inl a))), T.anchor, T.blue⟩,
      ⟨⟨_,b.2.2⟩, fun a => T.dart (e (.inl (.inr a))), T.anchor, T.blue⟩, none, e, he, ?_,
      fun _ => rfl, fun _ => rfl, rfl, rfl⟩
    have := b.1.isLt
    simp only; omega
  · obtain ⟨b, hb⟩ := P73.faceRel_exists (by omega) ⟨R, hb⟩
    obtain ⟨runs, r1, r2, r3, r4⟩ := P480.runs_of_ring (rootCoin y.2.1 T) (Nat.succ_pos b.1) b.2.1.2.1
    have h3 := (P480.fcJ_iff R b.2.1.2.2 b.2.2 (Nat.succ_pos b.1) (by omega) b.2.1.2.1 _ r3 r4).2 hb
    rw [← hR] at h3
    obtain ⟨e, he⟩ := h3
    refine ⟨⟨⟨_,b.2.1.2.2⟩, fun a => T.dart (e (.inl (.inl (.inl a)))), T.anchor, !T.blue⟩,
      ⟨⟨_,b.2.2⟩, fun a => T.dart (e (.inl (.inl (.inr a)))), T.anchor, T.blue⟩,
      some (rootCoin y.2.1 T, runs), rfl, e, he, by omega, r2.symm, ?_,
      fun _ => rfl, fun _ => rfl, rfl, rfl⟩
    simp only; omega

section state
variable {y : PalmSample} {z : PeelState (ST1.representative y.2.1.1.1)} {F : Filling} {r}

theorem root_good (hz : z.Valid) (hl : Located z.disk) (hr : Rooted z F r) : Good (atRoot z.disk F r) :=
  ⟨hz.1.comp r.injective, hl.reroot hr.1.choose_spec, by
    change 2 ≤ F.1
    rw [hr.per, valid_perimeter hz]; simp [SideLengths.perimeter]⟩

theorem root_rg (z : PeelState (ST1.representative y.2.1.1.1)) (r : DiskDart F.2 ≃ DiskDart z.disk.filling.2) :
    rg (atRoot z.disk F r) = rg z.disk := r.surjective.range_comp _

theorem event_dc (hl : Located z.disk) (hr : Rooted z F r) {a} (ha : IsPeelEvent y.2.1 z a) :
    Dc (atRoot z.disk F r) (one a.step a.child a.after.disk) (two a.step a.child a.after.disk) (kind a.step) := by
  obtain ⟨f, g, hraw, hf, hg⟩ := event_raw hr ha
  have hs := event_fits_root hl hr ha
  obtain ⟨c1, c2⟩ := event_colors ha
  rcases a with ⟨step, inst, C, Z⟩
  dsimp only at f g hraw hf hg hs c1 c2 ⊢
  rcases step with ⟨_ | _, j⟩ | ⟨s, runs⟩
  · obtain ⟨-, hp, e, he, e1, e2⟩ := hraw
    exact ⟨e, he, hp, fun a => (hf a).symm.trans (congrArg (fun q => z.disk.dart (r q)) (e1 a)),
      fun a => (hg a).symm.trans (congrArg (fun q => z.disk.dart (r q)) (e2 a)), c1, c2⟩
  · obtain ⟨-, hp, e, he, e1, e2⟩ := hraw
    exact ⟨e, he, hp, fun a => (hg a).symm.trans (congrArg (fun q => z.disk.dart (r q)) (e2 a)),
      fun a => (hf a).symm.trans (congrArg (fun q => z.disk.dart (r q)) (e1 a)), c2, c1⟩
  · obtain ⟨hk, h1, hp, e, he, e1, e2⟩ := hraw
    exact ⟨hs, e, he, hk, h1, hp, fun a => (hf a).symm.trans (congrArg (fun q => z.disk.dart (r q)) (e1 a)),
      fun a => (hg a).symm.trans (congrArg (fun q => z.disk.dart (r q)) (e2 a)), c1, c2⟩

theorem event_child_per {a} (ha : IsPeelEvent y.2.1 z a) : a.child.filling.1 = a.step.child := by
  obtain ⟨F, r, hr⟩ := valid_rooted ha.1
  obtain ⟨f, g, hraw, -, -⟩ := event_raw hr ha
  rcases a with ⟨⟨_ | _, j⟩ | ⟨s, runs⟩, inst, C, Z⟩
  · exact hraw.1
  · exact hraw.1
  · exact hraw.2.1

/-- A decomposition of the kind of an admissible step gives an event. -/
theorem event_of_dc (hz : z.Valid) (hl : Located z.disk) (hr : Rooted z F r) {A B : ED y} {σ : Step}
    (hd : Dc (atRoot z.disk F r) A B (kind σ)) (hc : (two σ B A).filling.1 = σ.child)
    (hs : lengthStep z.frame.lengths σ ≠ none) : ∃ a, IsPeelEvent y.2.1 z a := by
  rcases σ with ⟨_ | _, j⟩ | ⟨s, runs⟩
  · obtain ⟨e, h1⟩ := hd
    exact raw_complete (C := ⟨A.filling, fun a => e (.inl (.inl a))⟩) (R := ⟨B.filling, fun a => e (.inl (.inr a))⟩)
      hz hl.toPlaced hr (a := .bridge .left j) ⟨hc, h1.per, e, h1.join, fun _ => rfl, fun _ => rfl⟩ trivial hs
  · obtain ⟨e, h1⟩ := hd
    exact raw_complete (C := ⟨B.filling, fun a => e (.inl (.inr a))⟩) (R := ⟨A.filling, fun a => e (.inl (.inl a))⟩)
      hz hl.toPlaced hr (a := .bridge .right j) ⟨hc, h1.per, e, h1.join, fun _ => rfl, fun _ => rfl⟩ trivial hs
  · obtain ⟨h0, e, h1⟩ := hd
    exact raw_complete (C := ⟨A.filling, fun a => e (.inl (.inl (.inl a)))⟩)
      (R := ⟨B.filling, fun a => e (.inl (.inl (.inr a)))⟩) hz hl.toPlaced hr (a := .face s runs)
      ⟨h1.pos, h1.inner, h1.per, e, h1.join, fun _ => rfl, fun _ => rfl⟩ h0 hs
end state

end CriticalFK.P1615
