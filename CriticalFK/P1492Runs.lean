import CriticalFK.P1492Place

/-! P1492: what `Two` says of the second walk as sets: outer steps far, gap steps near, tips and window slots in place. -/
noncomputable section
open Set
open scoped Classical
namespace CriticalFK.P1492
open I01 S03 ST1 P490 P506 P579 P1487

variable {n n' : ℕ+} {M : ST1.Decorated n} {M' : ST1.Decorated n'}
  {W W' : ℕ} {S C : ℕ → EmbeddedDisk M} {g : ℕ → F14.Step} {h f : ℕ → ℤ}
  {S' C' : ℕ → EmbeddedDisk M'} {g' : ℕ → F14.Step} {h' f' : ℕ → ℤ}
  {w : Walk M W S C g h f} {w' : Walk M' W' S' C' g' h' f'} {a a' n₁ c n₂ : ℕ} {l l' r r' β ζ : ℤ} {Win : ℤ → Prop} {δ : ℤ}
  {near far : Set (FlagSphere M.1.val)}

theorem Walk.trace_in (w : Walk M W S C g h f) {x k : ℕ} (hx : x ≤ W) {s} (hs : sd (S x) k = some s) : tutteSideTrace M s ⊆ (S 0).cell := by
  obtain ⟨b, rfl⟩ := w.nest (Nat.zero_le x) hx (sd_mem hs)
  exact trace_cell _ b

theorem tip_sd {T : EmbeddedDisk M} {s} (h : sd T 0 = some s) : T.tip = sideOrigin M s := by
  obtain ⟨b, hb, rfl⟩ := Option.map_eq_some_iff.1 h
  exact tip_eq_origin T hb

theorem half_sd {T : EmbeddedDisk M} {k : ℕ} {s} (h : sd T k = some s) (b : Bool) : H19.slotHalf T k b = H19.halfSide M b s := by
  obtain ⟨d, hd, rfl⟩ := Option.map_eq_some_iff.1 h
  unfold H19.slotHalf; rw [hd]; rfl

variable (H : Two w w' a a' n₁ c n₂ l l' r r' β ζ Win δ near far) {R : ℕ → TutteSide M → TutteSide M' → Prop}
  (hR : Pars S h f S' a a' n₁ c n₂ l r R) (cd : CapGeo (S 0)) (cd' : CapGeo (S' 0))
include H hR cd cd'

namespace Two

local notation "RL" => Rel S S' h' a a' n₁ c n₂ Win δ h R
local notation "NS" => NSet (S 0) (S' 0) near (Rel S S' h' a a' n₁ c n₂ Win δ h R) (GapF S' a' n₁ c)
local notation "FS" => FSet (S 0) (S' 0) far (Rel S S' h' a a' n₁ c n₂ Win δ h R) (OutF W' S' h' a' n₁ c n₂ Win δ)

theorem slot_far {x : ℕ} (hx : x ≤ a' ∨ a' + n₁ + c + n₂ ≤ x ∧ x ≤ W') (hp : 0 < (S' x).filling.1) : (S' x).slotTrace 0 ⊆ FS := by
  have l2 := H.len'
  have F := H.fit hR cd cd'
  obtain ⟨s', hs⟩ := sd_exists (S' x) hp
  have hW : x ≤ W' := by omega
  rw [sd_trace hs]
  refine F.cls_sub (G := OutF W' S' h' a' n₁ c n₂ Win δ) F.outS F.relOut ?_ (w'.trace_in hW hs)
  rcases hx with hx | hx
  · rcases H.far₀' hx hp hs with h1 | ⟨L, hL, h1⟩
    · exact .inl h1
    · have := (H.win L hL).2.1 x hx; omega
  · exact H.endState hR hx.1 hx.2 hp hs

theorem slot_near {x : ℕ} (h1 : a' + n₁ ≤ x) (h2 : x ≤ a' + n₁ + c) : (S' x).slotTrace 0 ⊆ NS := by
  have l2 := H.len'
  have F := H.fit hR cd cd'
  have q := H.low' x h1 h2
  have b := H.band; have b1 := H.sep; have b2 := H.sep'
  have hW : x ≤ W' := by omega
  have p := w'.per x hW
  have hp : 0 < (S' x).filling.1 := by omega
  obtain ⟨s', hs⟩ := sd_exists (S' x) hp
  rw [sd_trace hs]
  refine F.cls_sub (G := GapF S' a' n₁ c) F.gapS F.relGap ?_ (w'.trace_in hW hs)
  rcases H.gapState hR h1 h2 hp hs with h3 | h3
  · exact h3
  · omega

theorem expo_far {x : ℕ} (hx : x < a' ∨ a' + n₁ + c + n₂ ≤ x ∧ x < W') : expoE (S' x) (C' x) (S' (x+1)) ⊆ FS := by
  have l2 := H.len'
  have hW : x < W' := by omega
  have g1 := w'.geo x hW.le
  have g2 := w'.geo (x+1) hW
  rintro z ((hz | hz) | ⟨h1, hz⟩)
  · obtain ⟨t, ht, hz⟩ := mem_iUnion₂.1 hz
    have h1 := (inl_flags g1).1 ht.1
    refine flag_sub (G := OutF W' S' h' a' n₁ c n₂ Win δ) (.inl ⟨x, hx, h1, fun h => ht.2 (.inr ((inl_flags g2).2 h))⟩) ?_ hz
    exact (inl_flags (w'.geo 0 (Nat.zero_le _))).2 (w'.nest (Nat.zero_le x) hW.le h1)
  · exact H.slot_far hR cd cd' (by omega) (step_facts g1 (w'.step x hW)).1.pos hz
  · exact H.slot_far hR cd cd' (by omega) h1 hz

theorem expo_near {x : ℕ} (h1 : a' + n₁ ≤ x) (h2 : x < a' + n₁ + c) : expoE (S' x) (C' x) (S' (x+1)) ⊆ NS := by
  have l2 := H.len'
  have hW : x < W' := by omega
  have g1 := w'.geo x hW.le
  have g2 := w'.geo (x+1) hW
  rintro z ((hz | hz) | ⟨-, hz⟩)
  · obtain ⟨t, ht, hz⟩ := mem_iUnion₂.1 hz
    have h3 := (inl_flags g1).1 ht.1
    refine flag_sub (G := GapF S' a' n₁ c) ⟨x, h1, h2, h3, fun h => ht.2 (.inr ((inl_flags g2).2 h))⟩ ?_ hz
    exact (inl_flags (w'.geo 0 (Nat.zero_le _))).2 (w'.nest (Nat.zero_le x) hW.le h3)
  · exact H.slot_near hR cd cd' h1 h2.le hz
  · exact H.slot_near hR cd cd' (by omega) (by omega) hz

theorem rim_far {k : ℕ} (hk : k < (S' 0).filling.1) (hw : ∀ L, Win L → h' 0 - k ≠ L + δ) : (S' 0).slotTrace k ⊆ FS := by
  have F := H.fit hR cd cd'
  have g2 := w'.geo 0 (Nat.zero_le _)
  obtain ⟨s', hs⟩ := sd_exists (S' 0) hk
  rw [sd_trace hs]
  refine F.cls_sub (G := OutF W' S' h' a' n₁ c n₂ Win δ) F.outS F.relOut (.inl ?_) (w'.trace_in (Nat.zero_le _) hs)
  obtain ⟨q, rfl⟩ := sd_inr g2 hs
  have hb' : bs M' (triangleFlag M' q) = .inr q := congrArg Sum.inr (P70.triangleOf_triangleFlag M' q)
  exact ⟨_, hb', .inr (.inr ⟨out_slot g2 (hb' ▸ hs), k, hk, hb' ▸ hs, hw⟩)⟩

variable {red : Bool} (hb : (S 0).blue = !red)
include hb

theorem tip_of {x x' : ℕ} (hx : x ≤ W) (hx' : x' ≤ W') (h0 : 0 < (S x).filling.1) (h0' : 0 < (S' x').filling.1)
    (hv : ∀ s s', sd (S x) 0 = some s → sd (S' x') 0 = some s' →
      V near far RL (GapF S' a' n₁ c) (OutF W' S' h' a' n₁ c n₂ Win δ) s s') (hp : 0 < (S 0).filling.1) :
    Spot red (S 0) (S' 0) near far RL (GapF S' a' n₁ c) (OutF W' S' h' a' n₁ c n₂ Win δ) {(S x).tip} {(S' x').tip} := by
  obtain ⟨s, hs⟩ := sd_exists (S x) h0
  obtain ⟨s', hs'⟩ := sd_exists (S' x') h0'
  rw [tip_sd hs, tip_sd hs']
  exact (H.fit hR cd cd').spot_point (w.geo 0 (Nat.zero_le _)) hb hp (hv s s' hs hs') (w.trace_in hx hs) (w'.trace_in hx' hs')

theorem tip₁ {k : ℕ} (hk : k ≤ n₁) (hp : 0 < (S 0).filling.1) :
    Spot red (S 0) (S' 0) near far RL (GapF S' a' n₁ c) (OutF W' S' h' a' n₁ c n₂ Win δ) {(S (a+k)).tip} {(S' (a'+k)).tip} := by
  obtain ⟨q1, q2, q3, q4, q5, q6, q7⟩ := H.state₁ hk
  refine H.tip_of hR cd cd' hb q1 q2 (by omega) (by omega) (fun s s' hs hs' => ?_) hp
  exact H.v₁ hR k hk (h (a+k)) s s' ⟨0, 0, by omega, by omega, hs, hs', by simp, .inl ⟨q5.2.2.1, by simpa using q5.1⟩⟩

theorem tip₂ {k : ℕ} (hk : k ≤ n₂) (hp : 0 < (S 0).filling.1) :
    Spot red (S 0) (S' 0) near far RL (GapF S' a' n₁ c) (OutF W' S' h' a' n₁ c n₂ Win δ) {(S (a+n₁+c+k)).tip} {(S' (a'+n₁+c+k)).tip} := by
  obtain ⟨q1, q2, q3, q4, q5, q6, q7⟩ := H.state₂ hk
  refine H.tip_of hR cd cd' hb q1 q2 (by omega) (by omega) (fun s s' hs hs' => ?_) hp
  exact H.v₂ hR k hk (h (a+n₁+c+k)) s s' ⟨0, 0, by omega, by omega, hs, hs', by simp, .inl ⟨q5.2.2.1, by simpa using q5.1⟩⟩

/-- The slots of the window, half by half. -/
theorem window {L : ℤ} (hL : Win L) (b : Bool) :
    Spot red (S 0) (S' 0) near far RL (GapF S' a' n₁ c) (OutF W' S' h' a' n₁ c n₂ Win δ)
      (H19.slotHalf (S 0) (h 0 - L).toNat b) (H19.slotHalf (S' 0) (h' 0 - (L+δ)).toNat b) := by
  obtain ⟨i1, i2, i3, i4, i5, i6⟩ := H.cap_index hL
  have g1 := w.geo 0 (Nat.zero_le _)
  have g2 := w'.geo 0 (Nat.zero_le _)
  obtain ⟨s, hs⟩ := sd_exists (S 0) i2
  obtain ⟨s', hs'⟩ := sd_exists (S' 0) i5
  obtain ⟨u, hu, hu2⟩ := bit_exists s (sd_inr g1 hs) true
  obtain ⟨u', hu', hu2'⟩ := bit_exists s' (sd_inr g2 hs') true
  rw [half_sd hs, half_sd hs']
  refine (H.fit hR cd cd').spot_half g1 hb hs ⟨u, u', .inr ?_, hu, hu'⟩ (w'.trace_in (Nat.zero_le _) hs') b
  exact H.cap_rel hL (hu2.trans hu2'.symm) (hu ▸ hs) (hu' ▸ hs')

end Two

end CriticalFK.P1492
