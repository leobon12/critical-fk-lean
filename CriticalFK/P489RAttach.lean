import CriticalFK.P489RBridge
import CriticalFK.P489RFace

/-! P489: what one step of the peeling does to pieces, slots and vertices. -/
noncomputable section
open scoped Classical
namespace CriticalFK.P489.R
open S03 Function I01 S08 S48 F14

variable {T : Filling} {β : Type*}

/-- An exposed dart: it belongs to none of the two parts. -/
def Exposed (C E : Piece T) (d : DiskDart T.2) : Prop := (∀ a, d ≠ C.dart a) ∧ ∀ a, d ≠ E.dart a

/-- The result of one step: `C` is detached, `E` survives. -/
structure Cut (T : Filling) (c c' : SideLengths) (C E : Piece T) (s : DiskDart T.2 → β) : Prop where
  subC : Sub T C
  subE : Sub T E
  disj : ∀ a b, C.dart a ≠ E.dart b
  turn : Turn E.filling (s ∘ E.dart)
  slotC : ∀ a, Slot C.filling.2 a → Slot T.2 (C.dart a) ∨ RingBase (Exposed C E) (C.dart a)
  slotE : ∀ a, Slot E.filling.2 a → Slot T.2 (E.dart a) ∨ RingBase (Exposed C E) (E.dart a)
  ring : ∀ d, Exposed C E d → diskCrossed T.2 d → ∃ b, Slot E.filling.2 b ∧
    (s d = s (E.dart b) ∨ s (diskFlip _ d) = s (E.dart b))
  keep : ∀ (o : Occurrence) x, o.height ≤ c.get o.side → o.height ≤ c'.get o.side →
    At T s (occSlot c o) x → At E.filling (s ∘ E.dart) (occSlot c' o) x

theorem RingBase.mono {R R' : DiskDart T.2 → Prop} (hR : ∀ d, R d → R' d) {a : DiskDart T.2} (h : RingBase R a) :
    RingBase R' a := ⟨h.1, hR _ h.2.1, hR _ h.2.2.1, h.2.2.2⟩

theorem at_cast {T : Filling} {s : DiskDart T.2 → β} {m n : ℕ} {x : β} (h : At T s m x) (e : m = n) : At T s n x := e ▸ h

theorem cut_left {L R p q : ℕ} {A : Disk p} {B : Disk q} {E : Filling} {r : DiskDart E.2 ≃ DiskDart B}
    {e : BridgeDart A B ≃ DiskDart T.2} (hT : T.1 = L + R + 2) (hj : p + 2 ≤ L)
    (hr : S48.IsReroot E ⟨q, B⟩ (newRoot q (.bridge .left p)) r) (hq : p + q + 2 = T.1) (hJ : BJoin A B T e)
    {s : DiskDart T.2 → β} (hs : Turn T s) : Cut T ⟨L, R⟩ ⟨L - p - 2, R⟩
      ⟨⟨p, A⟩, fun a => e (.inl (.inl a))⟩ ⟨E, (fun a => e (.inl (.inr a))) ∘ r⟩ s := by
  have hE : E.1 = q := hr.1
  have hcase : ∀ d, Exposed (T := T) ⟨⟨p, A⟩, fun a => e (.inl (.inl a))⟩ ⟨E, (fun a => e (.inl (.inr a))) ∘ r⟩ d →
      ¬ diskCrossed T.2 d := by
    intro d hd hc
    obtain ⟨x, rfl⟩ := e.surjective d
    rcases x with (a | a) | b
    · exact hd.1 a rfl
    · obtain ⟨b, rfl⟩ := r.surjective a; exact hd.2 b rfl
    · exact (hJ.2.2.1 (.inr b)).2 hc
  refine ⟨bridge_sub_left hJ hq, (bridge_sub_right hJ hq).reroot hr, fun a b h => ?_,
    (bridge_turn_right hJ hs).reroot hr, fun a ha => .inl (bridge_slot_left hJ hq ha),
    fun a ha => .inl (bridge_slot_right hJ hq ((reroot_slot hr).2 ha)), fun d hd hc => (hcase d hd hc).elim, ?_⟩
  · cases e.injective h
  · rintro ⟨_ | _, m⟩ x hm hm' hx <;> simp only [SideLengths.get] at hm hm'
    · refine At.reroot (at_cast (bridge_at_right hJ hq (m := L - p - 2 + 1 - m) (by omega)
        (at_cast hx (by simp only [occSlot]; omega))) (by simp only [occSlot, newRoot]; omega)) hr
        (by simp only [occSlot]; omega)
    · have hE' : (⟨L - p - 2, R⟩ : SideLengths).perimeter = q := by simp only [SideLengths.perimeter]; omega
      have hE'' : (⟨L, R⟩ : SideLengths).perimeter = T.1 := by simp only [SideLengths.perimeter]; omega
      simp only [occSlot, hE', hE''] at hx ⊢
      rcases Nat.lt_or_ge m R with h3 | h3
      · rw [Nat.mod_eq_of_lt (by omega)] at hx ⊢
        exact At.reroot (at_cast (bridge_at_right hJ hq (m := L - p - 2 + 2 + m) (by omega)
          (at_cast hx (by omega))) (by simp only [newRoot]; omega)) hr (by omega)
      · obtain rfl : m = R := by omega
        rw [show L + 2 + m = T.1 by omega, Nat.mod_self] at hx
        rw [show L - p - 2 + 2 + m = q by omega, Nat.mod_self]
        exact At.reroot (at_cast (bridge_at_root hJ hq hs (by omega) hx) rfl) hr (by omega)

theorem cut_right {L R p q : ℕ} {A : Disk p} {B : Disk q} {E : Filling} {r : DiskDart E.2 ≃ DiskDart B}
    {e : BridgeDart B A ≃ DiskDart T.2} (hT : T.1 = L + R + 2) (hj : p + 2 ≤ R)
    (hr : S48.IsReroot E ⟨q, B⟩ (newRoot q (.bridge .right p)) r) (hq : q + p + 2 = T.1) (hJ : BJoin B A T e)
    {s : DiskDart T.2 → β} (hs : Turn T s) : Cut T ⟨L, R⟩ ⟨L, R - p - 2⟩
      ⟨⟨p, A⟩, fun a => e (.inl (.inr a))⟩ ⟨E, (fun a => e (.inl (.inl a))) ∘ r⟩ s := by
  have hE : E.1 = q := hr.1
  have hcase : ∀ d, Exposed (T := T) ⟨⟨p, A⟩, fun a => e (.inl (.inr a))⟩ ⟨E, (fun a => e (.inl (.inl a))) ∘ r⟩ d →
      ¬ diskCrossed T.2 d := by
    intro d hd hc
    obtain ⟨x, rfl⟩ := e.surjective d
    rcases x with (a | a) | b
    · obtain ⟨b, rfl⟩ := r.surjective a; exact hd.2 b rfl
    · exact hd.1 a rfl
    · exact (hJ.2.2.1 (.inr b)).2 hc
  refine ⟨bridge_sub_right hJ hq, (bridge_sub_left hJ hq).reroot hr, fun a b h => ?_,
    (bridge_turn_left hJ hs).reroot hr, fun a ha => .inl (bridge_slot_right hJ hq ha),
    fun a ha => .inl (bridge_slot_left hJ hq ((reroot_slot hr).2 ha)), fun d hd hc => (hcase d hd hc).elim, ?_⟩
  · cases e.injective h
  · have key : ∀ m x, 1 ≤ m → m ≤ q → At T s m x → ∀ m', m' < q → (m' + (q - 1)) % q = m - 1 →
        At E (s ∘ (fun a => e (.inl (.inl a))) ∘ r) m' x := by
      intro m x h1 h2 hx m' hm' hmm
      refine At.reroot (At.mod (bridge_at_left hJ hq (m := m - 1) (by omega) (at_cast hx (by omega))) ?_) hr (by omega)
      rw [Nat.mod_eq_of_lt (show m - 1 < q by omega)]; exact hmm.symm
    rintro ⟨_ | _, m⟩ x hm hm' hx <;> simp only [SideLengths.get] at hm hm'
    · refine key _ x ?_ ?_ hx _ ?_ ?_ <;> simp only [occSlot]
      · omega
      · omega
      · omega
      · rw [show L + 1 - m + (q - 1) = (L + 1 - m - 1) + q by omega, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
    · have hE' : (⟨L, R - p - 2⟩ : SideLengths).perimeter = q := by simp only [SideLengths.perimeter]; omega
      have hE'' : (⟨L, R⟩ : SideLengths).perimeter = T.1 := by simp only [SideLengths.perimeter]; omega
      simp only [occSlot, hE', hE''] at hx ⊢
      rw [Nat.mod_eq_of_lt (by omega)] at hx
      refine key _ x (by omega) (by omega) hx _ (Nat.mod_lt _ (by omega)) ?_
      rw [Nat.mod_add_mod, show L + 2 + m + (q - 1) = (L + 2 + m - 1) + q by omega, Nat.add_mod_right,
        Nat.mod_eq_of_lt (by omega)]

theorem cut_face {L R p q : ℕ} {a : Side} {runs : List ℕ} {c' : SideLengths} {A : Disk p} {B : Disk q} {E : Filling}
    {r : DiskDart E.2 ≃ DiskDart B} {e : FaceDart A B (runWord a runs).length ≃ DiskDart T.2} (hT : T.1 = L + R + 2)
    (hc : lengthStep ⟨L, R⟩ (.face a runs) = some c') (h0 : 0 < runs.length) (hC : p = runs.sum)
    (hr : S48.IsReroot E ⟨q, B⟩ (newRoot q (.face a runs)) r) (hq : q + 2 = T.1 + runs.length)
    (hJ : FJoin A B (runWord a runs) T e)
    {s : DiskDart T.2 → β} (hs : Turn T s) : Cut T ⟨L, R⟩ c'
      ⟨⟨p, A⟩, fun a => e (.inl (.inl (.inl a)))⟩ ⟨E, (fun a => e (.inl (.inl (.inr a)))) ∘ r⟩ s := by
  have hE : E.1 = q := hr.1
  have H : RW A B (runWord a runs) := run_RW A B a h0 hC (by omega)
  have hct := run_true a runs
  have hq' : q + 2 = T.1 + ct (runWord a runs) true (runWord a runs).length := by rw [hct]; exact hq
  have hR : ∀ d, (∃ y, d = e (.inr y)) → Exposed (T := T) ⟨⟨p, A⟩, fun a => e (.inl (.inl (.inl a)))⟩
      ⟨E, (fun a => e (.inl (.inl (.inr a)))) ∘ r⟩ d := by
    rintro _ ⟨y, rfl⟩
    exact ⟨fun a h => absurd (e.injective h) (by simp), fun a h => absurd (e.injective h) (by simp)⟩
  refine ⟨face_sub_inner H hJ hq', (face_sub_outer H hJ hq').reroot hr, fun a b h => ?_,
    (face_turn_outer H hJ hs).reroot hr, fun a ha => .inr ((face_slot_inner H hJ hq' ha).mono hR),
    fun a ha => (face_slot_outer H hJ hq' ((reroot_slot hr).2 ha)).imp id (RingBase.mono hR), fun d hd hcr => ?_, ?_⟩
  · cases e.injective h
  · obtain ⟨x, rfl⟩ := e.surjective d
    rcases x with ((x | x) | b) | y
    · exact (hd.1 x rfl).elim
    · obtain ⟨b, rfl⟩ := r.surjective x; exact (hd.2 b rfl).elim
    · exact ((hJ.2.2.1 (.inl (.inr b))).2 hcr).elim
    · obtain ⟨b, h3, h4⟩ := face_links H hJ hs y
      obtain ⟨b, rfl⟩ := r.surjective b
      exact ⟨b, (reroot_slot hr).1 h3, h4⟩
  · have hT' : (⟨L, R⟩ : SideLengths).perimeter = T.1 := by simp only [SideLengths.perimeter]; omega
    have key : ∀ m x, 1 ≤ m → m < T.1 → At T s m x → ∀ m', m' < q →
        (m' + newRoot q (.face a runs)) % q = (runs.length + m - 2) % q →
        At E (s ∘ (fun a => e (.inl (.inl (.inr a)))) ∘ r) m' x := by
      intro m x h1 h2 hx m' hm' hmm
      refine At.reroot (At.mod (face_at H hJ hq' (m := m - 1) (by omega) (at_cast hx (by omega))) ?_) hr (by omega)
      rw [hct, show runs.length - 1 + (m - 1) = runs.length + m - 2 by omega]; exact hmm.symm
    have key0 : ∀ x, At T s 0 x → ∀ m', m' < q → (m' + newRoot q (.face a runs)) % q = 0 →
        At E (s ∘ (fun a => e (.inl (.inl (.inr a)))) ∘ r) m' x := by
      intro x hx m' hm' hmm
      refine At.reroot (At.mod (face_at_root H hJ hq' hs (by omega) hx) ?_) hr (by omega)
      rw [Nat.zero_mod]; exact hmm.symm
    simp only [lengthStep] at hc
    split_ifs at hc with hlen
    obtain rfl := Option.some.inj hc
    cases a <;> rintro ⟨_ | _, m⟩ x hm hm' hx <;>
      simp only [SideLengths.get, SideLengths.set, newRoot] at hm hm' hlen key key0 ⊢
    · refine key _ x ?_ ?_ hx _ ?_ ?_ <;> simp only [occSlot]
      · omega
      · omega
      · omega
      · congr 1; omega
    · have hE' : (⟨L + runs.length - 2, R⟩ : SideLengths).perimeter = q := by simp only [SideLengths.perimeter]; omega
      simp only [occSlot, hE', hT'] at hx ⊢
      rcases Nat.lt_or_ge m R with h3 | h3
      · rw [Nat.mod_eq_of_lt (by omega)] at hx ⊢
        exact key _ x (by omega) (by omega) hx _ (by omega) (by congr 1; omega)
      · obtain rfl : m = R := by omega
        rw [show L + 2 + m = T.1 by omega, Nat.mod_self] at hx
        rw [show L + runs.length - 2 + 2 + m = q by omega, Nat.mod_self]
        exact key0 x hx _ (by omega) (by simp)
    · refine key _ x ?_ ?_ hx _ ?_ ?_ <;> simp only [occSlot]
      · omega
      · omega
      · omega
      · rw [Nat.add_mod_mod, show L + 1 - m + (runs.length + q - 2) = runs.length + (L + 1 - m) - 2 + q by omega,
          Nat.add_mod_right]
    · have hE' : (⟨L, R + runs.length - 2⟩ : SideLengths).perimeter = q := by simp only [SideLengths.perimeter]; omega
      simp only [occSlot, hE', hT'] at hx ⊢
      rcases Nat.lt_or_ge m R with h3 | h3
      · rw [Nat.mod_eq_of_lt (by omega)] at hx
        refine key _ x (by omega) (by omega) hx _ (Nat.mod_lt _ (by omega)) ?_
        rw [Nat.mod_add_mod, Nat.add_mod_mod,
          show L + 2 + m + (runs.length + q - 2) = runs.length + (L + 2 + m) - 2 + q by omega, Nat.add_mod_right]
      · obtain rfl : m = R := by omega
        rw [show L + 2 + m = T.1 by omega, Nat.mod_self] at hx
        refine key0 x hx _ (Nat.mod_lt _ (by omega)) ?_
        rw [Nat.mod_add_mod, Nat.add_mod_mod, show L + 2 + m + (runs.length + q - 2) = q + q by omega]
        simp

theorem attach_cut {a : Step} {c c' : SideLengths} {C E : Piece T} (hT : T.1 = c.perimeter)
    (hc : lengthStep c a = some c') (h : Attach T a C E) {s : DiskDart T.2 → β} (hs : Turn T s) : Cut T c c' C E s := by
  obtain ⟨L, R⟩ := c
  change Cut T _ _ ⟨C.filling, C.dart⟩ ⟨E.filling, E.dart⟩ s
  rcases a with ⟨_ | _, j⟩ | ⟨a, runs⟩
  · obtain ⟨hC, E₀, r, e, hr, hq, hJ, h1, h2⟩ := h
    simp only [lengthStep] at hc
    split_ifs at hc with hj
    obtain rfl := Option.some.inj hc
    simp only [SideLengths.get] at hj
    subst hC
    rw [show C.dart = _ from funext h1, show E.dart = _ from funext h2]
    exact cut_left hT hj hr hq hJ hs
  · obtain ⟨hC, E₀, r, e, hr, hq, hJ, h1, h2⟩ := h
    simp only [lengthStep] at hc
    split_ifs at hc with hj
    obtain rfl := Option.some.inj hc
    simp only [SideLengths.get] at hj
    subst hC
    rw [show C.dart = _ from funext h1, show E.dart = _ from funext h2]
    exact cut_right hT hj hr hq hJ hs
  · obtain ⟨h0, hC, E₀, r, e, hr, hq, hJ, h1, h2⟩ := h
    rw [show C.dart = _ from funext h1, show E.dart = _ from funext h2]
    exact cut_face hT hc h0 hC hr hq hJ hs

end CriticalFK.P489.R
