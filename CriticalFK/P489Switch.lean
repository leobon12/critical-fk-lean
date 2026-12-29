import CriticalFK.P489RAttach

/-! P489: where a vertex of the frontier goes in one step: it keeps its place, or it becomes the tip of the other side, or
it leaves with a detached piece. -/
noncomputable section
open scoped Classical
namespace CriticalFK.P489.R
open S03 Function I01 S08 S48 F14

variable {T : Filling} {β : Type*}

theorem bridge_at_mid {p q : ℕ} {A : Disk p} {B : Disk q} {e : BridgeDart A B ≃ DiskDart T.2} {s : DiskDart T.2 → β}
    (h : BJoin A B T e) (hT : p + q + 2 = T.1) (hs : Turn T s) {x : β} (hp : 0 < p)
    (hx : At T s (p + 1) x) : At ⟨p, A⟩ (fun a => s (e (.inl (.inl a)))) 0 x := by
  obtain ⟨a, ha⟩ := bd_exists A hp 0
  obtain ⟨b, hb, rfl⟩ := hx
  rw [h.2.2.2 _ (by omega), iter_mid] at hb
  refine ⟨a, ha, ?_⟩
  rw [← Option.some.inj hb, ← join_turn h hs (.inr true)]
  change _ = s (e (bridgeNext A B (.inr false)))
  rw [next_false ha]

/-- Where the occurrence `o` of the vertex `x` goes. -/
def Move (T : Filling) (a : Step) (c c' : SideLengths) (E : Piece T) (s : DiskDart T.2 → β) : Prop :=
  ∀ (o : Occurrence) x, o.height ≤ c.get o.side → At T s (occSlot c o) x →
    (o.height ≤ c'.get o.side ∧ At E.filling (s ∘ E.dart) (occSlot c' o) x) ∨
    At E.filling (s ∘ E.dart) (occSlot c' ⟨o.side.other, c'.get o.side.other⟩) x ∨
    ∃ j, a = .bridge o.side j ∧ c.get o.side ≤ o.height + j

theorem move_left {L R p q : ℕ} {A : Disk p} {B : Disk q} {E : Filling} {r : DiskDart E.2 ≃ DiskDart B}
    {e : BridgeDart A B ≃ DiskDart T.2} (hT : T.1 = L + R + 2) (hj : p + 2 ≤ L)
    (hr : S48.IsReroot E ⟨q, B⟩ (newRoot q (.bridge .left p)) r) (hq : p + q + 2 = T.1) (hJ : BJoin A B T e)
    {s : DiskDart T.2 → β} {x : β} (hx : At T s (p + 2) x) :
    At E (s ∘ (fun a => e (.inl (.inr a))) ∘ r) (occSlot ⟨L - p - 2, R⟩ ⟨.right, R⟩) x := by
  have hE : E.1 = q := hr.1
  have hE' : (⟨L - p - 2, R⟩ : SideLengths).perimeter = q := by simp only [SideLengths.perimeter]; omega
  simp only [occSlot, hE']
  rw [show L - p - 2 + 2 + R = q by omega, Nat.mod_self]
  exact At.reroot (at_cast (bridge_at_right hJ hq (m := 0) (by omega) hx) rfl) hr (by omega)

theorem move_right {L R p q : ℕ} {A : Disk p} {B : Disk q} {E : Filling} {r : DiskDart E.2 ≃ DiskDart B}
    {e : BridgeDart B A ≃ DiskDart T.2} (hT : T.1 = L + R + 2) (hj : p + 2 ≤ R)
    (hr : S48.IsReroot E ⟨q, B⟩ (newRoot q (.bridge .right p)) r) (hq : q + p + 2 = T.1) (hJ : BJoin B A T e)
    {s : DiskDart T.2 → β} (hs : Turn T s) {x : β} (hx : At T s (q + 1) x) :
    At E (s ∘ (fun a => e (.inl (.inl a))) ∘ r) (occSlot ⟨L, R - p - 2⟩ ⟨.left, L⟩) x := by
  have hE : E.1 = q := hr.1
  simp only [occSlot]
  rw [show L + 1 - L = 1 by omega]
  refine At.reroot (At.mod (bridge_at_mid hJ hq hs (by omega) hx) ?_) hr (by omega)
  change 0 % q = (1 + (q - 1)) % q
  rw [show 1 + (q - 1) = q by omega, Nat.mod_self, Nat.zero_mod]

theorem move_face {L R p q : ℕ} {a : Side} {runs : List ℕ} {A : Disk p} {B : Disk q} {E : Filling}
    {r : DiskDart E.2 ≃ DiskDart B} {e : FaceDart A B (runWord a runs).length ≃ DiskDart T.2} (hT : T.1 = L + R + 2)
    (h1 : runs.length = 1) (hL : 1 ≤ (⟨L, R⟩ : SideLengths).get a) (hC : p = runs.sum)
    (hr : S48.IsReroot E ⟨q, B⟩ (newRoot q (.face a runs)) r) (hq : q + 2 = T.1 + runs.length)
    (hJ : FJoin A B (runWord a runs) T e) {s : DiskDart T.2 → β} (hs : Turn T s) {x : β}
    (hx : At T s (occSlot ⟨L, R⟩ ⟨a, (⟨L, R⟩ : SideLengths).get a⟩) x) {c' : SideLengths}
    (hc : lengthStep ⟨L, R⟩ (.face a runs) = some c') :
    At E (s ∘ (fun a => e (.inl (.inl (.inr a)))) ∘ r) (occSlot c' ⟨a.other, c'.get a.other⟩) x := by
  have hE : E.1 = q := hr.1
  have H : RW A B (runWord a runs) := run_RW A B a (by omega) hC (by omega)
  have hct := run_true a runs
  have hq' : q + 2 = T.1 + ct (runWord a runs) true (runWord a runs).length := by rw [hct]; exact hq
  simp only [lengthStep] at hc
  split_ifs at hc with hlen
  obtain rfl := Option.some.inj hc
  cases a <;> simp only [SideLengths.get, SideLengths.set, newRoot, Side.other, occSlot] at hx hL hr ⊢
  · rw [show L + 1 - L = 0 + 1 by omega] at hx
    have h2 := face_at H hJ hq' (m := 0) (by omega) hx
    rw [hct, h1] at h2
    refine At.reroot (At.mod h2 ?_) hr ?_
    · simp only [SideLengths.perimeter]
      rw [Nat.add_zero, h1, show L + 1 - 2 + 2 + R = L + 1 - 2 + R + 2 by omega, Nat.mod_self]
    · simp only [SideLengths.perimeter]; rw [hE]; exact (Nat.mod_lt _ (by omega)).trans_le (by omega)
  · rw [show (L + 2 + R) % (⟨L, R⟩ : SideLengths).perimeter = 0 by
      simp only [SideLengths.perimeter]; rw [show L + 2 + R = L + R + 2 by omega, Nat.mod_self]] at hx
    rw [show L + 1 - L = 1 by omega]
    refine At.reroot (At.mod (face_at_root H hJ hq' hs (by omega) hx) ?_) hr (by omega)
    change 0 % q = (1 + (runs.length + q - 2) % q) % q
    rw [h1, Nat.add_mod_mod, show 1 + (1 + q - 2) = q by omega, Nat.mod_self, Nat.zero_mod]

theorem attach_move {a : Step} {c c' : SideLengths} {C E : Piece T} (hT : T.1 = c.perimeter)
    (hc : lengthStep c a = some c') (h : Attach T a C E) {s : DiskDart T.2 → β} (hs : Turn T s) : Move T a c c' E s := by
  intro o x h1 hx
  by_cases h2 : o.height ≤ c'.get o.side
  · exact .inl ⟨h2, (attach_cut hT hc h hs).keep o x h1 h2 hx⟩
  right
  obtain ⟨L, R⟩ := c
  obtain ⟨t, m⟩ := o
  have hh := h
  rcases a with ⟨_ | _, j⟩ | ⟨a, runs⟩
  · obtain ⟨hC, E₀, r, e, hr, hq, hJ, e1, e2⟩ := h
    simp only [lengthStep] at hc
    split_ifs at hc with hj
    obtain rfl := Option.some.inj hc
    simp only [SideLengths.get] at hj
    cases t <;> simp only [SideLengths.get, SideLengths.set] at h1 h2 hj
    · by_cases h3 : L ≤ m + j
      · exact .inr ⟨j, rfl, h3⟩
      · left
        subst hC
        rw [show E.dart = _ from funext e2]
        refine move_left hT hj hr hq hJ (at_cast hx ?_)
        simp only [occSlot]; omega
    · exact absurd h1 h2
  · obtain ⟨hC, E₀, r, e, hr, hq, hJ, e1, e2⟩ := h
    simp only [lengthStep] at hc
    split_ifs at hc with hj
    obtain rfl := Option.some.inj hc
    simp only [SideLengths.get] at hj
    have hp : T.1 = L + R + 2 := hT
    cases t <;> simp only [SideLengths.get, SideLengths.set] at h1 h2 hj
    · exact absurd h1 h2
    · by_cases h3 : R ≤ m + j
      · exact .inr ⟨j, rfl, h3⟩
      · left
        subst hC
        rw [show E.dart = _ from funext e2]
        refine move_right hT hj hr hq hJ hs (at_cast hx ?_)
        simp only [occSlot, SideLengths.perimeter]
        rw [Nat.mod_eq_of_lt (by omega)]; omega
  · obtain ⟨h0, hC, E₀, r, e, hr, hq, hJ, e1, e2⟩ := h
    have hc' := hc
    simp only [lengthStep] at hc
    split_ifs at hc with hlen
    obtain rfl := Option.some.inj hc
    left
    have h4 : t = a ∧ runs.length = 1 ∧ m = (⟨L, R⟩ : SideLengths).get a ∧ 1 ≤ (⟨L, R⟩ : SideLengths).get a := by
      cases a <;> cases t <;> simp only [SideLengths.get, SideLengths.set] at h1 h2 hlen ⊢
      · exact ⟨trivial, by omega, by omega, by omega⟩
      · omega
      · omega
      · exact ⟨trivial, by omega, by omega, by omega⟩
    obtain ⟨rfl, h5, rfl, h6⟩ := h4
    rw [show E.dart = _ from funext e2]
    exact move_face hT h5 h6 hC hr hq hJ hs hx hc'

end CriticalFK.P489.R
