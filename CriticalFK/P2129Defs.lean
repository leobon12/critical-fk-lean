import CriticalFK.P2051Join
import CriticalFK.P2051Plan
import CriticalFK.P2138
import CriticalFK.P2045Seen
import CriticalFK.P1629Leaf
import CriticalFK.P865Full

/-! P2129: `P2051.Gap3` with one more premise in `Held.openSlot`: the consuming piece has a flag. Here: the statement, the darts which a piece
uses up (`Cons`), and the disks: a base in a disk whose triangle lies outside is on the rim (`bd_iff`). -/
noncomputable section
open Set
open scoped Classical
namespace CriticalFK.P2129
open I01 S03 P1856 P2051 P872 IGBlueprint

/-- `P2051.Held` with the repaired clause `openSlot`. -/
structure HeldR (S : Scene) : Prop where
  apart : ∀ a c t, S.flag a = some t → S.flag c = some t → a.1 = c.1
  seen : ∀ Z, S.Covers Z → ∀ t, (S.tile t ∩ pt '' Z).Nonempty → ∃ a, S.flag a = some t
  openSlot : ∀ Z, S.Covers Z → ∀ k y n t, Slot S k y n (label S t) → (∃ c u, c.1 = k ∧ S.flag c = some u) → (S.tile t ∩ pt '' Z).Nonempty →
    ∃ a y' p, S.flag a = some t ∧ Open S a y' p
  rim : ∀ k y n v a t, Slot S k y n v → request S k = some (.terminal a t) → ∃ pc D, S.piece k = some pc ∧
    pc.terminalDisk = some D ∧ ((v,n) ∈ port S k false 0 ∨ ∃ m, (v,m) ∈ port S k false 1 ∧ n + m = D.1)

/-- The repaired text of `P2051.Gap3`. -/
def Gap3R : Prop := Base → ∃ N : ℕ → ℕ, ∀ S : Scene, S.Fit → Plain S → Facts S (N S.data.1) ∧ HeldR S

section disk
variable {n : ℕ+} {M : ST1.Decorated n} {D : EmbeddedDisk M}

/-- The base of the triangle of a flag. -/
abbrev bs (M : ST1.Decorated n) (t : ST1.Flag n) : TutteSide M := .inr (triangleOf M t)
/-- The flag behind the base. -/
abbrev op (M : ST1.Decorated n) (t : ST1.Flag n) : ST1.Flag n := ST1.across M.1.val (if t.1.1 ∈ M.2 then 2 else 0) t

theorem flip_bs (t : ST1.Flag n) : tutteFlip M (bs M t) = bs M (op M t) := P70.tutteFlip_triangleOf M t

theorem flip_mem (hD : Exact D) {d} (h : d ∈ range D.dart) : tutteFlip M d ∈ range D.dart := by
  obtain ⟨a, rfl⟩ := h; exact ⟨_, hD.1 a⟩

theorem flip_iff (hD : Exact D) {d} : tutteFlip M d ∈ range D.dart ↔ d ∈ range D.dart :=
  ⟨fun h => by simpa only [P70.tutteFlip_involutive M d] using flip_mem hD h, flip_mem hD⟩

theorem seam_mem (hD : Exact D) {t} (h : .inl t ∈ range D.dart) : .inl (seam M t) ∈ range D.dart := by
  obtain ⟨a, ha⟩ := h; exact hD.good.has_seam ha

theorem base_mem (hD : Exact D) {t} (h : .inl t ∈ range D.dart) : bs M t ∈ range D.dart := by
  have key : ∀ t, .inl t ∈ range D.dart → ¬ P70.firstFlag M t → bs M t ∈ range D.dart := by
    rintro t ⟨a, ha⟩ hf
    exact ⟨_, by rw [hD.2.2 a ((hD.2.1 a).2 ⟨t, ha⟩), ha, P70.tutteNext_second M t hf]⟩
  by_cases hf : P70.firstFlag M t
  · have := key _ (seam_mem hD h) fun h' => (P70.firstFlag_seam M t).1 h' hf
    rwa [bs, P70.triangleOf_seam] at this
  · exact key t h hf

/-- **Rims.** -/
theorem bd_iff (hD : Exact D) (hi : Function.Injective D.dart) {t} : sideNumber (bs M t) ∈ D.boundary ↔ bs M t ∈ range D.dart ∧ .inl t ∉ range D.dart := by
  have key : ∀ u, P70.firstFlag M u → (sideNumber (bs M u) ∈ D.boundary ↔ bs M u ∈ range D.dart ∧ .inl u ∉ range D.dart) := fun u hu => by
    have h1 : P1685.Opens M u (sideNumber (bs M u)) := ⟨seam M u, triangleOf M u, P70.tutteNext_first M u hu,
      by rw [P70.tutteNext_second M _ fun h' => (P70.firstFlag_seam M u).1 h' hu, P70.triangleOf_seam], rfl⟩
    rw [P1629.rim_iff hD hi h1]
    refine and_congr_left fun _ => ⟨fun ⟨d, hd, e⟩ => P656.sideNumber_injective e ▸ hd, fun h => ⟨_, h, rfl⟩⟩
  by_cases hf : P70.firstFlag M t
  · exact key t hf
  · have h2 := key (seam M t) (by by_contra h; exact h ((P70.firstFlag_seam M t).2 hf))
    rw [bs, P70.triangleOf_seam] at h2
    refine h2.trans (and_congr_right fun _ => not_congr ⟨fun h => ?_, seam_mem hD⟩)
    simpa only [P70.seam_involutive M t] using seam_mem hD h

theorem seam_iff (hD : Exact D) {t} : .inl (seam M t) ∈ range D.dart ↔ .inl t ∈ range D.dart :=
  ⟨fun h => by simpa only [P70.seam_involutive M t] using seam_mem hD h, seam_mem hD⟩
end disk
end CriticalFK.P2129
