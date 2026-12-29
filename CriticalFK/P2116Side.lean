import CriticalFK.P2116Arcs
import CriticalFK.P2115All
import CriticalFK.P1649Read

/-! P2116: the numbers of the created labels on the two sides of a reader (`Base`): at one cut they are arcs on both sides. They are arcs at all later cuts (`Base.later`), a new active slot has the place where it was before (`Base.active`),
and a consumer which reads a side from the active slot down sees finitely many values whose coincidences settle (`Base.side`). -/
noncomputable section
open Set Filter Topology
open scoped Classical
namespace CriticalFK.P2116
open I01 P965 P1649
open P2115 (Settles World Ctx)

/-- Left -1, right 1. -/
def sg : F14.Side → ℤ
  | .left => -1
  | .right => 1
def oth : F14.Side → F14.Side
  | .left => .right
  | .right => .left

theorem sg_oth (s : F14.Side) : sg (oth s) = -sg s := by cases s <;> simp [sg, oth]
theorem sg_or (s : F14.Side) : sg s = 1 ∨ sg s = -1 := by cases s <;> simp [sg]
theorem side_or (s s' : F14.Side) : s' = s ∨ s' = oth s := by cases s <;> cases s' <;> simp [oth]
theorem mul_or {a b : ℤ} (ha : a = 1 ∨ a = -1) (hb : b = 1 ∨ b = -1) : a * b = 1 ∨ a * b = -1 := by rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;> simp

variable {W : World} {n : W.ι → S12.Address} {t u : W.ι → ℕ} {s : F14.Side} {N : W.ι → ℕ → ℤ → Prop}

abbrev len (W : World) (n : W.ι → S12.Address) (t : W.ι → ℕ) (s : F14.Side) (j : W.ι) : ℤ := (sideLen (W.x j) (n j) (t j) s : ℤ)

/-- The label at the height y of the side s has the number d; the target has the height -1, the active slot the length of the side. -/
def Rs (W : World) (N : W.ι → ℕ → ℤ → Prop) (n : W.ι → S12.Address) (t : W.ι → ℕ) (s : F14.Side) (j : W.ι) (y d : ℤ) : Prop :=
  ∃ v, Dep (W.x j) (n j) (t j) s (len W n t s j - y) v ∧ N j v d

/-- The label at the place y of the rim has the number d. -/
def Rr (W : World) (N : W.ι → ℕ → ℤ → Prop) (n : W.ι → S12.Address) (j : W.ι) (y d : ℤ) : Prop := ∃ (p v : ℕ), (p : ℤ) = y ∧ Rim (W.x j) (n j) p v ∧ N j v d

theorem marks_hp (C : Ctx W) (hn : W.Rd n) (ht : W.Cut n t) : Marks W.F {y | W.HP n s t y} := ⟨C.hp_congr, C.hp_add, C.hp_lt hn ht⟩
theorem marks_rp (C : Ctx W) (hn : W.Cal n) : Marks W.F {y | W.RP n y} := ⟨C.rp_congr, C.rp_add, C.rp_lt hn⟩

/-- **The numbers at the reader n**, read at the cut t: arcs on each side s, up to the active slot if e s = 1; the offsets of one side are in 𝒱 s. -/
structure Base (W : World) (N : W.ι → ℕ → ℤ → Prop) (n : W.ι → S12.Address) (t : W.ι → ℕ) (𝒱 : F14.Side → Set (W.ι → ℤ)) (ρ : ℤ) (e : F14.Side → ℤ) : Prop where
  rd : W.Rd n
  cut : W.Cut n t
  dir : ρ = 1 ∨ ρ = -1
  old : ∀ᶠ j in W.F, ∀ v d, N j v d → Lies (W.x j) (n j) v → Bd (W.x j) (n j) (t j) v
  early : ∀ t', W.Cut n t' → (∀ᶠ j in W.F, t j ≤ t' j) ∨ ∀ᶠ j in W.F, ∀ v d, N j v d → ¬ Bd (W.x j) (n j) (t' j) v
  top : (∀ s, e s = 0 ∨ e s = 1) ∧ ∃ s, e s = 1
  arcs : ∀ s, Arcs W.F {y | W.HP n s t y} (𝒱 s) (ρ * sg s) (fun _ => -1) (fun j => len W n t s j + e s) (Rs W N n t s)
  same : ∀ s, ∀ V ∈ 𝒱 s, ∀ V' ∈ 𝒱 s, Settles W.F fun j => V j = V' j
  far : ∀ t', W.Cut n t' → ∀ V ∈ 𝒱 .left, ∀ V' ∈ 𝒱 .right, Settles W.F fun j => len W n t' .left j + len W n t' .right j - ρ * (V j - V' j) = 0

namespace Base
variable {𝒱 : F14.Side → Set (W.ι → ℤ)} {ρ : ℤ} {e : F14.Side → ℤ}

theorem bd_of (C : Ctx W) (B : Base W N n t 𝒱 ρ e) : ∀ᶠ j in W.F, ∀ v d l, N j v d → Bd (W.x j) (n j) l v → Bd (W.x j) (n j) (t j) v :=
  ((B.old).and (C.alive n B.rd)).mono fun _ h v d _ h1 h2 => h.1 v d h1 (h2.lies h.2)

/-- **At a later cut**, below the active slot. -/
theorem later (C : Ctx W) (B : Base W N n t 𝒱 ρ e) (hu : W.Cut n u) (o : ∀ᶠ j in W.F, t j ≤ u j) (s : F14.Side) :
    Arcs W.F {y | W.HP n s u y} (𝒱 s) (ρ * sg s) (fun _ => -1) (fun j => len W n u s j) (Rs W N n u s) := by
  have M := marks_hp (s := s) C B.rd B.cut
  have M' := marks_hp (s := s) C B.rd hu
  obtain ⟨l1, l2⟩ := C.hp_low (s := s) B.rd B.cut hu o
  have hl : ∀ᶠ j in W.F, (P965.low (W.x j) (n j) (t j) (u j) s : ℤ) ≤ len W n t s j ∧ (P965.low (W.x j) (n j) (t j) (u j) s : ℤ) ≤ len W n u s j :=
    o.mono fun j h => ⟨by exact_mod_cast low_le le_rfl h s, by exact_mod_cast low_le h le_rfl s⟩
  have a1 := (B.arcs s).clamp M (C.hp_const B.rd B.cut (-1)) l1 (hl.mono fun j h => ⟨le_rfl, by rcases B.top.1 s with e | e <;> omega⟩)
  have st := (C.state B.rd B.cut).and (C.state B.rd hu)
  have a2 : Arcs W.F {y | W.HP n s u y} (𝒱 s) (ρ * sg s) (fun _ => -1) (fun j => (P965.low (W.x j) (n j) (t j) (u j) s : ℤ)) (Rs W N n u s) := by
    refine a1.slide (c := fun _ => 0) M' M (fun y hy hb => ?_) (fun V hV => by simpa using hV) (.of_forall fun j => by simp) ?_
    · refine C.hp_congr (C.hp_stay B.rd B.cut hu hy ?_) (.of_forall fun j => by simp)
      filter_upwards [hb, o] with j h1 h2
      rw [min_eq_left h2, max_eq_right h2]; exact h1.2.le
    · filter_upwards [st, o, hl, B.bd_of C] with j ⟨⟨H, h1⟩, _, h2⟩ h3 h4 h5 y d h6 h7
      simp only [len] at h4
      simp only [Rs, len, add_zero]
      refine exists_congr fun v => and_congr_left fun hN => ?_
      constructor
      · rintro (⟨a, b⟩ | ⟨a, b⟩ | ⟨g, a, b⟩)
        · omega
        · exact .inr (.inl ⟨by omega, (isT_iff H h1 h2).2 b⟩)
        · exact .inr (.inr ⟨g, by omega, (b.old H h3 h1).2 (by omega)⟩)
      · rintro (⟨a, b⟩ | ⟨a, b⟩ | ⟨g, a, b⟩)
        · omega
        · exact .inr (.inl ⟨by omega, (isT_iff H h1 h2).1 b⟩)
        · exact .inr (.inr ⟨g, by omega, b.new H h3 h2 (by omega)⟩)
  refine a2.glue (.none ?_) (hl.mono fun j h => ⟨by omega, h.2⟩)
  filter_upwards [st, o, B.bd_of C] with j ⟨⟨H, h1⟩, _, h2⟩ h3 h5 y d h6 h7
  simp only [Rs, len] at h7 ⊢
  rintro ⟨v, ⟨a, b⟩ | ⟨a, b⟩ | ⟨g, a, b⟩, hN⟩
  · omega
  · omega
  · have := (b.old H h3 h1).1.1 (h5 _ _ _ hN (b.bd H)); omega

/-- **The active slot** of a later cut, at its place at the first cut. -/
theorem active (C : Ctx W) (B : Base W N n t 𝒱 ρ e) (hu : W.Cut n u) (o : ∀ᶠ j in W.F, t j ≤ u j) :
    (∀ᶠ j in W.F, ∀ v d, IsA (W.x j) (n j) (u j) v → ¬ N j v d) ∨ ∃ s, W.HP n s t (fun j => len W n u s j) ∧ (∀ᶠ j in W.F, -1 ≤ len W n u s j ∧ len W n u s j < len W n t s j + e s) ∧
      ∀ᶠ j in W.F, ∀ d, Rs W N n u s j (len W n u s j) d ↔ Rs W N n t s j (len W n u s j) d := by
  have st := (C.state B.rd B.cut).and (C.state B.rd hu)
  rcases C.cases B.rd B.cut hu with q | q | q
  · -- an old slot of a side
    have go : ∀ s, (∀ᶠ j in W.F, Top (W.x j) (n j) (t j) (u j) s) → ∃ s, W.HP n s t (fun j => len W n u s j) ∧ (∀ᶠ j in W.F, -1 ≤ len W n u s j ∧ len W n u s j < len W n t s j + e s) ∧
        ∀ᶠ j in W.F, ∀ d, Rs W N n u s j (len W n u s j) d ↔ Rs W N n t s j (len W n u s j) d := fun s hs => ⟨s, C.hp_congr (C.hp_low (s := s) B.rd B.cut hu o).1 (by
        filter_upwards [hs, st, q] with j h1 h2 h3
        rw [len, ← h1.low h2.1.1 h3]), (hs.and st).mono fun j h => by have := h.1.lt; simp only [len]; rcases B.top.1 s with e | e <;> omega, by
        filter_upwards [hs, st, q] with j ⟨v, h1, h2⟩ ⟨⟨H, _⟩, _⟩ h3 d
        have a : Dep (W.x j) (n j) (u j) s (len W n u s j - len W n u s j) v := .inl ⟨by ring, h1⟩
        have b : Dep (W.x j) (n j) (t j) s (len W n t s j - len W n u s j) v := .inr (.inr ⟨_, by ring, h2⟩)
        exact ⟨fun ⟨w, k1, k2⟩ => ⟨v, b, k1.val a ▸ k2⟩, fun ⟨w, k1, k2⟩ => ⟨v, a, k1.val b ▸ k2⟩⟩⟩
    rcases C.tops n B.rd t u B.cut hu q .left with h1 | h1
    · exact .inr (go _ h1)
    rcases C.tops n B.rd t u B.cut hu q .right with h2 | h2
    · exact .inr (go _ h2)
    refine .inl ?_
    filter_upwards [h1, h2, st, q, B.bd_of C] with j a1 a2 ⟨⟨H, _⟩, _⟩ h3 h5 v d hv hN
    obtain ⟨s, hs⟩ := hv.old H h3 (h5 _ _ _ hN (hv.bd H))
    cases s
    · exact a1 ⟨v, hv, hs⟩
    · exact a2 ⟨v, hv, hs⟩
  · obtain ⟨s, hs⟩ := B.top.2
    refine .inr ⟨s, C.hp_congr (C.hp_side B.rd B.cut s) (q.mono fun j h => by simp only [len, h]), q.mono fun j h => by simp only [len, h, hs]; omega, q.mono fun j h d => ?_⟩
    simp only [Rs, len] ; rw [h]
  · obtain ⟨j, h1, h2⟩ := (o.and q).exists; exact absurd h2 (not_lt.2 h1)

/-- **A consumer which reads a side from the active slot down to the height lo.** -/
theorem side (C : Ctx W) (B : Base W N n t 𝒱 ρ e) (hu : W.Cut n u) (s : F14.Side) {lo : W.ι → ℤ} (hlo : W.HP n s u lo) (hr : ∀ᶠ j in W.F, -1 ≤ lo j ∧ lo j ≤ len W n u s j)
    {R : W.ι → ℤ → ℤ → Prop} (hR : ∀ᶠ j in W.F, ∀ d b, R j d b ↔ ∃ y, lo j ≤ y ∧ y < len W n u s j + 1 ∧ Rs W N n u s j y d ∧ b = len W n u s j - y) :
    ∃ 𝒲, (∀ V ∈ 𝒲, ∀ V' ∈ 𝒲, Settles W.F fun j => V j = V' j) ∧ Vals W.F (-(ρ * sg s)) 𝒲 R := by
  rcases B.early u hu with o | o
  swap
  · refine ⟨∅, by simp, .none ?_⟩
    filter_upwards [hR, o, C.state B.rd hu] with j a b ⟨H, _⟩ d c h
    obtain ⟨y, -, -, ⟨v, h1, h2⟩, -⟩ := (a d c).1 h
    refine b v d h2 ?_
    rcases h1 with ⟨-, h⟩ | ⟨-, h⟩ | ⟨g, -, h⟩
    · exact h.bd H
    · exact h.bd H
    · exact h.bd H
  have hκ := mul_or B.dir (sg_or s)
  have sq : (ρ * sg s) * (ρ * sg s) = 1 := by rcases hκ with h | h <;> rw [h] <;> norm_num
  let 𝒲 : Set (W.ι → ℤ) := {z | ∃ V ∈ 𝒱 s, ∀ j, z j = len W n u s j + ρ * sg s * V j} ∪ {z | ∃ V ∈ 𝒱 (oth s), ∀ j, z j = ρ * sg s * V j - len W n u (oth s) j}
  have M' := marks_hp (s := s) C B.rd hu
  have hs := C.hp_side B.rd hu s
  have far : ∀ V ∈ 𝒱 s, ∀ V' ∈ 𝒱 (oth s), Settles W.F fun j => len W n u s j + ρ * sg s * V j = ρ * sg s * V' j - len W n u (oth s) j := fun V hV V' hV' => by
    cases s with
    | left => exact (B.far u hu V hV V' hV').congr (.of_forall fun j => by simp only [sg, oth]; constructor <;> intro h <;> linarith)
    | right => exact (B.far u hu V' hV' V hV).congr (.of_forall fun j => by simp only [sg, oth]; constructor <;> intro h <;> linarith)
  have mul : ∀ V V' : W.ι → ℤ, Settles W.F (fun j => V j = V' j) → Settles W.F fun j => ρ * sg s * V j = ρ * sg s * V' j := fun V V' h =>
    h.congr (.of_forall fun j => by rcases hκ with h | h <;> rw [h] <;> constructor <;> intro h <;> linarith)
  refine ⟨𝒲, ?_, ?_⟩
  · rintro z (⟨V, hV, hz⟩ | ⟨V, hV, hz⟩) z' (⟨V', hV', hz'⟩ | ⟨V', hV', hz'⟩)
    · exact (mul _ _ (B.same s V hV V' hV')).congr (.of_forall fun j => by rw [hz, hz']; exact add_right_inj _)
    · exact (far V hV V' hV').congr (.of_forall fun j => by rw [hz, hz'])
    · exact (far V' hV' V hV).congr (.of_forall fun j => by rw [hz, hz']; exact eq_comm)
    · exact (mul _ _ (B.same _ V hV V' hV')).congr (.of_forall fun j => by rw [hz, hz']; exact sub_left_inj)
  -- below the active slot, and the active slot
  have p1 : Vals W.F (-(ρ * sg s)) 𝒲 fun j d b => ∃ y, lo j ≤ y ∧ y < len W n u s j ∧ Rs W N n u s j y d ∧ b = len W n u s j + (-1) * y :=
    ((B.later C hu o s).clamp M' hlo hs (hr.mono fun j h => ⟨h.1, le_rfl⟩)).vals M' (by rw [neg_mul, sq]) (.inr rfl) hs (.of_forall fun j => by ring)
      (fun V hV => .inl ⟨V, hV, fun j => by ring⟩) (.of_forall fun j d b => .rfl)
  have p2 : Vals W.F (-(ρ * sg s)) 𝒲 fun j d b => Rs W N n u s j (len W n u s j) d ∧ b = 0 := by
    have act : ∀ s', ∀ᶠ j in W.F, ∀ d, Rs W N n u s j (len W n u s j) d ↔ Rs W N n u s' j (len W n u s' j) d := fun s' => (C.state B.rd hu).mono fun j ⟨H, z, hz⟩ d => by
      have k : ∀ s, Dep (W.x j) (n j) (u j) s (len W n u s j - len W n u s j) z.frame.active := fun s => .inl ⟨by ring, z, hz, rfl⟩
      exact ⟨fun ⟨w, k1, k2⟩ => ⟨_, k s', k1.val (k s) ▸ k2⟩, fun ⟨w, k1, k2⟩ => ⟨_, k s, k1.val (k s') ▸ k2⟩⟩
    rcases B.active C hu o with a | ⟨s', a1, a2, a3⟩
    · refine .none ?_
      filter_upwards [a] with j a d b
      rintro ⟨⟨v, ⟨h0, h⟩ | ⟨h0, h⟩ | ⟨g, h0, h⟩, hN⟩, -⟩
      · exact a v d h hN
      · omega
      · have := h.len; simp only [len] at h0; omega
    · refine (B.arcs s').point_vals (marks_hp C B.rd B.cut) (b₀ := fun _ => 0) a1 a2 (.const _) (fun V hV => ?_) ?_
      · rcases side_or s s' with rfl | rfl
        · exact .inl ⟨V, hV, fun j => by linear_combination (len W n u s' j) * sq⟩
        · exact .inr ⟨V, hV, fun j => by rw [sg_oth]; linear_combination (-(len W n u (oth s) j)) * sq⟩
      · filter_upwards [a3, act s'] with j a b d c
        rw [b, a]
  refine (p1.or p2).congr ?_
  filter_upwards [hR, hr] with j a r d b
  rw [a]
  constructor
  · rintro ⟨y, h1, h2, h3, h4⟩
    rcases (Int.lt_add_one_iff.1 h2).lt_or_eq with h5 | h5
    · exact .inl ⟨y, h1, h5, h3, by rw [h4]; ring⟩
    · subst h5; exact .inr ⟨h3, by rw [h4]; ring⟩
  · rintro (⟨y, h1, h2, h3, h4⟩ | ⟨h3, h4⟩)
    · exact ⟨y, h1, by omega, h3, by rw [h4]; ring⟩
    · exact ⟨_, r.2, by omega, h3, by rw [h4]; ring⟩

end Base
end CriticalFK.P2116
