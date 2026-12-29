import CriticalFK.P1649Loc
import CriticalFK.P1649Tops

/-! P2115: two sequences of charts read as ONE family. The stages have an index type `ι` with a filter `F`; later `ι` is the union of two copies of ℕ and `F` is an ultrafilter on each of them, so that a property
settles along `F` iff the two sequences agree on it (`P2115Mix`). A `World` has names of callers, cuts, marked places of the rims (`RP`) and marked heights on a side at a cut (`HP`); `Ctx` is what the proof uses
of them. TRAP: heights are compared only at one side and one cut. -/
noncomputable section
open Set Filter Topology
open scoped Classical
namespace CriticalFK.P2115
open I01 S08 P965 P873 P1514 P1649

variable {ι : Type}

/-- True along F, or false along F. -/
def Settles (F : Filter ι) (p : ι → Prop) : Prop := (∀ᶠ j in F, p j) ∨ ∀ᶠ j in F, ¬ p j

namespace Settles
variable {F : Filter ι} {p q : ι → Prop}

theorem const (a : Prop) : Settles F fun _ => a := by
  by_cases h : a
  · exact .inl (.of_forall fun _ => h)
  · exact .inr (.of_forall fun _ => h)

theorem congr (h : Settles F p) (e : ∀ᶠ j in F, (q j ↔ p j)) : Settles F q :=
  h.imp (fun h => (h.and e).mono fun _ h => h.2.2 h.1) fun h => (h.and e).mono fun _ h k => h.1 (h.2.1 k)

theorem not (h : Settles F p) : Settles F fun j => ¬ p j := h.symm.imp id fun h => h.mono fun _ h k => k h

theorem and (h : Settles F p) (k : Settles F q) : Settles F fun j => p j ∧ q j := by
  rcases h with h | h
  · rcases k with k | k
    · exact .inl (h.and k)
    · exact .inr (k.mono fun _ k h => k h.2)
  · exact .inr (h.mono fun _ h k => h k.1)

theorem or (h : Settles F p) (k : Settles F q) : Settles F fun j => p j ∨ q j :=
  ((h.not.and k.not).not).congr (.of_forall fun j => by tauto)
end Settles

/-- Constant along F. -/
def Fixed {α : Type*} (F : Filter ι) (f : ι → α) : Prop := ∃ t, ∀ᶠ j in F, f j = t

namespace Fixed
variable {F : Filter ι} {α β : Type*}

theorem const (a : α) : Fixed F fun _ => a := ⟨a, .of_forall fun _ => rfl⟩

theorem map {f : ι → α} (h : Fixed F f) (g : α → β) : Fixed F fun j => g (f j) :=
  let ⟨t, h⟩ := h; ⟨g t, h.mono fun _ h => congrArg g h⟩

theorem prod {f : ι → α} {g : ι → β} (hf : Fixed F f) (hg : Fixed F g) : Fixed F fun j => (f j, g j) :=
  let ⟨s, hf⟩ := hf; let ⟨t, hg⟩ := hg; ⟨(s, t), (hf.and hg).mono fun _ h => Prod.ext h.1 h.2⟩

theorem list {f : α → ι → β} : ∀ l : List α, (∀ a ∈ l, Fixed F (f a)) → Fixed F fun j => l.map (f · j)
  | [], _ => const []
  | a :: l, h => ((h a (by simp)).prod (list l fun b hb => h b (by simp [hb]))).map fun q => q.1 :: q.2

theorem congr {f g : ι → α} (h : Fixed F f) (hg : ∀ᶠ j in F, g j = f j) : Fixed F g :=
  let ⟨t, h⟩ := h; ⟨t, (h.and hg).mono fun _ h => h.2.trans h.1⟩
end Fixed

theorem Settles.fixed {F : Filter ι} {p : ι → Prop} (h : Settles F p) : Fixed F p :=
  h.elim (fun h => ⟨True, h.mono fun _ h => eq_true h⟩) fun h => ⟨False, h.mono fun _ h => eq_false h⟩

/-- `P965.signature_fixed` along a filter. -/
theorem signature_fixed {F : Filter ι} [F.NeBot] {bs : ι → List (List ℕ)} {n : ℕ} (hn : ∀ᶠ j in F, (bs j).length = n)
    (h : ∀ r < n, ∀ q < n, ∀ b, Fixed F fun j => place (bs j) r q b) : Fixed F fun j => portSignature (bs j) := by
  have H : Fixed F fun j => (List.range n).map fun r => (List.range n).map fun q => (place (bs j) r q false, place (bs j) r q true) :=
    .list _ fun r hr => .list _ fun q hq =>
      (h r (List.mem_range.1 hr) q (List.mem_range.1 hq) _).prod (h r (List.mem_range.1 hr) q (List.mem_range.1 hq) _)
  obtain ⟨t, ht⟩ := H
  obtain ⟨j₀, h0, n0⟩ := (ht.and hn).exists
  refine ⟨portSignature (bs j₀), (ht.and hn).mono fun j ⟨hj, hn⟩ => signature_congr (hn.trans n0.symm) fun r hr q hq b => ?_⟩
  rw [hn] at hr hq
  have e := hj.trans h0.symm
  have e1 := List.map_inj_left.1 (List.map_inj_left.1 e r (List.mem_range.2 hr)) q (List.mem_range.2 hq)
  cases b
  · exact (Prod.ext_iff.1 e1).1
  · exact (Prod.ext_iff.1 e1).2

/-! ## Worlds -/

/-- A family of maps with names of callers and cuts, and marked places. -/
structure World where
  ι : Type
  F : Filter ι
  ne : F.NeBot
  x : ι → PalmSample
  /-- readers: callers which the charts explore -/
  Rd : (ι → S12.Address) → Prop
  /-- all callers -/
  Cal : (ι → S12.Address) → Prop
  Cut : (ι → S12.Address) → (ι → ℕ) → Prop
  /-- marked places of a rim -/
  RP : (ι → S12.Address) → (ι → ℤ) → Prop
  /-- marked heights on a side at a cut -/
  HP : (ι → S12.Address) → F14.Side → (ι → ℕ) → (ι → ℤ) → Prop

instance (W : World) : W.F.NeBot := W.ne

/-- The children with the numbers `s` of the callers `n`. -/
def kid (n : ι → S12.Address) (s : ι → ℕ) : ι → S12.Address := fun j => child (n j) (s j)

/-- What is used of the stages. -/
structure Ctx (W : World) : Prop where
  alive : ∀ n, W.Rd n → ∀ᶠ j in W.F, Alive (W.x j) (n j)
  known : ∀ n, W.Cal n → ∀ᶠ j in W.F, ∃ d, mosaicCaller (W.x j) (n j) = some d
  caller : ∀ n, W.Rd n → W.Cal n
  start : ∀ n, W.Rd n → W.Cut n fun _ => 0
  cut : ∀ n, W.Rd n → ∀ t, W.Cut n t → ∀ᶠ j in W.F, t j ≤ (mosaicTrace (W.x j) (n j)).length
  order : ∀ n, W.Rd n → ∀ t u, W.Cut n t → W.Cut n u → Settles W.F fun j => t j < u j
  tops : ∀ n, W.Rd n → ∀ t u, W.Cut n t → W.Cut n u → (∀ᶠ j in W.F, t j < u j) → ∀ s, Settles W.F fun j => Top (W.x j) (n j) (t j) (u j) s
  parent : ∀ n, W.Cal n → n = (fun _ => []) ∨ n = (fun _ => [0]) ∨ ∃ b, W.Rd b ∧ ∃ s, n = kid b s
  births : ∀ n, W.Rd n → ∀ s, W.Cal (kid n s) →
    (∀ᶠ j in W.F, ∃ e σ r, (mosaicTrace (W.x j) (n j))[birthStep (W.x j) (n j) (s j)]? = some e ∧ e.step = .face σ r) ∨
    ∃ t u σ, W.Cut n t ∧ W.Cut n u ∧ (∀ᶠ j in W.F, t j = birthStep (W.x j) (n j) (s j) ∧ u j = birthStep (W.x j) (n j) (s j) + 1 ∧
      ∃ e k, (mosaicTrace (W.x j) (n j))[birthStep (W.x j) (n j) (s j)]? = some e ∧ e.step = .bridge σ k) ∧
      ∀ y, W.HP n σ t y → (∀ᶠ j in W.F, (sideLen (W.x j) (n j) (u j) σ : ℤ) + 2 ≤ y j ∧ y j ≤ sideLen (W.x j) (n j) (t j) σ) →
        W.RP (kid n s) fun j => if σ = .left then sideLen (W.x j) (n j) (t j) σ - 1 - y j else y j - (sideLen (W.x j) (n j) (u j) σ + 2)
  sib : ∀ n, W.Rd n → ∀ s s', W.Cal (kid n s) → W.Cal (kid n s') → s ≠ s' →
    (∀ᶠ j in W.F, birthStep (W.x j) (n j) (s j) < birthStep (W.x j) (n j) (s' j)) ∨ ∀ᶠ j in W.F, birthStep (W.x j) (n j) (s' j) < birthStep (W.x j) (n j) (s j)
  roots : ∀ᶠ j in W.F, Disjoint (nameDarts (W.x j) []) (nameDarts (W.x j) [0])
  rp_congr : ∀ {n y y'}, W.RP n y → (∀ᶠ j in W.F, y' j = y j) → W.RP n y'
  rp_add : ∀ {n y}, W.RP n y → ∀ d : ℤ, W.RP n fun j => y j + d
  rp_const : ∀ {n}, W.Cal n → ∀ d : ℤ, W.RP n fun _ => d
  rp_full : ∀ {n}, W.Cal n → W.RP n fun j => rimLen (W.x j) (n j)
  rp_src : ∀ {n}, W.Rd n → W.RP n fun j => sourceAt (W.x j) (n j)
  rp_tgt : ∀ {n}, W.Rd n → W.RP n fun j => targetAt (W.x j) (n j)
  /-- **the order of two marked places of a rim settles** -/
  rp_lt : ∀ {n y y'}, W.Cal n → W.RP n y → W.RP n y' → Settles W.F fun j => y j < y' j
  hp_congr : ∀ {n s t y y'}, W.HP n s t y → (∀ᶠ j in W.F, y' j = y j) → W.HP n s t y'
  hp_add : ∀ {n s t y}, W.HP n s t y → ∀ d : ℤ, W.HP n s t fun j => y j + d
  hp_const : ∀ {n s t}, W.Rd n → W.Cut n t → ∀ d : ℤ, W.HP n s t fun _ => d
  hp_low : ∀ {n s t u}, W.Rd n → W.Cut n t → W.Cut n u → (∀ᶠ j in W.F, t j ≤ u j) →
    W.HP n s t (fun j => P965.low (W.x j) (n j) (t j) (u j) s) ∧ W.HP n s u (fun j => P965.low (W.x j) (n j) (t j) (u j) s)
  /-- **the order of two marked heights at one cut settles** -/
  hp_lt : ∀ {n s t y y'}, W.Rd n → W.Cut n t → W.HP n s t y → W.HP n s t y' → Settles W.F fun j => y j < y' j
  /-- a place which survives keeps its height -/
  hp_stay : ∀ {n s t u y}, W.Rd n → W.Cut n t → W.Cut n u → W.HP n s t y →
    (∀ᶠ j in W.F, y j ≤ P965.low (W.x j) (n j) (min (t j) (u j)) (max (t j) (u j)) s) → W.HP n s u y
  /-- from the rim to the first frame -/
  hp_left : ∀ {n y}, W.Rd n → W.RP n y → (∀ᶠ j in W.F, 0 ≤ y j ∧ y j < targetAt (W.x j) (n j)) → W.HP n .left (fun _ => 0) fun j => targetAt (W.x j) (n j) - 1 - y j
  hp_left' : ∀ {n y}, W.Rd n → W.RP n y → (∀ᶠ j in W.F, targetAt (W.x j) (n j) < y j ∧ y j < rimLen (W.x j) (n j)) →
    W.HP n .left (fun _ => 0) fun j => rimLen (W.x j) (n j) + targetAt (W.x j) (n j) - 1 - y j
  hp_right : ∀ {n y}, W.Rd n → W.RP n y → (∀ᶠ j in W.F, targetAt (W.x j) (n j) < y j ∧ y j ≤ rimLen (W.x j) (n j)) →
    W.HP n .right (fun _ => 0) fun j => y j - targetAt (W.x j) (n j) - 1
  hp_right' : ∀ {n y}, W.Rd n → W.RP n y → (∀ᶠ j in W.F, 0 ≤ y j ∧ y j < targetAt (W.x j) (n j)) →
    W.HP n .right (fun _ => 0) fun j => rimLen (W.x j) (n j) + y j - targetAt (W.x j) (n j) - 1

variable {W : World} {n : W.ι → S12.Address} {s : F14.Side} {y y' : W.ι → ℤ} {t u : W.ι → ℕ}

theorem Ctx.rp_le (C : Ctx W) (hn : W.Cal n) (H : W.RP n y) (H' : W.RP n y') : Settles W.F fun j => y j ≤ y' j :=
  (C.rp_lt hn H' H).not.congr (.of_forall fun _ => not_lt.symm)
theorem Ctx.rp_eq (C : Ctx W) (hn : W.Cal n) (H : W.RP n y) (H' : W.RP n y') : Settles W.F fun j => y j = y' j :=
  ((C.rp_le hn H H').and (C.rp_le hn H' H)).congr (.of_forall fun _ => le_antisymm_iff)
theorem Ctx.hp_le (C : Ctx W) (hn : W.Rd n) (ht : W.Cut n t) (H : W.HP n s t y) (H' : W.HP n s t y') : Settles W.F fun j => y j ≤ y' j :=
  (C.hp_lt hn ht H' H).not.congr (.of_forall fun _ => not_lt.symm)
theorem Ctx.hp_eq (C : Ctx W) (hn : W.Rd n) (ht : W.Cut n t) (H : W.HP n s t y) (H' : W.HP n s t y') : Settles W.F fun j => y j = y' j :=
  ((C.hp_le hn ht H H').and (C.hp_le hn ht H' H)).congr (.of_forall fun _ => le_antisymm_iff)

theorem Ctx.hp_side (C : Ctx W) (hn : W.Rd n) (ht : W.Cut n t) (s : F14.Side) : W.HP n s t fun j => (sideLen (W.x j) (n j) (t j) s : ℤ) :=
  C.hp_congr (C.hp_low (s := s) hn ht ht (.of_forall fun _ => le_rfl)).1 (.of_forall fun j => by rw [P965.low_self])

theorem Ctx.state (C : Ctx W) (hn : W.Rd n) (ht : W.Cut n t) : ∀ᶠ j in W.F, Alive (W.x j) (n j) ∧ ∃ z, mosaicState (W.x j) (n j) (t j) = some z :=
  ((C.alive n hn).and (C.cut n hn t ht)).mono fun _ h => ⟨h.1, state_some h.1 h.2⟩

/-- Two cuts are in one of three orders. -/
theorem Ctx.cases (C : Ctx W) (hn : W.Rd n) (ht : W.Cut n t) (hu : W.Cut n u) :
    (∀ᶠ j in W.F, t j < u j) ∨ (∀ᶠ j in W.F, t j = u j) ∨ ∀ᶠ j in W.F, u j < t j := by
  rcases C.order n hn t u ht hu with h1 | h1
  · exact .inl h1
  rcases C.order n hn u t hu ht with h2 | h2
  · exact .inr (.inr h2)
  · exact .inr (.inl ((h1.and h2).mono fun j h => le_antisymm (not_lt.1 h.2) (not_lt.1 h.1)))

theorem Ctx.first (C : Ctx W) (hn : W.Rd n) : ∀ᶠ j in W.F, Alive (W.x j) (n j) ∧ ∃ R T S, Start (W.x j) (n j) R T S :=
  (C.alive n hn).mono fun _ h => ⟨h, start_of h caller_valid⟩

/-! Labels with a marked place. -/

variable (W)

/-- The label `v j` is off the boundary, or in one of three marked places, at the cut `t` of the caller `n`. -/
def Home (n : W.ι → S12.Address) (t : W.ι → ℕ) (v : W.ι → ℕ) : Prop :=
  (∀ᶠ j in W.F, ¬ Bd (W.x j) (n j) (t j) (v j)) ∨ (∀ᶠ j in W.F, IsA (W.x j) (n j) (t j) (v j)) ∨
  (∀ᶠ j in W.F, IsT (W.x j) (n j) (t j) (v j)) ∨
  ∃ s y, W.HP n s t y ∧ ∀ᶠ j in W.F, ∃ g : ℕ, (g : ℤ) = y j ∧ On (W.x j) (n j) (t j) s g (v j)

variable {W} {v v' : W.ι → ℕ}

/-- **From one cut to all cuts of the caller.** -/
theorem Home.move (C : Ctx W) (hn : W.Rd n) (ht : W.Cut n t) (hu : W.Cut n u) (H : Home W n t v)
    (hb : ∀ᶠ j in W.F, Bd (W.x j) (n j) (t j) (v j)) : Home W n u v := by
  have st := C.state hn ht
  have su := C.state hn hu
  rcases C.cases hn ht hu with o | o | o
  · -- a later cut
    have o' := o.mono fun _ h => h.le
    rcases H with H | H | H | ⟨s, y, H, H1⟩
    · obtain ⟨j, h1, h2⟩ := (H.and hb).exists; exact absurd h2 h1
    · exact .inl ((H.and (o.and st)).mono fun j ⟨h1, h2, h3⟩ => h1.gone h3.1 h2)
    · exact .inr (.inr (.inl ((H.and (st.and su)).mono fun j ⟨h1, h2, h3⟩ => (isT_iff h2.1 h2.2 h3.2).1 h1)))
    · have hl := (C.hp_low (s := s) hn ht hu o').1
      rcases C.hp_lt hn ht H hl with h1 | h1
      · refine .inr (.inr (.inr ⟨s, y, C.hp_stay hn ht hu H ?_, ?_⟩))
        · filter_upwards [h1, o'] with j h1 h2; rw [min_eq_left h2, max_eq_right h2]; exact h1.le
        filter_upwards [H1, h1, o', st, su] with j ⟨g, h2, h3⟩ h4 h5 h6 h7
        exact ⟨g, h2, h3.new h6.1 h5 h7.2 (by omega)⟩
      · have key : Settles W.F fun j => IsA (W.x j) (n j) (u j) (v j) := by
          refine ((C.tops n hn t u ht hu o s).and (C.hp_eq hn ht H hl)).congr ?_
          filter_upwards [H1, o, st, su] with j ⟨g, h2, h3⟩ h5 h6 h7
          constructor
          · intro h8
            obtain ⟨h9, h10⟩ := (h3.later h6.1 h5 h7.2).2 h8
            have h11 : Top (W.x j) (n j) (t j) (u j) s := ⟨v j, h8, h9 ▸ h3⟩
            exact ⟨h11, by rw [h11.low h6.1 h5, ← h2, h9]⟩
          · rintro ⟨h11, h10⟩
            rw [h11.low h6.1 h5] at h10
            obtain ⟨w, h8, h9⟩ := h11
            have : g = sideLen (W.x j) (n j) (u j) s := by omega
            rw [← this] at h9; rw [h3.val h9]; exact h8
        rcases key with h2 | h2
        · exact .inr (.inl h2)
        · refine .inl ?_
          filter_upwards [H1, h1, h2, o, st, su] with j ⟨g, h3, h4⟩ h5 h6 h7 h8 h9 h10
          rcases (h4.later h8.1 h7 h9.2).1.1 h10 with h11 | h11
          · omega
          · exact h6 h11
  · -- the same step
    have e : ∀ᶠ j in W.F, ∀ w, (Bd (W.x j) (n j) (t j) w ↔ Bd (W.x j) (n j) (u j) w) ∧
        (IsA (W.x j) (n j) (t j) w ↔ IsA (W.x j) (n j) (u j) w) ∧ (IsT (W.x j) (n j) (t j) w ↔ IsT (W.x j) (n j) (u j) w) ∧
        ∀ s g, On (W.x j) (n j) (t j) s g w ↔ On (W.x j) (n j) (u j) s g w :=
      o.mono fun j h w => by rw [h]; exact ⟨.rfl, .rfl, .rfl, fun _ _ => .rfl⟩
    rcases H with H | H | H | ⟨s, y, H, H1⟩
    · exact .inl ((H.and e).mono fun j ⟨h1, h2⟩ h3 => h1 ((h2 _).1.2 h3))
    · exact .inr (.inl ((H.and e).mono fun j ⟨h1, h2⟩ => (h2 _).2.1.1 h1))
    · exact .inr (.inr (.inl ((H.and e).mono fun j ⟨h1, h2⟩ => (h2 _).2.2.1.1 h1)))
    · refine .inr (.inr (.inr ⟨s, y, C.hp_stay hn ht hu H ?_, (H1.and e).mono fun j ⟨⟨g, h1, h3⟩, h2⟩ => ⟨g, h1, ((h2 _).2.2.2 s g).1 h3⟩⟩))
      filter_upwards [H1, o] with j ⟨g, h1, h2⟩ h3
      rw [← h3, min_self, max_self, P965.low_self]; have := h2.len; omega
  · -- an earlier cut
    have o' := o.mono fun _ h => h.le
    rcases H with H | H | H | ⟨s, y, H, H1⟩
    · obtain ⟨j, h1, h2⟩ := (H.and hb).exists; exact absurd h2 h1
    · have key : ∀ s, (∀ᶠ j in W.F, On (W.x j) (n j) (u j) s (sideLen (W.x j) (n j) (t j) s) (v j)) ∨
          ∀ᶠ j in W.F, ¬ On (W.x j) (n j) (u j) s (sideLen (W.x j) (n j) (t j) s) (v j) := fun s =>
        (C.tops n hn u t hu ht o s).congr (H.mono fun j h1 => ⟨fun h2 => ⟨_, h1, h2⟩, fun ⟨w, h2, h3⟩ => by rw [h1.val h2]; exact h3⟩)
      have fin : ∀ s, (∀ᶠ j in W.F, On (W.x j) (n j) (u j) s (sideLen (W.x j) (n j) (t j) s) (v j)) → Home W n u v := fun s h1 =>
        .inr (.inr (.inr ⟨s, _, C.hp_congr (y' := fun j => (sideLen (W.x j) (n j) (t j) s : ℤ)) (C.hp_low (s := s) hn hu ht o').1 (by
          filter_upwards [h1, H, o, su] with j h1 h2 h3 h4
          rw [Top.low h4.1 h3 ⟨_, h2, h1⟩]), h1.mono fun j h => ⟨_, rfl, h⟩⟩))
      rcases key .left with h1 | h1
      · exact fin _ h1
      rcases key .right with h2 | h2
      · exact fin _ h2
      · refine .inl ?_
        filter_upwards [H, h1, h2, o, su] with j a1 a2 a3 a4 a5 a6
        obtain ⟨s, h3⟩ := a1.old a5.1 a4 a6
        cases s
        · exact a2 h3
        · exact a3 h3
    · exact .inr (.inr (.inl ((H.and (st.and su)).mono fun j ⟨h1, h2, h3⟩ => (isT_iff h2.1 h3.2 h2.2).2 h1)))
    · have hl := (C.hp_low (s := s) hn hu ht o').2
      rcases C.hp_lt hn ht H hl with h1 | h1
      · refine .inr (.inr (.inr ⟨s, y, C.hp_stay hn ht hu H ?_, ?_⟩))
        · filter_upwards [h1, o'] with j h1 h2; rw [min_eq_right h2, max_eq_left h2]; exact h1.le
        filter_upwards [H1, h1, o', st, su] with j ⟨g, h2, h3⟩ h4 h5 h6 h7
        exact ⟨g, h2, (h3.old h6.1 h5 h7.2).2 (by omega)⟩
      · refine .inl ?_
        filter_upwards [H1, h1, o', st, su] with j ⟨g, h2, h3⟩ h4 h5 h6 h7 h8
        have := (h3.old h6.1 h5 h7.2).1.1 h8
        omega

end CriticalFK.P2115
