import CriticalFK.P2239Gap

/-! P2239: a stretch of steps without triangles takes few labels off the rim (`Idle.count`). -/
noncomputable section
open Set
open scoped Classical
namespace CriticalFK.P2239
open I01 S03 S08 P1856 P2051 P2129 P2133 P656 P2238 P872 P873

variable {x : PalmSample} {n : S12.Address} {c : FanCaller (mp x)} {B : Finset S12.Address} {a T : ℕ}

/-- The neighbour v' of a lost label v lies in the child b. -/
def Into (x : PalmSample) (n : S12.Address) (B : Finset S12.Address) (a T : ℕ) (z : PeelState (mp x)) (b : S12.Address) (v' : ℕ) : Prop :=
  v' ≠ z.frame.active ∧ v' ≠ z.frame.target ∧ ∃ j t t' l, j < z.disk.filling.1 ∧ z.disk.boundary[j]? = some (sideNumber (bs (mp x) t)) ∧
    z.disk.boundary[(j+1) % z.disk.filling.1]? = some v' ∧ v' = sideNumber (bs (mp x) t') ∧ Lost x n B a T (bs (mp x) t) ∧
    a ≤ l ∧ l < T ∧ bs (mp x) t' ∈ At x n l ∧ bs (mp x) t' ∈ nameDarts x b

namespace Idle
variable (I : Idle x n B a T) (hc : mosaicCaller x n = some c)
include I hc

/-- A child is entered at one place only. -/
theorem into_one {z} (hz : mosaicState x n a = some z) {b} (hb : b ∈ B) : ∃ w, ∀ v', Into x n B a T z b v' → v' = w := by
  by_cases h0 : ∃ v', Into x n B a T z b v'
  swap
  · exact ⟨0, fun v' h => absurd ⟨v', h⟩ h0⟩
  obtain ⟨_, -, -, -, -, t₀, l, -, -, -, -, -, h1, h2, h3, h4⟩ := h0
  obtain ⟨σ, lo, hi, hh, H⟩ := I.kid_list hc hz hb h1 h2 h4 h3
  have vz := (I.alive hc).valid hz
  have f := P1118.state_fit hz
  have rim : ∀ {j t}, z.disk.boundary[j]? = some (sideNumber (bs (mp x) t)) → bs (mp x) t ∈ range z.disk.dart ∧ .inl t ∉ range z.disk.dart := fun h =>
    (bd_iff f.exact f.injective).1 (List.mem_of_getElem? h)
  have tgt : ∀ {t}, Lost x n B a T (bs (mp x) t) → sideNumber (bs (mp x) t) ≠ z.frame.target := by
    rintro t ⟨⟨l', g1, g2, g3⟩, -⟩ e
    obtain ⟨w, hw⟩ := I.state hc le_rfl
    have h5 : sideNumber (bs (mp x) t) ∈ w.disk.boundary := by
      rw [P1649.mem_boundary ((I.alive hc).valid hw), (I.shrink hc hz I.le.le le_rfl hw).1]; exact .inr (.inl e)
    have fw := P1118.state_fit hw
    exact disjoint_left.1 (at_st hc g2) g3 ⟨w, hw, ((bd_iff fw.exact fw.injective).1 h5).1⟩
  cases σ with
  | left =>
    refine ⟨(z.frame.left[hi - 1]?).getD 0, ?_⟩
    rintro v' ⟨a1, a2, j, t, t', l', b1, b2, b3, rfl, b4, -, -, -, b5⟩
    obtain ⟨y, y1, y2, y3⟩ := (H t' (rim b3).1 (rim b3).2).1 b5
    rcases next_cases vz b1 b2 b3 with h | h | ⟨w, h, h'⟩ | ⟨w, h, -⟩
    · exact absurd h a1
    · exact absurd h a2
    · obtain rfl : y = w := same_place (P1649.frame_nodup vz.2.1).1 y3 h
      have : y = hi - 1 := by
        by_contra hne
        rcases h' with h' | h'
        · simp only [SlotFrame.sideList] at hh; omega
        · exact b4.2 b hb ((H t (rim b2).1 (rim b2).2).2 ⟨y + 1, by omega, by omega, h'⟩)
      rw [← this, h]; rfl
    · exact (left_right vz.2.1 y3 h).elim
  | right =>
    refine ⟨(z.frame.right[lo]?).getD 0, ?_⟩
    rintro v' ⟨a1, a2, j, t, t', l', b1, b2, b3, rfl, b4, -, -, -, b5⟩
    obtain ⟨y, y1, y2, y3⟩ := (H t' (rim b3).1 (rim b3).2).1 b5
    rcases next_cases vz b1 b2 b3 with h | h | ⟨w, h, -⟩ | ⟨w, h, h'⟩
    · exact absurd h a1
    · exact absurd h a2
    · exact (left_right vz.2.1 h y3).elim
    · obtain rfl : y = w := same_place (P1649.frame_nodup vz.2.1).2.1 y3 h
      have : y = lo := by
        by_contra hne
        rcases h' with ⟨-, h'⟩ | ⟨w, rfl, h'⟩
        · exact tgt b4 h'
        · exact b4.2 b hb ((H t (rim b2).1 (rim b2).2).2 ⟨w, by omega, by omega, h'⟩)
      rw [← this, h]; rfl

/-- **Few labels are lost in a stretch.** -/
theorem count {m : ℕ} (hm : 0 < m) (hT : ∀ z, mosaicState x n a = some z → z.disk.filling ∉ TreeRun m) :
    {v | ∃ t, v = sideNumber (bs (mp x) t) ∧ Lost x n B a T (bs (mp x) t)}.encard ≤ ((B.card + 5) * m : ℕ) := by
  obtain ⟨z, hz⟩ := I.state hc I.le.le
  obtain ⟨w, hw⟩ := I.state hc le_rfl
  have vz := (I.alive hc).valid hz
  have vw := (I.alive hc).valid hw
  have f := P1118.state_fit hz
  have fw := P1118.state_fit hw
  have H : ∀ b, ∃ u, b ∈ B → ∀ v', Into x n B a T z b v' → v' = u := fun b => by
    by_cases hb : b ∈ B
    · obtain ⟨u, hu⟩ := I.into_one hc hz hb; exact ⟨u, fun _ => hu⟩
    · exact ⟨0, fun h => absurd h hb⟩
  choose g hg using H
  let X : Finset ℕ := {z.frame.active, z.frame.target, w.frame.active, (z.frame.left[w.frame.left.length - 1]?).getD 0} ∪ B.image g
  have hX : X.card + 1 ≤ B.card + 5 := by
    have h1 : X.card ≤ 4 + (B.image g).card := (Finset.card_union_le _ _).trans (Nat.add_le_add_right Finset.card_le_four _)
    have h2 : (B.image g).card ≤ B.card := Finset.card_image_le
    omega
  refine (few f hm (hT z hz) _ X ?_ ?_).trans (by exact_mod_cast Nat.mul_le_mul_right m hX)
  · rintro v ⟨t, rfl, ht⟩
    have h1 := I.dead hc ht hz
    have h2 : .inl (op (mp x) t) ∉ range z.disk.dart := (I.dead hc (t := op (mp x) t) (by rw [← flip_bs]; exact ht.flip) hz).2
    obtain ⟨h3, h4⟩ := both_rim f h1.1 h1.2 h2
    exact ⟨h3, t, rfl, h4⟩
  · rintro j v v' hj h1 h2 ⟨t, rfl, ht⟩ hv'
    have mem : v' = z.frame.active ∨ v' = z.frame.target ∨ v' = w.frame.active ∨ v' = (z.frame.left[w.frame.left.length - 1]?).getD 0 ∨ v' ∈ B.image g → v' ∈ X := by
      intro h; simp only [X, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton]; tauto
    apply mem
    by_cases e1 : v' = z.frame.active
    · exact .inl e1
    by_cases e2 : v' = z.frame.target
    · exact .inr (.inl e2)
    obtain ⟨t', rfl⟩ := rim_base f.exact (List.mem_of_getElem? h2)
    obtain ⟨h3, h4⟩ := (bd_iff f.exact f.injective).1 (List.mem_of_getElem? h2)
    have gone : sideNumber (bs (mp x) t) ∉ w.disk.boundary := fun h => by
      obtain ⟨⟨l, -, g2, g3⟩, -⟩ := ht
      exact disjoint_left.1 (at_st hc g2) g3 ⟨w, hw, ((bd_iff fw.exact fw.injective).1 h).1⟩
    by_cases h5 : bs (mp x) t' ∈ St x n T
    · -- the neighbour stays
      obtain ⟨w', hw', h5⟩ := h5
      cases hw.symm.trans hw'
      have h6 : sideNumber (bs (mp x) t') ∈ w.disk.boundary := (bd_iff fw.exact fw.injective).2 ⟨h5, fun h => h4 ((state_anti hc I.le.le hz hw).2 h)⟩
      obtain ⟨s1, s2⟩ := I.shrink hc hz I.le.le le_rfl hw
      rcases (P1649.mem_boundary vw).1 h6 with h | h | ⟨τ, y, hy⟩
      · exact .inr (.inr (.inl h))
      · exact absurd (h.trans s1) e2
      have hyl := (List.getElem?_eq_some_iff.1 hy).1
      have hy' := I.old hc hz I.le.le le_rfl hw hy
      have back : ∀ y', y' < (w.frame.sideList τ).length → (z.frame.sideList τ)[y']? = some (sideNumber (bs (mp x) t)) → False := fun y' g1 g2 =>
        gone ((P1649.mem_boundary vw).2 (.inr (.inr ⟨τ, y', by rw [s2 τ, List.getElem?_take, ite_eq_left g1]; exact g2⟩)))
      rcases next_cases vz hj h1 h2 with h | h | ⟨q, h, h'⟩ | ⟨q, h, h'⟩
      · exact absurd h e1
      · exact absurd h e2
      · cases τ with
        | right => exact (left_right vz.2.1 h hy').elim
        | left =>
          obtain rfl : y = q := same_place (P1649.frame_nodup vz.2.1).1 hy' h
          have hle : w.frame.left.length ≤ z.frame.left.length := by
            have := congrArg List.length (s2 .left); rw [List.length_take] at this; simp only [SlotFrame.sideList] at this; omega
          simp only [SlotFrame.sideList] at hyl
          have : y = w.frame.left.length - 1 := by
            by_contra hne
            rcases h' with h' | h'
            · omega
            · exact back (y+1) (by simp only [SlotFrame.sideList]; omega) h'
          refine .inr (.inr (.inr (.inl ?_)))
          rw [← this, h]; rfl
      · cases τ with
        | left => exact (left_right vz.2.1 hy' h).elim
        | right =>
          obtain rfl : y = q := same_place (P1649.frame_nodup vz.2.1).2.1 hy' h
          exfalso
          rcases h' with ⟨-, h'⟩ | ⟨u, rfl, h'⟩
          · exact gone ((P1649.mem_boundary vw).2 (.inr (.inl (h'.trans s1.symm))))
          · exact back u (by omega) h'
    · -- the neighbour is taken off by a child
      obtain ⟨l, g1, g2, g3⟩ := (between_iff hc I.le.le I.len).2 ⟨⟨z, hz, h3⟩, h5⟩
      have : ∃ b ∈ B, bs (mp x) t' ∈ nameDarts x b := by
        by_contra hno
        push Not at hno
        exact hv' ⟨t', rfl, ⟨l, g1, g2, g3⟩, hno⟩
      obtain ⟨b, hb, h6⟩ := this
      refine .inr (.inr (.inr (.inr (Finset.mem_image.2 ⟨b, hb, ?_⟩))))
      exact (hg b hb _ ⟨e1, e2, j, t, t', l, hj, h1, h2, rfl, ht, g1, g2, g3, h6⟩).symm
end Idle
end CriticalFK.P2239
