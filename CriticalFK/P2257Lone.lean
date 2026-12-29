import CriticalFK.P2180Make

/-! P2257, part 1: contacts which are few, all with the number 0 on the consuming side, and pairwise far apart, are a drawing without long arcs (`lone_drawn`). -/
set_option autoImplicit false
noncomputable section
open Set Filter Topology
open scoped Classical
namespace CriticalFK.P2257
open I01 P965 P1645 P1647 P2180

variable {P : ℕ → ℝ} {S T : ℕ → List (ℕ × ℕ)}

/-- Two contacts are equal, or their places differ by more than any given number; all have the number 0 at T. -/
def Lone (S T : ℕ → List (ℕ × ℕ)) : Prop := ∀ N : ℕ, ∀ᶠ n in atTop, ∀ d d' b b' : ℕ, Con (S n) (T n) d b → Con (S n) (T n) d' b' → b = 0 ∧ (d = d' ∨ (N : ℤ) < |(d : ℤ) - d'|)

theorem lone_drawn (hP : Tendsto P atTop atTop) (H : Runny P S T) (F : Lone S T) : ∃ X : Finset ℝ, Drawn P S T false ∅ X := by
  obtain ⟨K,C,tm,σ,hσ,-,L,h1,h2⟩ := H
  -- an arc is empty from some size on, or one contact
  have two : ∀ a ∈ L, (∀ᶠ n in atTop, a.2.1 n ≤ a.1 n) ∨ ∀ᶠ n in atTop, a.1 n < a.2.1 n := fun a ha => C.le (h1 a ha).2.1 (h1 a ha).1
  let M := L.toFinset.filter fun a => ∀ᶠ n in atTop, a.1 n < a.2.1 n
  have hM : ∀ a ∈ M, a ∈ L ∧ ∀ᶠ n in atTop, a.1 n < a.2.1 n := fun a ha => ⟨List.mem_toFinset.1 (Finset.mem_filter.1 ha).1,(Finset.mem_filter.1 ha).2⟩
  have void : ∀ᶠ n in atTop, ∀ a ∈ L.toFinset, a ∉ M → a.2.1 n ≤ a.1 n := by
    refine (Finset.eventually_all _).2 fun a ha => ?_
    rcases two a (List.mem_toFinset.1 ha) with h | h
    · exact h.mono fun n h _ => h
    · exact .of_forall fun n h' => (h' (Finset.mem_filter.2 ⟨ha,h⟩)).elim
  have full : ∀ᶠ n in atTop, ∀ a ∈ M, a.1 n < a.2.1 n := (Finset.eventually_all _).2 fun a ha => (hM a ha).2
  have con : ∀ {n : ℕ} {d b : ℤ}, (∃ (v d' b' : ℕ), (v,d') ∈ S n ∧ (v,b') ∈ T n ∧ (d' : ℤ) = d ∧ (b' : ℤ) = b) ↔ ∃ d' b' : ℕ, Con (S n) (T n) d' b' ∧ (d' : ℤ) = d ∧ (b' : ℤ) = b := by
    intro n d b
    constructor
    · rintro ⟨v,d',b',k1,k2,k3,k4⟩; exact ⟨d',b',⟨v,k1,k2⟩,k3,k4⟩
    · rintro ⟨d',b',⟨v,k1,k2⟩,k3,k4⟩; exact ⟨v,d',b',k1,k2,k3,k4⟩
  have key : ∀ᶠ n in atTop, (∀ a ∈ M, ∃ d : ℕ, (d : ℤ) = a.1 n ∧ Con (S n) (T n) d 0) ∧ ∀ d b : ℕ, Con (S n) (T n) d b → b = 0 ∧ ∃ a ∈ M, (d : ℤ) = a.1 n := by
    filter_upwards [h2, void, full, F 0] with n k1 k2 k3 k4
    have st : ∀ a ∈ M, ∃ d : ℕ, (d : ℤ) = a.1 n ∧ Con (S n) (T n) d 0 ∧ a.2.2 n + σ * a.1 n = 0 := by
      intro a ha
      obtain ⟨d,b,h,e1,e2⟩ := con.1 ((k1 (a.1 n) (a.2.2 n + σ * a.1 n)).2 ⟨a,(hM a ha).1,le_rfl,k3 a ha,rfl⟩)
      obtain rfl := (k4 d d b b h h).1
      exact ⟨d,e1,h,by rw [← e2]; rfl⟩
    refine ⟨fun a ha => (st a ha).imp fun d h => ⟨h.1,h.2.1⟩,fun d b h => ?_⟩
    have b0 := (k4 d d b b h h).1
    obtain ⟨a,ha,e1,e2,e3⟩ := (k1 d b).1 (con.2 ⟨d,b,h,rfl,rfl⟩)
    have aM : a ∈ M := by
      by_contra hn
      have := k2 a (List.mem_toFinset.2 ha) hn
      omega
    obtain ⟨d',e4,-,e5⟩ := st a aM
    refine ⟨b0,a,aM,?_⟩
    subst b0
    rcases hσ with rfl | rfl <;> push_cast at e3 <;> omega
  obtain ⟨lm,hl⟩ : ∃ lm : (ℕ → ℤ) → ℝ, ∀ y, K y → Lim P y (lm y) :=
    ⟨fun y => if h : ∃ l, Lim P y l then h.choose else 0,fun y hy => by have := Tame.lim hP (tm y hy); simp only [this, dite_true]; exact this.choose_spec⟩
  have kM : ∀ a ∈ M, K a.1 := fun a ha => (h1 a (hM a ha).1).1
  -- the same limit: the same contact
  have same : ∀ a ∈ M, ∀ a' ∈ M, lm a.1 = lm a'.1 → ∀ᶠ n in atTop, a.1 n = a'.1 n := by
    intro a ha a' ha' e
    rcases tm _ (C.sub (kM a ha) (kM a' ha')) with ⟨c,hc⟩ | ⟨c,hc,h⟩
    · filter_upwards [hc, key, F c.natAbs] with n k1 k2 k3
      obtain ⟨d,e1,e2⟩ := k2.1 a ha
      obtain ⟨d',e1',e2'⟩ := k2.1 a' ha'
      rcases (k3 d d' 0 0 e2 e2').2 with h | h
      · rw [← e1, ← e1', h]
      · have k1 : a.1 n - a'.1 n = c := k1
        rw [e1, e1', k1, Int.natCast_natAbs] at h
        exact (lt_irrefl _ h).elim
    · refine (hc (tendsto_nhds_unique h ?_)).elim
      have := (hl _ (kM a ha)).sub (hl _ (kM a' ha'))
      rw [e, sub_self] at this
      refine Tendsto.congr (fun n => ?_) this
      push_cast; ring
  let X := M.image fun a => lm a.1
  have hz : ∀ x, ∃ a, x ∈ X → a ∈ M ∧ lm a.1 = x := fun x => by
    by_cases hx : x ∈ X
    · obtain ⟨a,ha,e⟩ := Finset.mem_image.1 hx; exact ⟨a,fun _ => ⟨ha,e⟩⟩
    · exact ⟨default,fun h => (hx h).elim⟩
  choose zz hzz using hz
  have same' : ∀ᶠ n in atTop, ∀ a ∈ M, a.1 n = (zz (lm a.1)).1 n := (Finset.eventually_all _).2 fun a ha => by
    have := hzz _ (Finset.mem_image_of_mem (fun a : Tri => lm a.1) ha)
    exact same a ha _ this.1 this.2.symm
  refine ⟨X,⟨fun _ _ => 0,fun _ _ => 0,fun _ _ => 0,fun x => (zz x).1,by simp,fun x hx => ?_,?_,?_⟩,?_,by simp,by simp,by simp,by simp⟩
  · have := hl _ (kM _ (hzz x hx).1)
    rwa [(hzz x hx).2] at this
  · filter_upwards [key] with n k
    refine ⟨by simp,fun x hx => ?_⟩
    obtain ⟨d,e,-⟩ := k.1 _ (hzz x hx).1
    rw [← e]; exact Int.natCast_nonneg _
  · filter_upwards [key, same'] with n k k' d b
    constructor
    · intro h
      obtain ⟨b0,a,ha,e⟩ := k.2 d b h
      exact .inr ⟨_,Finset.mem_image_of_mem _ ha,e.trans (k' a ha),b0⟩
    · rintro (⟨a,ha,-⟩ | ⟨x,hx,e,rfl⟩)
      · exact absurd ha (Finset.notMem_empty _)
      · obtain ⟨d',e',h⟩ := k.1 _ (hzz x hx).1
        obtain rfl : d' = d := by exact_mod_cast e'.trans e.symm
        exact h
  · filter_upwards [F 0] with n k d b b' h h'
    rw [(k d d b b' h h').1, (k d d b' b h' h).1]

end CriticalFK.P2257
