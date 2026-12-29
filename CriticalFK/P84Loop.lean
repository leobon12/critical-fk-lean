import CriticalFK.P84Return
import CriticalFK.P84Words
import CriticalFK.P70Perimeters
import CriticalFK.P70Permutations

/-! Traversal of one interface: the links of a loop are listed cyclically and
the Tutte sides split along the ring of its triangles. -/
noncomputable section
open scoped Classical
namespace CriticalFK.P84
open Equiv ST1 S03 P70

variable {n : ℕ+} (M : Decorated n)

abbrev comp (t : Flag n) : Interface M.1.val M.2 :=
  (interfaceGraph M.1.val M.2).connectedComponentMk t

/-- One step along the loop: cross the link, then the triangle. -/
def step : Perm (Flag n) := (seam_involutive M).toPerm * (across_involutive M.1.val 1).toPerm

theorem step_apply (t : Flag n) : step M t = seam M (across M.1.val 1 t) := rfl
theorem step_bit (t : Flag n) : (step M t).2 = t.2 := by
  rw [step_apply, seam_bit, across_bit, Bool.not_not]
theorem step_comp (t : Flag n) : comp M (step M t) = comp M t :=
  (seam_component M _).trans (link_component M t)

theorem iter_bit (t : Flag n) (j : ℕ) : ((step M)^[j] t).2 = t.2 := by
  induction j with
  | zero => rfl
  | succ j ih => rw [Function.iterate_succ_apply', step_bit, ih]

theorem iter_comp (t : Flag n) (j : ℕ) : comp M ((step M)^[j] t) = comp M t := by
  induction j with
  | zero => rfl
  | succ j ih => rw [Function.iterate_succ_apply', step_comp, ih]

theorem comp_cycle (t u : Flag n) (h : comp M u = comp M t) :
    (step M).SameCycle t u ∨ (step M).SameCycle t (seam M u) := by
  have hs : ∀ u, ((step M).SameCycle t u ∨ (step M).SameCycle t (seam M u)) ↔
      ((step M).SameCycle t (seam M u) ∨ (step M).SameCycle t (seam M (seam M u))) := by
    intro u; rw [seam_involutive M u, or_comm]
  have ha : ∀ u, ((step M).SameCycle t (across M.1.val 1 u) ∨
      (step M).SameCycle t (seam M (across M.1.val 1 u))) ↔
      ((step M).SameCycle t u ∨ (step M).SameCycle t (seam M u)) := by
    intro u
    have h1 : (step M).SameCycle t (seam M (across M.1.val 1 u)) ↔ (step M).SameCycle t u := by
      rw [← step_apply]; exact Perm.sameCycle_apply_right
    have h2 : (step M).SameCycle t (across M.1.val 1 u) ↔ (step M).SameCycle t (seam M u) := by
      have : seam M u = step M (across M.1.val 1 u) := by
        rw [step_apply, across_involutive]
      rw [this]; exact Perm.sameCycle_apply_right.symm
    rw [h1, h2, or_comm]
  have := reachable_invariant (interfaceGraph M.1.val M.2)
    (fun u => (step M).SameCycle t u ∨ (step M).SameCycle t (seam M u)) (fun a b hab => by
      apply propext
      rcases hab.2 with (h | h) | (h | h)
      · rw [← h, ha]
      · rw [← h]; exact hs a
      · rw [← h, ha]
      · rw [← h]; exact (hs b).symm) (SimpleGraph.ConnectedComponent.eq.mp h)
  exact this.mpr (Or.inl .rfl)

/-- The two links of the triangle reached after `j` steps. -/
def link (t : Flag n) (j : ℕ) (b : Bool) : Flag n :=
  if b then (step M)^[j] t else seam M ((step M)^[j] t)

theorem link_bit {t : Flag n} (ht : t.2 = false) (j : ℕ) (b : Bool) : (link M t j b).2 = !b := by
  cases b
  · change (seam M _).2 = _; rw [seam_bit, iter_bit, ht]
  · change ((step M)^[j] t).2 = _; rw [iter_bit, ht]; rfl

theorem link_comp (t : Flag n) (j : ℕ) (b : Bool) : comp M (link M t j b) = comp M t := by
  cases b
  · exact (seam_component M _).trans (iter_comp M t j)
  · exact iter_comp M t j

def linkEquiv {t : Flag n} (ht : t.2 = false) :
    Fin (Function.minimalPeriod (step M) t) × Bool ≃ {u : Flag n // comp M u = comp M t} :=
  Equiv.ofBijective (fun x => ⟨link M t x.1.val x.2, link_comp M t _ _⟩) ⟨by
    rintro ⟨i, b⟩ ⟨j, c⟩ h
    have h := congrArg Subtype.val h
    dsimp only at h
    have hb := congrArg Prod.snd h
    rw [link_bit M ht, link_bit M ht] at hb
    have hb' : b = c := by simpa using hb
    subst hb'
    have h2 : (step M)^[i.val] t = (step M)^[j.val] t := by
      cases b
      · exact (seam_involutive M).injective h
      · exact h
    rw [Fin.ext (Function.iterate_injOn_Iio_minimalPeriod i.isLt j.isLt h2)], by
    rintro ⟨u, hu⟩
    have hp : 0 < Function.minimalPeriod (step M) t :=
      Function.minimalPeriod_pos_of_mem_periodicPts ((step M).injective.mem_periodicPts t)
    rcases comp_cycle M t u hu with h | h <;> obtain ⟨j, hj⟩ := h.exists_nat_pow_eq <;>
      rw [Perm.coe_pow] at hj
    · refine ⟨⟨⟨j % _, Nat.mod_lt _ hp⟩, true⟩, Subtype.ext ?_⟩
      change (step M)^[_] t = u
      rw [Function.iterate_mod_minimalPeriod_eq, hj]
    · refine ⟨⟨⟨j % _, Nat.mod_lt _ hp⟩, false⟩, Subtype.ext ?_⟩
      change seam M ((step M)^[_] t) = u
      rw [Function.iterate_mod_minimalPeriod_eq, hj, seam_involutive]⟩

theorem period_eq {t : Flag n} (ht : t.2 = false) : Function.minimalPeriod (step M) t =
    bluePerimeter M (comp M t) + redPerimeter M (comp M t) := by
  have h := Fintype.card_congr (linkEquiv M ht)
  have h2 := interface_flags_count M (comp M t)
  rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_bool, Fintype.card_subtype] at h
  change _ = (interfaceFlags M (comp M t)).card at h
  omega

theorem link_edge (t : Flag n) (j : ℕ) (b : Bool) :
    (link M t j b).1.1 = ((step M)^[j] t).1.1 := by
  cases b
  · exact seam_edge M _
  · rfl

theorem blue_count {t : Flag n} (ht : t.2 = false) :
    (Finset.univ.filter (fun i : Fin (Function.minimalPeriod (step M) t) =>
      ((step M)^[i.val] t).1.1 ∈ M.2)).card = bluePerimeter M (comp M t) := by
  let S := Finset.univ.filter (fun i : Fin (Function.minimalPeriod (step M) t) =>
      ((step M)^[i.val] t).1.1 ∈ M.2)
  have h : (S ×ˢ (Finset.univ : Finset Bool)).card = (Finset.univ.filter (fun u : Flag n =>
      comp M u = comp M t ∧ u.1.1 ∈ M.2)).card := by
    refine Finset.card_bij (fun x _ => link M t x.1.val x.2) ?_ ?_ ?_
    · rintro ⟨i, b⟩ hi
      simp only [S, Finset.mem_product, Finset.mem_filter, Finset.mem_univ, true_and,
        and_true] at hi ⊢
      exact ⟨link_comp M t _ _, by rw [link_edge]; exact hi⟩
    · intro x _ y _ h
      exact (linkEquiv M ht).injective (Subtype.ext h)
    · intro u hu
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hu
      obtain ⟨x, hx⟩ := (linkEquiv M ht).surjective ⟨u, hu.1⟩
      have hx' : link M t x.1.val x.2 = u := congrArg Subtype.val hx
      refine ⟨x, ?_, hx'⟩
      simp only [S, Finset.mem_product, Finset.mem_filter, Finset.mem_univ, true_and, and_true]
      rw [← link_edge M t _ x.2, hx']; exact hu.2
  rw [Finset.card_product, Finset.card_univ, Fintype.card_bool] at h
  change S.card = _
  unfold bluePerimeter
  rw [← h]; omega

/-- Darts outside the ring: links of other loops and all bases. -/
abbrev Outside (t : Flag n) := {u : Flag n // comp M u ≠ comp M t} ⊕ TutteTriangle M

def outFlip (t : Flag n) : Outside M t → Outside M t
  | .inl u => .inl ⟨across M.1.val 1 u.val, 
      fun h => u.property ((link_component M u.val).symm.trans h)⟩
  | .inr q => .inr (triangleOf M (otherSeam M (triangleFlag M q)))

theorem outFlip_invol (t : Flag n) : Function.Involutive (outFlip M t) := by
  rintro (u | q)
  · exact congrArg Sum.inl (Subtype.ext (across_involutive M.1.val 1 u.val))
  · have h := tutteFlip_involutive M (.inr q)
    exact congrArg Sum.inr (Sum.inr.inj h)

def splitEquiv {t : Flag n} (ht : t.2 = false) :
    Outside M t ⊕ (Fin (Function.minimalPeriod (step M) t) × Bool) ≃ TutteSide M :=
  Equiv.ofBijective (Sum.elim (Sum.elim (fun u => .inl u.val) .inr)
      (fun x => .inl (link M t x.1.val x.2))) ⟨by
    rintro ((u | q) | x) ((u' | q') | x') h
    · rw [Subtype.ext (Sum.inl.inj h)]
    · cases h
    · exact (u.property (by rw [Sum.inl.inj h]; exact link_comp M t _ _)).elim
    · cases h
    · rw [Sum.inr.inj h]
    · cases h
    · exact (u'.property (by rw [← Sum.inl.inj h]; exact link_comp M t _ _)).elim
    · cases h
    · rw [(linkEquiv M ht).injective (Subtype.ext (Sum.inl.inj h))], by
    rintro (u | q)
    · by_cases hu : comp M u = comp M t
      · obtain ⟨x, hx⟩ := (linkEquiv M ht).surjective ⟨u, hu⟩
        exact ⟨.inr x, congrArg (fun z : {u : Flag n // comp M u = comp M t} =>
          (Sum.inl z.val : TutteSide M)) hx⟩
      · exact ⟨.inl (.inl ⟨u, hu⟩), rfl⟩
    · exact ⟨.inl (.inr q), rfl⟩⟩

def loopCut {t : Flag n} (ht : t.2 = false) :
    RingCut (Outside M t) (Fin (Function.minimalPeriod (step M) t)) (TutteSide M) where
  a := (outFlip_invol M t).toPerm
  s := cycP _
  w i := decide (((step M)^[i.val] t).1.1 ∈ M.2)
  base i := .inr (triangleOf M ((step M)^[i.val] t))
  inj := by
    intro i j h
    rcases (triangleOf_eq_iff M _ _).mp (Sum.inr.inj h) with h | h
    · exact Fin.ext (Function.iterate_injOn_Iio_minimalPeriod i.isLt j.isLt h.symm)
    · have := congrArg Prod.snd h
      rw [seam_bit, iter_bit, iter_bit, ht] at this
      cases this
  trans := cycP_trans
  al := tutteFlipPerm M
  ph := tutteNextPerm M
  F := splitEquiv M ht
  flip_out := by rintro (u | q) <;> rfl
  flip_ring i := by
    change Sum.inl (across M.1.val 1 ((step M)^[i.val] t)) =
      Sum.inl (seam M ((step M)^[(i.val+1) % _] t))
    rw [Function.iterate_mod_minimalPeriod_eq, Function.iterate_succ_apply', step_apply,
      seam_involutive]
  al_invol := tutteFlip_involutive M
  next_same i := by
    change tutteNext M (.inl (link M t i.val _)) = .inl (link M t i.val _)
    by_cases h : ((step M)^[i.val] t).1.1 ∈ M.2
    · have hf : firstFlag M ((step M)^[i.val] t) := by
        unfold firstFlag; rw [iter_bit, ht]; simp [h]
      simp only [h, decide_true, Bool.not_true]
      exact tutteNext_first M _ hf
    · have hf : ¬ firstFlag M ((step M)^[i.val] t) := by
        unfold firstFlag; rw [iter_bit, ht]; simp [h]
      simp only [h, decide_false, Bool.not_false]
      refine (tutteNext_first M _ ((firstFlag_seam M _).mpr hf)).trans ?_
      rw [seam_involutive]; rfl
  next_diff i := by
    change tutteNext M (.inl (link M t i.val _)) = .inr _
    by_cases h : ((step M)^[i.val] t).1.1 ∈ M.2
    · have hf : firstFlag M ((step M)^[i.val] t) := by
        unfold firstFlag; rw [iter_bit, ht]; simp [h]
      simp only [h, decide_true, Bool.not_true]
      refine (tutteNext_second M _ (fun h' => (firstFlag_seam M _).mp h' hf)).trans ?_
      rw [triangleOf_seam]
    · have hf : ¬ firstFlag M ((step M)^[i.val] t) := by
        unfold firstFlag; rw [iter_bit, ht]; simp [h]
      simp only [h, decide_false, Bool.not_false]
      exact tutteNext_second M _ hf
  next_base i := by
    change Sum.inl (triangleFlag M (triangleOf M _)) = Sum.inl (link M t i.val _)
    by_cases h : ((step M)^[i.val] t).1.1 ∈ M.2
    · have hf : firstFlag M ((step M)^[i.val] t) := by
        unfold firstFlag; rw [iter_bit, ht]; simp [h]
      simp only [h, decide_true]
      rw [triangleFlag_of_first M _ hf]; rfl
    · have hf : ¬ firstFlag M ((step M)^[i.val] t) := by
        unfold firstFlag; rw [iter_bit, ht]; simp [h]
      simp only [h, decide_false]
      rw [triangleFlag_of_second M _ hf]; rfl

#print axioms loopCut
end CriticalFK.P84
