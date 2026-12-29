import CriticalFK.P1645Caller

/-! P1680: integer sequences modulo sequences which are constant from some size on: a relation in which all classes of equal limits cancel,
except the starting values, holds at the finite sizes up to a constant. -/
noncomputable section
open Set MeasureTheory Filter Topology
open scoped Classical
namespace CriticalFK.P1680
open P965 P1645

/-- All values with one side and one limit cancel, except the starting values `t`, which have the total coefficient `d`. -/
def Cancels {N : ℕ} (S : Fin N → F14.Side) (e : Fin N → ℤ) (y : Fin N → ℝ) (t : F14.Side → ℝ) (d : ℤ) : Prop :=
  ∀ (s : F14.Side) (x : ℝ), x ≠ 0 → ∑ k with S k = s ∧ y k = x, e k = if x = t s then d else 0

def fixedGroup : AddSubgroup (ℕ → ℤ) where
  carrier := {y | Fixed y}
  zero_mem' := ⟨0, .of_forall fun _ => rfl⟩
  add_mem' := fun ⟨a, ha⟩ ⟨b, hb⟩ => ⟨a + b, (ha.and hb).mono fun j h => by simp only [Pi.add_apply, h.1, h.2]⟩
  neg_mem' := fun ⟨a, ha⟩ => ⟨-a, ha.mono fun j h => by simp only [Pi.neg_apply, h]⟩

theorem mem_fixed {y : ℕ → ℤ} : y ∈ fixedGroup ↔ Fixed y := Iff.rfl

theorem mk_eq {y y' : ℕ → ℤ} (h : Fixed fun j => y j - y' j) : (y : (ℕ → ℤ) ⧸ fixedGroup) = y' :=
  (QuotientAddGroup.eq_iff_sub_mem).2 h

theorem cancel_side {N : ℕ} {S : Fin N → F14.Side} {e : Fin N → ℤ} {y : Fin N → ℝ} {t : F14.Side → ℝ} {d : ℤ} (hc : Cancels S e y t d)
    (u : Fin N → ℕ → ℤ) (v : F14.Side → ℕ → ℤ) (h0 : ∀ k, y k = 0 → Fixed (u k))
    (h1 : ∀ k k', S k = S k' → y k = y k' → Fixed fun j => u k j - u k' j) (h2 : ∀ k, y k = t (S k) → Fixed fun j => u k j - v (S k) j)
    (h3 : ∀ s, t s = 0 → Fixed (v s)) (s : F14.Side) :
    ((∑ k with S k = s, e k • u k : ℕ → ℤ) : (ℕ → ℤ) ⧸ fixedGroup) = ((d • v s : ℕ → ℤ) : (ℕ → ℤ) ⧸ fixedGroup) := by
  let g : ℝ → (ℕ → ℤ) ⧸ fixedGroup := fun x => if x = 0 then 0 else if x = t s then (v s : (ℕ → ℤ) ⧸ fixedGroup) else
    if h : ∃ k, S k = s ∧ y k = x then (u h.choose : (ℕ → ℤ) ⧸ fixedGroup) else 0
  have hg : ∀ k, S k = s → (u k : (ℕ → ℤ) ⧸ fixedGroup) = g (y k) := fun k hk => by
    simp only [g]
    split_ifs with q1 q2 q3
    · exact (QuotientAddGroup.eq_zero_iff _).2 (h0 k q1)
    · subst hk; exact mk_eq (h2 k q2)
    · exact mk_eq (h1 _ _ (hk.trans q3.choose_spec.1.symm) q3.choose_spec.2.symm)
    · exact absurd ⟨k, hk, rfl⟩ q3
  have e1 : ((∑ k with S k = s, e k • u k : ℕ → ℤ) : (ℕ → ℤ) ⧸ fixedGroup) = ∑ k with S k = s, e k • g (y k) := by
    rw [← QuotientAddGroup.mk'_apply, map_sum]
    refine Finset.sum_congr rfl fun k hk => ?_
    rw [map_zsmul, QuotientAddGroup.mk'_apply, hg k (Finset.mem_filter.1 hk).2]
  let T : Finset ℝ := insert (t s) (Finset.univ.image y)
  have e2 : ∀ x ∈ T, ∑ k ∈ (Finset.univ.filter fun k => S k = s) with y k = x, e k • g (y k) =
      if x = t s then d • (v s : (ℕ → ℤ) ⧸ fixedGroup) else 0 := fun x _ => by
    have e3 : ∑ k ∈ (Finset.univ.filter fun k => S k = s) with y k = x, e k • g (y k) = (∑ k with S k = s ∧ y k = x, e k) • g x := by
      rw [Finset.filter_filter]
      refine (Finset.sum_congr rfl fun k hk => ?_).trans (map_sum (zmultiplesHom _ (g x)) e _).symm
      rw [(Finset.mem_filter.1 hk).2.2]; rfl
    rw [e3]
    by_cases hx : x = 0
    · have : g x = 0 := by simp only [g, ite_eq_left hx]
      rw [this, smul_zero]
      split_ifs with h4
      · rw [(QuotientAddGroup.eq_zero_iff _).2 (h3 s (h4.symm.trans hx)), smul_zero]
      · rfl
    · rw [hc s x hx]
      split_ifs with h4
      · simp only [g, ite_eq_right hx, ite_eq_left h4]
      · rw [zero_smul]
  rw [e1, ← Finset.sum_fiberwise_of_maps_to (g := y) (t := T) (fun k _ => Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ (Finset.mem_univ k))),
    Finset.sum_congr rfl e2, Finset.sum_ite_eq' T (t s), ite_eq_left (Finset.mem_insert_self _ _)]
  rfl

/-- **The relation at the finite sizes.** -/
theorem cancel_fixed {N : ℕ} {S : Fin N → F14.Side} {e : Fin N → ℤ} {y : Fin N → ℝ} {t : F14.Side → ℝ} {d : ℤ} (hc : Cancels S e y t d)
    (u : Fin N → ℕ → ℤ) (v : F14.Side → ℕ → ℤ) (h0 : ∀ k, y k = 0 → Fixed (u k))
    (h1 : ∀ k k', S k = S k' → y k = y k' → Fixed fun j => u k j - u k' j) (h2 : ∀ k, y k = t (S k) → Fixed fun j => u k j - v (S k) j)
    (h3 : ∀ s, t s = 0 → Fixed (v s)) : Fixed fun j => ∑ k, e k * u k j - d * (v .left j + v .right j) := by
  have key := cancel_side hc u v h0 h1 h2 h3
  have q := fun s => (QuotientAddGroup.eq_iff_sub_mem).1 (key s)
  refine (mem_fixed.1 (fixedGroup.add_mem (q .left) (q .right))).imp fun a ha => ha.mono fun j hj => ?_
  rw [← hj]
  have e4 : (Finset.univ.filter fun k => ¬ S k = .left) = Finset.univ.filter fun k => S k = .right :=
    Finset.filter_congr fun k _ => by cases S k <;> simp
  have e3 := Finset.sum_filter_add_sum_filter_not Finset.univ (fun k => S k = .left) (fun k => e k * u k j)
  rw [e4] at e3
  beta_reduce
  rw [← e3]
  simp only [Pi.add_apply, Pi.sub_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  ring

/-- Only finitely many values have to be tested. -/
theorem cancels_iff {N : ℕ} {S : Fin N → F14.Side} {e : Fin N → ℤ} {y : Fin N → ℝ} {t : F14.Side → ℝ} {d : ℤ} : Cancels S e y t d ↔
    ∀ s : F14.Side, (∀ k₀, y k₀ ≠ 0 → (∑ k, if S k = s ∧ y k = y k₀ then e k else 0) = if y k₀ = t s then d else 0) ∧
      (t s ≠ 0 → (∑ k, if S k = s ∧ y k = t s then e k else 0) = d) := by
  simp only [Cancels, Finset.sum_filter]
  refine ⟨fun h s => ⟨fun k hk => h s _ hk, fun hs => (h s _ hs).trans (ite_eq_left rfl)⟩, fun h s x hx => ?_⟩
  by_cases h1 : x = t s
  · subst h1
    rw [(h s).2 hx, ite_eq_left rfl]
  · by_cases h2 : ∃ k, y k = x
    · obtain ⟨k, rfl⟩ := h2
      exact (h s).1 k hx
    · rw [ite_eq_right h1]
      exact Finset.sum_eq_zero fun k _ => ite_eq_right fun h3 => h2 ⟨k, h3.2⟩

theorem cancels_measurable {N : ℕ} (S : Fin N → F14.Side) (e : Fin N → ℤ) (d : ℤ) :
    MeasurableSet {q : (Fin N → ℝ) × (F14.Side → ℝ) | Cancels S e q.1 q.2 d} := by
  have my : ∀ k, Measurable fun q : (Fin N → ℝ) × (F14.Side → ℝ) => q.1 k := fun k => (measurable_pi_apply k).comp measurable_fst
  have mt : ∀ s, Measurable fun q : (Fin N → ℝ) × (F14.Side → ℝ) => q.2 s := fun s => (measurable_pi_apply s).comp measurable_snd
  have ms : ∀ (s) {f : (Fin N → ℝ) × (F14.Side → ℝ) → ℝ}, Measurable f → Measurable fun q => ∑ k, if S k = s ∧ q.1 k = f q then e k else 0 := fun s f hf =>
    Finset.measurable_sum _ fun k _ => Measurable.ite ((MeasurableSet.const _).inter (measurableSet_eq_fun (my k) hf)) measurable_const measurable_const
  have one : ∀ s, MeasurableSet {q : (Fin N → ℝ) × (F14.Side → ℝ) |
      (∀ k₀, q.1 k₀ ≠ 0 → (∑ k, if S k = s ∧ q.1 k = q.1 k₀ then e k else 0) = if q.1 k₀ = q.2 s then d else 0) ∧
      (q.2 s ≠ 0 → (∑ k, if S k = s ∧ q.1 k = q.2 s then e k else 0) = d)} := fun s => by
    refine MeasurableSet.inter ?_ ?_
    · refine MeasurableSet.congr (MeasurableSet.iInter fun k₀ => ?_) (ofPred_forall _).symm
      exact (measurableSet_eq_fun (my k₀) measurable_const).compl.imp
        (measurableSet_eq_fun (ms s (my k₀)) (Measurable.ite (measurableSet_eq_fun (my k₀) (mt s)) measurable_const measurable_const))
    · exact (measurableSet_eq_fun (mt s) measurable_const).compl.imp (measurableSet_eq_fun (ms s (mt s)) measurable_const)
  refine ((one .left).inter (one .right)).congr ?_
  ext q
  simp only [mem_inter_iff, mem_ofPred_eq, cancels_iff]
  exact ⟨fun h s => by cases s; exacts [h.1, h.2], fun h => ⟨h .left, h .right⟩⟩

end CriticalFK.P1680
