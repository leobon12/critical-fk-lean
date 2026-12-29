import CriticalFK.P220GraphBridge
import CriticalFK.P223Loops

/-! The graph depth is a measurable function of the wall system: it is the
combinatorial distance in the graph of touching walls. -/
noncomputable section
open MeasureTheory Set
open IGBlueprint hiding Wall
open scoped ENNReal Classical
namespace CriticalFK.P223
open S11

def TouchWithin (S : S10.WallSystem) (r : ℕ) : ℕ → ℕ → Prop
  | 0, i => i = r ∧ (wallTrace S r).Nonempty
  | n + 1, i => TouchWithin S r n i ∨
      ∃ j, TouchWithin S r n j ∧ (wallTrace S j ∩ wallTrace S i).Nonempty

theorem touch_mono {S : S10.WallSystem} {r i m n : ℕ} (h : TouchWithin S r m i) (hmn : m ≤ n) :
    TouchWithin S r n i := by
  induction n, hmn using Nat.le_induction with
  | base => exact h
  | succ n _ ih => exact Or.inl ih

theorem touch_depth {d : DepthReader} (hd : IsGraphDepth d) {S : S10.WallSystem} {r n i : ℕ}
    (h : TouchWithin S r n i) : d S r i ≤ n := by
  induction n generalizing i with
  | zero =>
    obtain ⟨rfl, hne⟩ := h
    exact (P220.graphDepth_self_zero hd S i hne).le
  | succ n ih =>
    rcases h with h | ⟨j, hj, hij⟩
    · exact (ih h).trans (by exact_mod_cast Nat.le_succ n)
    · exact (P220.graphDepth_contact_le hd S r j i hij).trans (by
        push_cast; exact add_le_add (ih hj) le_rfl)

theorem touch_route {S : S10.WallSystem} {r : ℕ} (l : List WallArc) :
    ∀ (n : ℕ) (a b : WallArc), l.head? = some a → l.getLast? = some b →
      (∀ c ∈ l, c.In S univ) → ArcChain l → TouchWithin S r n a.vertex →
      TouchWithin S r (n + routeCost l) b.vertex := by
  induction l with
  | nil => simp
  | cons c l ih =>
    intro n a b ha hb hi hc ht
    have hca : c = a := by simpa using ha
    subst hca
    cases l with
    | nil =>
      have hcb : c = b := by simpa using hb
      subst hcb
      simpa [routeCost] using ht
    | cons e l =>
      have he : TouchWithin S r (n + if c.vertex = e.vertex then 0 else 1) e.vertex := by
        split_ifs with h
        · simpa [← h] using ht
        · refine Or.inr ⟨_, ht, c.arc.finish, (hi c (by simp)).1 (P220.curve_finish_mem _), ?_⟩
          rw [hc.1]
          exact (hi e (by simp)).1 (P220.curve_start_mem _)
      have := ih _ e b rfl (by simpa using hb) (fun f hf => hi f (by simp [hf])) hc.2 he
      simpa only [routeCost, Nat.add_assoc] using this

theorem depth_le_iff {d : DepthReader} (hd : IsGraphDepth d) (S : S10.WallSystem) (r n i : ℕ) :
    d S r i ≤ n ↔ TouchWithin S r n i := by
  refine ⟨fun h => ?_, touch_depth hd⟩
  have h' : d S r i < ((n + 1 : ℕ) : ℕ∞) := h.trans_lt (by exact_mod_cast Nat.lt_succ_self n)
  rw [hd] at h'
  obtain ⟨x, hx⟩ := iInf_lt_iff.1 h'
  obtain ⟨y, hy⟩ := iInf_lt_iff.1 hx
  obtain ⟨⟨l, hl⟩, hc⟩ := iInf_lt_iff.1 hy
  have hc' : routeCost l ≤ n := Nat.lt_succ_iff.1 (by exact_mod_cast hc)
  have h0 : TouchWithin S r 0 r := ⟨rfl, x.1, x.2⟩
  rcases hl with ⟨_, he, _⟩ | ⟨a, b, ha, hb, hav, hbv, _, _, hi, hch⟩
  · have : r = i := congrArg Prod.fst he
    exact touch_mono (this ▸ h0) (Nat.zero_le n)
  · have := touch_route (S := S) (r := r) l 0 a b ha hb hi hch (by rw [hav]; exact h0)
    rw [hbv] at this
    exact touch_mono this (by simpa using hc')

theorem measurable_walls_meet (i j : ℕ) :
    MeasurableSet {S : S10.WallSystem | (wallTrace S i ∩ wallTrace S j).Nonempty} := by
  have he : {S : S10.WallSystem | (wallTrace S i ∩ wallTrace S j).Nonempty} =
      ({S | S i ≠ none} ∩ {S | S j ≠ none}) ∩
        {S | ((S10.selectedWall S i).loop.trace ∩ (S10.selectedWall S j).loop.trace).Nonempty} := by
    ext S
    cases hi : S i <;> cases hj : S j <;> simp [wallTrace, S10.selectedWall, hi, hj]
  have hs (n : ℕ) : MeasurableSet {S : S10.WallSystem | S n ≠ none} :=
    (Lib.N34_2.measurableSet_option_ne_none S10.Wall).preimage (measurable_pi_apply n)
  have hl (n : ℕ) : Measurable fun S : S10.WallSystem => (S10.selectedWall S n).loop :=
    measurable_wall_loop.comp ((P206.measurable_option_getD _).comp (measurable_pi_apply n))
  rw [he]
  exact ((hs i).inter (hs j)).inter (((hl i).prodMk (hl j)) measurable_loops_meet)

theorem measurable_touchWithin (r n i : ℕ) :
    MeasurableSet {S : S10.WallSystem | TouchWithin S r n i} := by
  induction n generalizing i with
  | zero =>
    have h := measurable_walls_meet r r
    simp only [inter_self] at h
    exact (MeasurableSet.const _).inter h
  | succ n ih =>
    simp only [TouchWithin, setOf_or, setOf_exists, setOf_and]
    exact (ih i).union (MeasurableSet.iUnion fun j => (ih j).inter (measurable_walls_meet j i))

theorem measurable_depth_toNat {d : DepthReader} (hd : IsGraphDepth d) (r i : ℕ) :
    Measurable fun S : S10.WallSystem => (d S r i).toNat := by
  have hle (n : ℕ) : MeasurableSet {S : S10.WallSystem | d S r i ≤ n} := by
    simp only [depth_le_iff hd]
    exact measurable_touchWithin r n i
  have htop : MeasurableSet {S : S10.WallSystem | d S r i = ⊤} := by
    have : {S : S10.WallSystem | d S r i = ⊤} = ⋂ n : ℕ, {S | d S r i ≤ n}ᶜ := by
      ext S
      simp only [mem_setOf_eq, mem_iInter, mem_compl_iff, not_le]
      constructor
      · intro h n; rw [h]; exact ENat.coe_lt_top n
      · intro h
        by_contra hne
        obtain ⟨n, hn⟩ := ENat.ne_top_iff_exists.1 hne
        exact lt_irrefl _ (hn ▸ h n)
    rw [this]
    exact MeasurableSet.iInter fun n => (hle n).compl
  refine measurable_of_Iic fun n => ?_
  have : (fun S : S10.WallSystem => (d S r i).toNat) ⁻¹' Iic n =
      {S | d S r i ≤ n} ∪ {S | d S r i = ⊤} := by
    ext S
    simp only [mem_preimage, mem_Iic, mem_union, mem_setOf_eq]
    by_cases h : d S r i = ⊤
    · simp [h]
    · obtain ⟨m, hm⟩ := ENat.ne_top_iff_exists.1 h
      simp [← hm]
  rw [this]
  exact (hle n).union htop

end CriticalFK.P223
