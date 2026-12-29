import CriticalFK.P843Plan

/-! P843: dense eligible lists determine targets and all further restrictions. -/
noncomputable section
open Set
open scoped Classical
namespace CriticalFK.P843
open I01 S48 P656 P659 P657

theorem targetAt_hits {k : ℕ} {x : FiniteSample k}
    (hx : DenseSeeds x.2) (c : FanCaller (ST1.representative x.1.1))
    {t : ℕ} (ht : t ∈ c.originalRim) : {j | c.targetAt x j = some t}.Infinite := by
  let i : Fin c.originalRim.length := ⟨c.originalRim.idxOf t,List.idxOf_lt_length_iff.mpr ht⟩
  apply (hx c.poolKey c.originalRim.length i).mono
  intro j hj
  simp only [Set.mem_ofPred_eq] at hj ⊢
  unfold FanCaller.targetAt
  rw [hj]
  exact List.getElem?_idxOf ht

theorem list_hits {k : ℕ} {x : FiniteSample k}
    (hx : DenseSeeds x.2) (c : FanCaller (ST1.representative x.1.1))
    {L : List ℕ} (hn : L ≠ []) (hL : ∀ t ∈ L, t ∈ c.originalRim) :
    {j | ∃ t, c.targetAt x j = some t ∧ t ∈ L}.Infinite := by
  obtain ⟨t,ht⟩ := List.exists_mem_of_ne_nil L hn
  exact (targetAt_hits hx c (hL t ht)).mono (fun j hj => ⟨t,hj,ht⟩)

def entryTarget {k : ℕ} (x : FiniteSample k)
    (c : FanCaller (ST1.representative x.1.1)) : Option ℕ :=
  if h : ∃ j, ∃ t, entry x c j = some t ∧ t ∈ c.eligible ∧ t ≠ c.active
  then entry x c (Nat.find h) else none

theorem target_entry {k : ℕ} {x : FiniteSample k}
    (hx : DenseSeeds x.2) (c : FanCaller (ST1.representative x.1.1))
    (hs : ∀ t ∈ c.eligible, t ∈ c.originalRim) : c.target x = entryTarget x c := by
  let p := fun j => ∃ t, c.targetAt x j = some t ∧ t ∈ c.eligible
  let q := fun j => ∃ t, c.targetAt x j = some t ∧ t ∈ c.eligible ∧ t ≠ c.active
  have hqp : ∀ j, q j → p j := fun j ⟨t,ht,hm,_⟩ => ⟨t,ht,hm⟩
  change (if h : ∃ j, q j then c.targetAt x (Nat.find h) else none) =
    (if h : ∃ j, q (Nat.nth p j) then c.targetAt x (Nat.nth p (Nat.find h)) else none)
  by_cases hq : ∃ j, q j
  · have hqi : (Set.ofPred q).Infinite := by
      obtain ⟨j,t,_,hm,hne⟩ := hq
      exact (targetAt_hits hx c (hs t hm)).mono (fun j hj => ⟨t,hj,hm,hne⟩)
    have hp : (Set.ofPred p).Infinite := hqi.mono hqp
    have hh : ∃ j, q (Nat.nth p j) := by
      obtain ⟨j,hj⟩ := hq
      have hm : j ∈ Set.range (Nat.nth p) := by
        rw [Nat.range_nth_of_infinite hp]
        exact hqp j hj
      obtain ⟨m,rfl⟩ := hm
      exact ⟨m,hj⟩
    rw [dite_eq_left hq,dite_eq_left hh]
    have hn := nth_nested hqi hqp 0
    rw [Nat.nth_zero_of_exists hq,Nat.nth_zero_of_exists hh] at hn
    exact congrArg (c.targetAt x) hn.symm
  · have hh : ¬ ∃ j, q (Nat.nth p j) := fun ⟨j,hj⟩ => hq ⟨_,hj⟩
    rw [dite_eq_right hq,dite_eq_right hh]

theorem entry_restrict {k : ℕ} {x : FiniteSample k}
    (hx : DenseSeeds x.2) (c : FanCaller (ST1.representative x.1.1))
    (hs : ∀ t ∈ c.eligible, t ∈ c.originalRim)
    {L : List ℕ} (hn : L ≠ []) (hL : ∀ t ∈ L, t ∈ c.eligible) (m : ℕ) :
    entry x {c with eligible := L} m =
      entry x c (Nat.nth (fun j => ∃ t, entry x c j = some t ∧ t ∈ L) m) := by
  have hi := list_hits hx c hn (fun t ht => hs t (hL t ht))
  have hqp : ∀ j, (∃ t, c.targetAt x j = some t ∧ t ∈ L) →
      ∃ t, c.targetAt x j = some t ∧ t ∈ c.eligible :=
    fun j ⟨t,ht,hm⟩ => ⟨t,ht,hL t hm⟩
  exact congrArg (c.targetAt x) (nth_nested hi hqp m).symm

theorem option_pred {u v : Option ℕ} {φ : ℕ → ℕ} (h : u = v.map φ)
    {P Q : ℕ → Prop} (hp : ∀ t, P (φ t) ↔ Q t) :
    (∃ t, u = some t ∧ P t) ↔ ∃ t, v = some t ∧ Q t := by
  rw [h]
  cases v <;> simp [hp]

theorem Gap1_of : Gap1 := by
  intro k l x y S c d hx hy hc hd hcn hdn hcs hds hdis hsource hel hentry
  have hp : 0 < c.disk.filling.1 := by
    obtain ⟨t,ht⟩ := List.exists_mem_of_ne_nil _ hcn
    rw [← boundary_length c.disk]
    exact List.length_pos_of_mem (hc.2.1 t ht)
  have ha : c.active = S.names.symm d.active := by
    have he : d.active = S.names c.active := by
      unfold FanCaller.active
      rw [← hsource,hdis.boundary S.number]
      exact getD_map_of_lt (by rw [boundary_length]; exact hc.2.2.resolve_right (by omega)) _
    rw [he,Equiv.symm_apply_apply]
  have hmem (t : ℕ) : S.names.symm t ∈ c.eligible ↔ t ∈ d.eligible :=
    hel.mem_iff.trans (by simp)
  constructor
  · rw [target_entry hx c hcs,target_entry hy d hds]
    have hpred : (fun j => ∃ t, entry x c j = some t ∧ t ∈ c.eligible ∧ t ≠ c.active) =
        (fun j => ∃ t, entry y d j = some t ∧ t ∈ d.eligible ∧ t ≠ d.active) := by
      funext j
      apply propext
      apply option_pred (hentry j)
      intro t
      simp only [hmem,ha,S.names.symm.injective.ne_iff]
    unfold entryTarget
    simp only [hpred]
    split_ifs
    · exact hentry _
    · rfl
  · intro L R hL hR hLc hRd hLR m
    rw [entry_restrict hx c hcs hL hLc,entry_restrict hy d hds hR hRd]
    have hpred : (fun j => ∃ t, entry x c j = some t ∧ t ∈ L) =
        (fun j => ∃ t, entry y d j = some t ∧ t ∈ R) := by
      funext j
      apply propext
      exact option_pred (hentry j) (fun t => hLR.mem_iff.trans (by simp))
    rw [hpred]
    exact hentry _

end CriticalFK.P843

#print axioms CriticalFK.P843.Gap1_of
