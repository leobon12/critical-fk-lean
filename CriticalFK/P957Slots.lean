import CriticalFK.P842Plan
import CriticalFK.P843Entries

/-! P957: the spliced list has exactly the inherited entries as its eligible entries. -/
noncomputable section
open Set
open scoped Classical
namespace CriticalFK.P957
open I01 S48 P656 P657 P842

theorem slot_eq {p : ℕ} (hp : 0 < p) (r : ℝ) : slot p r = ⌊r * p⌋₊ % p := by
  simp [slot,cyclicSlot,hp]

theorem slot_lt {p : ℕ} (hp : 0 < p) (r : ℝ) : slot p r < p := by
  rw [slot_eq hp]
  exact Nat.mod_lt _ hp

theorem slot_of_cyclic {p : ℕ} {r : ℝ} {i : Fin p} (h : cyclicSlot p r = some i) :
    slot p r = i := by
  simp [slot,h]

/-- A new label with the old jitter is read as this label. -/
theorem slot_label {p s : ℕ} (hs : s < p) (r : ℝ) :
    slot p (((s : ℝ) + Int.fract (r * p)) / p) = s := by
  have hp : 0 < p := by omega
  have hp' : (p : ℝ) ≠ 0 := by exact_mod_cast hp.ne'
  rw [slot_eq hp,div_mul_cancel₀ _ hp']
  have hf : ⌊(s : ℝ) + Int.fract (r * p)⌋₊ = s := by
    rw [Nat.floor_eq_iff (add_nonneg (Nat.cast_nonneg _) (Int.fract_nonneg _))]
    exact ⟨by linarith [Int.fract_nonneg (r * p)],by linarith [Int.fract_lt_one (r * p)]⟩
  rw [hf,Nat.mod_eq_of_lt hs]

theorem targetAt_slot {k : ℕ} (x : FiniteSample k)
    (c : FanCaller (ST1.representative x.1.1)) (hp : 0 < c.originalRim.length) (j : ℕ) :
    c.targetAt x j = c.originalRim[slot c.originalRim.length (targetSeed x.2 c.poolKey j)]? := by
  unfold FanCaller.targetAt
  rw [slot_eq hp]
  simp [cyclicSlot,hp]

theorem visits_count (p : ℕ) (E : Finset ℕ) (r : ℕ → ℝ) (j : ℕ) :
    visits p E r j = Nat.count (fun n => slot p (r n) ∈ E) j := by
  rw [Nat.count_eq_card_filter_range]
  rfl

/-- The entries of a dense list with a nonempty eligible part. -/
theorem entry_some {k : ℕ} {x : FiniteSample k} (hx : DenseSeeds x.2)
    (c : FanCaller (ST1.representative x.1.1)) (hn : c.eligible ≠ [])
    (hs : ∀ t ∈ c.eligible, t ∈ c.originalRim) (m : ℕ) :
    ∃ t, entry x c m = some t ∧ t ∈ c.eligible :=
  Nat.nth_mem_of_infinite (P843.list_hits hx c hn hs) m

/-- The splice of the inherited sublist into an independent list. -/
theorem entry_splice {k l : ℕ} {x : FiniteSample k} {y : FiniteSample l}
    (hx : DenseSeeds x.2) {c : FanCaller (ST1.representative x.1.1)}
    {d : FanCaller (ST1.representative y.1.1)} (φ : Equiv.Perm ℕ) {p : ℕ}
    (hlen : d.originalRim.length = p) (hnd : d.originalRim.Nodup)
    (hn : c.eligible ≠ []) (hs : ∀ t ∈ c.eligible, t ∈ c.originalRim)
    (hds : ∀ t ∈ d.eligible, t ∈ d.originalRim)
    (hel : c.eligible.Perm (d.eligible.map φ)) {r : ℕ → ℝ}
    (hr : ∀ i : Fin p, {j | cyclicSlot p (r j) = some i}.Infinite)
    (ht : ∀ j, targetSeed y.2 d.poolKey j = splice p
      (c.eligible.map fun t => d.originalRim.idxOf (φ.symm t)).toFinset
      (fun m => d.originalRim.idxOf (φ.symm ((entry x c m).getD 0))) r j) (m : ℕ) :
    entry x c m = (entry y d m).map φ := by
  set E := (c.eligible.map fun t => d.originalRim.idxOf (φ.symm t)).toFinset with hE
  set s := fun m => d.originalRim.idxOf (φ.symm ((entry x c m).getD 0)) with hsdef
  have hmem {t : ℕ} (h : t ∈ c.eligible) : φ.symm t ∈ d.eligible := by
    obtain ⟨u,hu,rfl⟩ := List.mem_map.mp (hel.mem_iff.mp h)
    simpa using hu
  have hidx {t : ℕ} (h : t ∈ c.eligible) : d.originalRim.idxOf (φ.symm t) < p := by
    rw [← hlen]
    exact List.idxOf_lt_length_iff.mpr (hds _ (hmem h))
  have hsm (m : ℕ) : ∃ t, entry x c m = some t ∧ t ∈ c.eligible ∧ s m < p ∧
      d.originalRim[s m]? = some (φ.symm t) := by
    obtain ⟨t,he,hm⟩ := entry_some hx c hn hs m
    have h : s m = d.originalRim.idxOf (φ.symm t) := by simp only [hsdef,he,Option.getD_some]
    exact ⟨t,he,hm,h ▸ hidx hm,h ▸ List.getElem?_idxOf (hds _ (hmem hm))⟩
  have hp : 0 < p := (Nat.zero_le _).trans_lt (hsm 0).choose_spec.2.2.1
  have hat (j : ℕ) : d.targetAt y j = d.originalRim[slot p (splice p E s r j)]? := by
    rw [targetAt_slot y d (hlen ▸ hp),hlen,ht]
  have hin {j : ℕ} (h : slot p (r j) ∈ E) :
      d.targetAt y j = d.originalRim[s (visits p E r j)]? := by
    rw [hat]
    simp only [splice,ite_eq_left h]
    obtain ⟨_,_,_,hlt,_⟩ := hsm (visits p E r j)
    rw [slot_label hlt]
  have hhit : (fun j => ∃ t, d.targetAt y j = some t ∧ t ∈ d.eligible) =
      fun j => slot p (r j) ∈ E := by
    funext j
    apply propext
    constructor
    · rintro ⟨t,hj,hm⟩
      by_contra h
      rw [hat] at hj
      simp only [splice,ite_eq_right h] at hj
      apply h
      have hlt : slot p (r j) < d.originalRim.length := hlen ▸ slot_lt hp _
      rw [List.getElem?_eq_getElem hlt] at hj
      rw [hE,List.mem_toFinset,List.mem_map]
      refine ⟨φ t,hel.mem_iff.mpr (List.mem_map.mpr ⟨t,hm,rfl⟩),?_⟩
      rw [Equiv.symm_apply_apply,← Option.some.inj hj]
      exact hnd.idxOf_getElem _ _
    · intro h
      obtain ⟨t,_,hm,_,hg⟩ := hsm (visits p E r j)
      exact ⟨φ.symm t,(hin h).trans hg,hmem hm⟩
  have hinf : (Set.ofPred fun j => slot p (r j) ∈ E).Infinite := by
    obtain ⟨t,ht⟩ := List.exists_mem_of_ne_nil _ hn
    apply (hr ⟨_,hidx ht⟩).mono
    intro j hj
    change slot p (r j) ∈ E
    rw [slot_of_cyclic hj,hE,List.mem_toFinset]
    exact List.mem_map.mpr ⟨t,ht,rfl⟩
  obtain ⟨t,he,_,_,hg⟩ := hsm m
  have hd : entry y d m = some (φ.symm t) := by
    unfold entry
    rw [hhit,hin (Nat.nth_mem_of_infinite hinf m),visits_count,
      Nat.count_nth_of_infinite hinf]
    exact hg
  rw [he,hd]
  simp

end CriticalFK.P957

#print axioms CriticalFK.P957.entry_splice
