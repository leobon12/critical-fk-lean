import CriticalFK.I01StatementsActual11Gain
import CriticalFK.P404Excess
import CriticalFK.P412Bridge

/-! P583: deterministic facts about the actual address codes (pp.200--202): chunks,
selected tests, and the counts of labels. -/
noncomputable section
open scoped BigOperators ENNReal Classical
namespace CriticalFK.P583
open CriticalFK.I01

/-! ### Selected tests -/

theorem center_some {n : ℕ} {F : S21.Leaves n} {r : ℝ} {R j : ℕ} {v e : Fin n}
    (h : F.center r R j v = some e) : F.node r e = v ∧ F.RegularCenter r R j e := by
  unfold S21.Leaves.center at h
  dsimp only at h
  split_ifs at h with hS
  have h2 := Finset.min'_mem _ hS
  rw [Option.some.inj h] at h2
  simpa using h2

theorem pair_card {α : Type*} [DecidableEq α] (a b : α) :
    ({a, b} : Finset α).card ∈ ({1, 2} : Finset ℕ) := by
  by_cases h : a = b
  · simp [h]
  · simp [Finset.card_pair h]

theorem tagTest_card {d : ℕ} {t : S21.WitnessTag d} {x} (h : tagTest t = some x)
    (hs : x.2 = false) : x.1.card ∈ ({1, 2} : Finset ℕ) := by
  cases t <;> simp only [tagTest, Option.some.injEq, reduceCtorEq] at h <;> subst h
  · simp at hs
  · exact pair_card _ _
  · simp

theorem wallTest_card {n m : ℕ} (D : S21.EqualityData n m) (r : ℝ) (v : Fin n) (e : Fin m) :
    (wallTest D r v e).card = 1 := by
  unfold wallTest
  dsimp only
  split_ifs <;> simp

variable {d : ℕ} {f : AddressFrame d} {w : TagTable d f.scales.J}

theorem testOf_some {D : S21.EqualityData (d + w.links) w.links} {v : Fin (d + w.links)}
    {j : ℕ} {t : S22.ShellTest (d + w.links)}
    (h : AddressFrame.testOf (f := f) D v j = some t) :
    D.leaves.center (f.scales.r j) f.scales.R j v = some t.center ∧ t.level = j ∧
    t.forward = false ∧
    (∀ q ∈ S22.testWindow (D.leaves.time t.center) (f.scales.r j), 0 ≤ q ∧ q ≤ f.horizon) ∧
    (t.singular = false → t.bits.card ∈ ({1, 2} : Finset ℕ)) := by
  unfold AddressFrame.testOf at h
  dsimp only at h
  obtain ⟨e, he, h⟩ := Option.bind_eq_some_iff.1 h
  split_ifs at h with h1 h2
  · obtain ⟨z, _, h⟩ := Option.bind_eq_some_iff.1 h
    obtain ⟨y, hy, h⟩ := Option.bind_eq_some_iff.1 h
    obtain rfl := Option.some.inj h
    exact ⟨he, rfl, rfl, h1, tagTest_card hy⟩
  · obtain ⟨a, _, h⟩ := Option.bind_eq_some_iff.1 h
    obtain rfl := Option.some.inj h
    refine ⟨he, rfl, rfl, h1, fun _ => ?_⟩
    simp [wallTest_card]

/-! ### Chunks -/

theorem mem_chunkSet {n : ℕ} {F : S21.Leaves n} {z : Fin n × Fin n} :
    z ∈ AddressFrame.chunkSet F ↔ (∀ e, F.time e = F.time z.1 → z.1 ≤ e) ∧
      (∀ e, F.time e = F.time z.2 → z.2 ≤ e) ∧ F.time z.1 + 32 ≤ F.time z.2 ∧
      ∀ e, ¬ (F.time z.1 < F.time e ∧ F.time e < F.time z.2) := by
  simp [AddressFrame.chunkSet]

theorem chunk_fst {n : ℕ} {F : S21.Leaves n} {z z' : Fin n × Fin n}
    (hz : z ∈ AddressFrame.chunkSet F) (hz' : z' ∈ AddressFrame.chunkSet F)
    (h : F.time z.1 = F.time z'.1) : z = z' := by
  rw [mem_chunkSet] at hz hz'
  obtain ⟨a1, a2, a3, a4⟩ := hz
  obtain ⟨b1, b2, b3, b4⟩ := hz'
  have h1 : z.1 = z'.1 := le_antisymm (a1 _ h.symm) (b1 _ h)
  have h2 : F.time z.2 = F.time z'.2 := by
    have := a4 z'.2
    have := b4 z.2
    omega
  exact Prod.ext h1 (le_antisymm (a2 _ h2.symm) (b2 _ h2))

theorem mem_middle {l r q : ℤ} (h : q ∈ S22.middleChunk l r) : l ≤ q ∧ q < r := by
  unfold S22.middleChunk at h
  rw [Finset.mem_Ico] at h
  omega

theorem chunk_disjoint {n : ℕ} {F : S21.Leaves n} {z z' : Fin n × Fin n}
    (hz : z ∈ AddressFrame.chunkSet F) (hz' : z' ∈ AddressFrame.chunkSet F) (h : z ≠ z') :
    Disjoint (S22.middleChunk (F.time z.1) (F.time z.2))
      (S22.middleChunk (F.time z'.1) (F.time z'.2)) := by
  rw [Finset.disjoint_left]
  intro q hq hq'
  have h1 := mem_middle hq
  have h2 := mem_middle hq'
  have h3 := (mem_chunkSet.1 hz).2.2.2 z'.1
  have h4 := (mem_chunkSet.1 hz').2.2.2 z.1
  exact h (chunk_fst hz hz' (by omega))

theorem chunkSet_card {n : ℕ} (F : S21.Leaves n) : (AddressFrame.chunkSet F).card ≤ n := by
  have h := Finset.card_le_card_of_injOn (s := AddressFrame.chunkSet F)
    (t := (Finset.univ : Finset (Fin n))) Prod.fst (fun _ _ => by simp)
    (fun z hz z' hz' h => chunk_fst hz hz' (congrArg F.time h))
  simpa using h

/-! ### Links and auxiliary tags -/

theorem probe_of_tag (hw : f.Proper w) {i a} (h : w i a ≠ .failed) : i.val ∈ f.probes := by
  by_contra h1
  exact h (hw.1 i a h1)

theorem tagged_card (hw : f.Proper w) (S : Finset (Fin (f.scales.J+1) × Fin d))
    (hS : ∀ z ∈ S, w z.1 z.2 ≠ .failed) : S.card ≤ f.probes.card * d := by
  have h := Finset.card_le_card_of_injOn (s := S)
    (t := f.probes ×ˢ (Finset.univ : Finset (Fin d))) (fun z => (z.1.val, z.2))
    (fun z hz => by
      simpa using probe_of_tag hw (hS z hz))
    (fun z _ z' _ h => by
      simp only [Prod.mk.injEq] at h
      exact Prod.ext (Fin.ext h.1) h.2)
  simpa using h

theorem link_mem (e : Fin w.links) : w.link e ∈ w.linkSet := (w.linkSet.equivFin.symm e).2

theorem link_tag (e : Fin w.links) : w (w.link e).1 (w.link e).2 ≠ .failed := by
  obtain ⟨_, u, v, h⟩ := Finset.mem_filter.1 (link_mem e)
  rw [h]; simp

theorem links_le (hw : f.Proper w) : w.links ≤ f.probes.card * d :=
  tagged_card hw _ fun z hz => by
    obtain ⟨_, u, v, h⟩ := Finset.mem_filter.1 hz
    rw [h]; simp

theorem auxiliaries_le (hw : f.Proper w) : w.auxiliaries ≤ f.probes.card * d :=
  tagged_card hw _ fun z hz => by
    obtain ⟨_, u, v, h⟩ := Finset.mem_filter.1 hz
    rw [h]; simp

theorem link_phase (hw : f.Proper w) (e : Fin w.links) :
    (w.link e).1.val % f.stride = f.phase :=
  (Finset.mem_filter.1 (probe_of_tag hw (link_tag e))).2.2.2

theorem link_injective : Function.Injective w.link := fun e e' h => by
  have := Subtype.ext h
  exact w.linkSet.equivFin.symm.injective this

theorem link_fiber (j : ℕ) :
    (Finset.univ.filter fun e : Fin w.links => (w.link e).1.val = j).card ≤ d := by
  have h := Finset.card_le_card_of_injOn
    (s := Finset.univ.filter fun e : Fin w.links => (w.link e).1.val = j)
    (t := (Finset.univ : Finset (Fin d))) (fun e => (w.link e).2) (fun _ _ => by simp)
    (fun e he e' he' h => by
      have h1 := (Finset.mem_filter.1 he).2
      have h2 := (Finset.mem_filter.1 he').2
      exact link_injective (Prod.ext (Fin.ext (h1.trans h2.symm)) h))
  simpa using h

/-- `|probes| ≤ J/K + 1`. -/
theorem probes_card : f.probes.card ≤ f.scales.J / f.stride + 1 := by
  have h := Finset.card_le_card_of_injOn (s := f.probes)
    (t := Finset.range (f.scales.J / f.stride + 1)) (fun i => i / f.stride)
    (fun i hi => by
      have h1 := Finset.mem_range.1 (Finset.mem_filter.1 hi).1
      simpa using Nat.lt_succ_of_le (Nat.div_le_div_right (by omega)))
    (fun i hi i' hi' h => by
      have h1 := (Finset.mem_filter.1 hi).2.2.2
      have h2 := (Finset.mem_filter.1 hi').2.2.2
      have e1 := Nat.div_add_mod i f.stride
      have e2 := Nat.div_add_mod i' f.stride
      dsimp only at h
      rw [h1, h] at e1
      rw [h2] at e2
      exact e1.symm.trans e2)
  simpa using h

theorem indices_card {m H b : ℕ} (q : S21.ExactAssignment m H b) : q.indices.card ≤ m := by
  have h : q.indices.image some ⊆ (Finset.univ : Finset (Fin m)).image q.forced := by
    intro x hx
    obtain ⟨k, hk, rfl⟩ := Finset.mem_image.1 hx
    obtain ⟨e, he⟩ := (Finset.mem_filter.1 hk).2
    exact Finset.mem_image.2 ⟨e, Finset.mem_univ _, he⟩
  calc _ = (q.indices.image some).card :=
        (Finset.card_image_of_injective _ (Option.some_injective _)).symm
    _ ≤ _ := Finset.card_le_card h
    _ ≤ _ := Finset.card_image_le
    _ = m := by simp

end CriticalFK.P583
