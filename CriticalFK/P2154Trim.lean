import CriticalFK.P2154Steps
import CriticalFK.P1984Play
import CriticalFK.P1984Place

/-! P2154. `P1984Trim` and the first lemmas of `P1984Print` for `P2119.Good`. -/
noncomputable section
open Set
open scoped Classical
namespace CriticalFK.P2154
open I01 S08 S03 P799 P873 P872 P865 P1893 P1984
open P1302 (callers childStep readsTarget entered stopStep last_le_stop address_caller jump_facts)
open P1598 (rq pc Item birth_data caller_unique pc_mem pc_get pc_request mem_pc restOf termDisk code_rest state_exists start_pointed)
open P1980 (mapF lab)
open P1921 (ent Kin trace_eq kin_fresh kin_detached disk_inj)
open P2119 (Good seen)

variable {N : ℕ} {c : FiniteChartCode} {P : ℝ} {m : MosaicMarks} {x y : PalmSample} {a a' b : S12.Address}

/-- What is used of the chart x: callers form a tree, the parents are readers. -/
theorem whole_half (H : Good c P m x) : Half c x where
  caller := fun _ ha => P2119.caller_some H ha
  up := fun _ hb h1 h2 => P1596.drop_mem hb h1 h2
  kid := fun _ hb h1 h2 => by
    obtain ⟨_, l, _, _, h, -⟩ := P2119.child_some H hb h1 h2
    exact ⟨l, h⟩
  inj := fun b hb b' hb' h1 h2 h1' h2' hp hs => by
    obtain ⟨s, h3⟩ := P1596.child_of h1 h2
    obtain ⟨s', h3'⟩ := P1596.child_of h1' h2'
    rw [← hp] at h3'
    obtain ⟨D, hD⟩ := P2119.caller_some H (P2119.blue_used H)
    obtain ⟨⟨p, p2⟩, hp', -, -⟩ := root_callers hD
    refine P2119.steps_injective (D := fun s => if s then p2 else p) hp' H hb hb' ?_ ?_
    · rw [h3, h3', P1596.side_child, P1596.side_child]
    · rw [h3, h3'] at hs ⊢
      rw [P1596.stepAddr_child, P1596.stepAddr_child, hs]

theorem trim_callers (H : Good c P m x) : a ∈ callers (trim c x) ↔ a ∈ callers c ∧ ¬ Kept c x a := by
  constructor
  · intro h
    obtain ⟨r, hr, hu⟩ := P1597.mem_callers.1 h
    obtain ⟨h1, h2⟩ := trim_mem.1 hr
    have hm := P1597.mem_callers.2 ⟨r, h1, hu⟩
    refine ⟨hm, fun hk => ?_⟩
    rcases P1514.under_strict hu with h3 | ⟨s, h3⟩
    · rw [h3] at hk; exact h2 hk
    · have hs : child a s ∈ callers c := P1597.mem_callers.2 ⟨r, h1, h3⟩
      have := P2119.child_reads H hs (child_ne s).1 (child_ne s).2
      rw [P1597.child_dropLast] at this
      exact hk.2.2.1 this
  · rintro ⟨h1, h2⟩
    obtain ⟨t, ht⟩ := H.2.2.1.1 a h1
    exact P1597.mem_callers.2 ⟨_, trim_mem.2 ⟨ht, h2⟩, .refl⟩

/-- A trimmed caller with a step or an old list is a reader. -/
theorem trim_shown (H : Good c P m x) (h : a ∈ callers (trim c x)) (h1 : 0 < stopStep c x P m a ∨ H22.Shows (trim c x) a (poolBirth x a)) :
    readsTarget c a := by
  rcases h1 with h1 | h1 | h1
  · exact P2119.step_reads H h1
  · exact trim_reads.1 h1
  · by_contra h2
    obtain ⟨h3, h4⟩ := (trim_callers H).1 h
    obtain ⟨d, hd⟩ := P2119.caller_some H h3
    have hf : ¬ d.fresh = true := fun hf => h1 (by rw [← P1920.freshAt_eq hd, P2119.birth_iff H h3] at hf; exact hf.symm)
    obtain ⟨h5, h6, -⟩ := P2119.birth_up H h3 (by rw [P1920.freshAt_eq hd]; simpa using hf)
    exact h4 ⟨h5, h6, h2, Ne.symm h1⟩

theorem old_source (G : Good c P m x) (ha : a ∈ callers c) {d} (hd : mosaicCaller x a = some d) (hf : d.fresh = false) : d.sourceIndex = 0 := by
  rcases kind G ha hd with ⟨D, b, rfl⟩ | ⟨_, _, _, _, _, _, -, -, -, -, -, -, -, -, -, h, -⟩
  · cases hf
  · rw [h]

theorem birth_birth (G : Good c P m x) (ha : a ∈ callers c) {d} (hd : mosaicCaller x a = some d) : poolBirth x (poolBirth x a) = poolBirth x a := by
  obtain ⟨h1, D, e, h2, -⟩ := P1598.birth_data G.1 ha hd
  exact birth_self G h1 h2

theorem rim_pos {d} (hd : mosaicCaller x a = some d) (G : Good c P m x) (ha : a ∈ callers c)  (W : Good c P m x) : 0 < d.originalRim.length := by
  obtain ⟨h1, D, e, h2, -, h3⟩ := P1598.birth_data G.1 ha hd
  rw [h3]
  change 0 < (D.boundary.rotate _).length
  rw [List.length_rotate, P656.boundary_length]
  exact P2119.size_pos W h1 h2

/-- An entry is a slot of the rim. -/
theorem ent_lt (W : Good c P m x) (ha : a ∈ callers c) {d} (hd : mosaicCaller x a = some d) (j : ℕ) :
    ent x (poolBirth x a) j < d.originalRim.length ∧ ∃ t, d.targetAt x.2.1 j = some t ∧ d.originalRim[ent x (poolBirth x a) j]? = some t := by
  have G := W
  obtain ⟨t, h1, h2⟩ := target_some (rim_pos hd G ha W) j
  have h3 := ent_eq G ha hd j
  rw [h1] at h3
  have h3 : ent x (poolBirth x a) j = d.originalRim.idxOf t := h3
  have h4 := List.idxOf_lt_length_iff.2 h2
  rw [h3]
  exact ⟨h4, t, h1, by rw [List.getElem?_eq_getElem h4, List.getElem_idxOf]⟩

end CriticalFK.P2154
