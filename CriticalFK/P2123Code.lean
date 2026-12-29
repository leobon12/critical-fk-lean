import CriticalFK.P1800
import CriticalFK.P1801Roles
import CriticalFK.P1192Root

/-! P2123: the code of a chart fixes the freshness of every caller which it names, as soon as one good sample shows the code. -/
noncomputable section
open Set
open scoped Classical
namespace CriticalFK.P2123
open I01 P865 P873
open P1800 (known_cases jump_index rows_same port_mem row_empty labels_mem rowAt labels fresh_port birth_fresh)

variable {c : FiniteChartCode} {x : PalmSample} {P : ℝ} {m : MosaicMarks}

/-- A caller which some request explores: its freshness is recorded in the key. -/
theorem fresh_key (hx : c.Realized x P m) {i : ℕ} {r : MosaicRequest} (hi : (reqs c)[i]? = some r) (h1 : ¬ IsCentral r)
    (h2 : ∀ a, r ≠ .terminal a .start) : P866.freshAt x r.address = some true ↔ (r.address, 0) ∈ c.key.marks := by
  have A : Adm x P (reqs c) m := adm_of hx.1
  obtain ⟨d, hd⟩ := caller_of (A.valid i r hi) h1
  have e' : c.key.marks = chartMarkKeys x c.key.requests := congrArg (fun k => k.key.marks) hx.2.symm
  constructor
  · intro h
    have h3 : d.fresh = true := by simpa [P866.freshAt, hd] using h
    obtain ⟨-, -, -, -, h4⟩ := P1337.birth_of (P1337.apart_of hx.1 (List.mem_of_getElem? hi)) hd
    rw [e']
    refine List.mem_dedup.2 (List.mem_flatMap.2 ⟨_, List.mem_of_getElem? hi, ?_⟩)
    have h5 : (r.address, 0) ∈ callerMarkKeys x r.address := by
      have := h4.1 h3
      unfold callerMarkKeys; rw [this]; exact List.mem_cons_self
    split
    · exact (h2 _ rfl).elim
    · exact (h1 ⟨_, _, rfl⟩).elim
    · exact h5
  · intro h
    rw [e'] at h
    obtain ⟨r', hr, hk⟩ := List.mem_flatMap.1 (List.mem_dedup.1 h)
    have hc : ¬ IsCentral r' := by rintro ⟨_, _, rfl⟩; cases hk
    have hk : (r.address, 0) ∈ callerMarkKeys x r'.address := by
      split at hk
      · cases hk
      · cases hk
      · exact hk
    obtain ⟨j, hj⟩ := List.mem_iff_getElem?.1 hr
    obtain ⟨d', hd'⟩ := caller_of (A.valid j r' hj) hc
    have h1 : r.address = poolBirth x r'.address := by
      unfold callerMarkKeys at hk
      rcases List.mem_cons.1 hk with h | h
      · exact congrArg Prod.fst h
      · obtain ⟨j, -, h⟩ := Option.map_eq_some_iff.1 (Option.mem_toList.1 h)
        simp at h
    rw [h1]
    exact birth_fresh (P1337.apart_of hx.1 hr) hd'

theorem fresh_top {a : S12.Address} (ha : a = [] ∨ a = [0]) {d} (hd : mosaicCaller x a = some d) : d.fresh = true := by
  obtain ⟨pair, hp, h⟩ := Option.bind_eq_some_iff.1 hd
  rcases ha with rfl | rfl
  · obtain rfl := Option.some.inj h; rfl
  · obtain rfl := Option.some.inj h; rfl

/-- **The code fixes freshness.** -/
theorem fresh_code {x₀ : PalmSample} {P₀ : ℝ} {m₀ : MosaicMarks} (N : P1684.Nice c x₀ P₀ m₀) {b : S12.Address} (hb : b ∈ P1192.chartCallers c)
    {x' : PalmSample} {P' : ℝ} {m' : MosaicMarks} (hx : c.Realized x P m) (hx' : c.Realized x' P' m') {d d'}
    (hd : mosaicCaller x b = some d) (hd' : mosaicCaller x' b = some d') : d.fresh = d'.fresh := by
  rcases child_cases b with h | h | ⟨n, s, h⟩
  · rw [fresh_top (.inl h) hd, fresh_top (.inl h) hd']
  · rw [fresh_top (.inr h) hd, fresh_top (.inr h) hd']
  have hne : b ≠ [] := by rintro rfl; have := congrArg List.length h; rw [child_length] at this; cases this
  have key : P866.freshAt x b = some true ↔ P866.freshAt x' b = some true := by
    by_cases h1 : ∃ (i : ℕ) (r : MosaicRequest), (reqs c)[i]? = some r ∧ r.address = b ∧ ¬ IsCentral r ∧ ∀ a, r ≠ .terminal a .start
    · obtain ⟨i, r, hi, rfl, h2, h3⟩ := h1
      rw [fresh_key hx hi h2 h3, fresh_key hx' hi h2 h3]
    by_cases h2 : ∃ i : ℕ, (reqs c)[i]? = some (.terminal b .start)
    · obtain ⟨i, hi⟩ := h2
      have e : ∀ {x P m}, c.Realized x P m → (P866.freshAt x b = some true ↔ ∀ o ∈ rowAt x P c.key.requests m (i, false, 1), o = none) :=
        fun {x P m} hx => by
          rw [fresh_port hx hi, rowAt, ← row_empty (labels_mem (port_mem (jump_index hi) false (.inr rfl))), labels, List.map_eq_nil_iff]
      rw [e hx, e hx', rows_same hx hx' (port_mem (jump_index hi) false (.inr rfl))]
    exfalso
    obtain ⟨r, hr, hc, hu⟩ := (known_cases hb).resolve_left hne
    obtain ⟨i, hi⟩ := List.mem_iff_getElem?.1 hr
    rcases hu.cases_head with e | ⟨b', ⟨s', rfl⟩, hu⟩
    · by_cases ht : ∃ a, r = .terminal a .start
      · obtain ⟨a, rfl⟩ := ht
        subst e; exact h2 ⟨i, hi⟩
      · exact h1 ⟨i, r, hi, e.symm, hc, fun a ha => ht ⟨a, ha⟩⟩
    · by_cases hf : ∃ a, r = .fresh a
      · -- a fresh source asks for a second request of the same caller
        obtain ⟨a, rfl⟩ := hf
        obtain ⟨-, -, -, h3⟩ := N.adm.valid i _ hi
        rw [request_eq] at h3
        obtain ⟨_, -, -, -, -, r', hr', h4, h5, -, h6⟩ := h3
        obtain ⟨i', hi'⟩ := List.mem_iff_getElem?.1 hr'
        obtain ⟨k, r1, g1, g2, g3, -⟩ := P1684.birth_here N hi' (by rintro ⟨_, _, h⟩; exact h6 _ _ h)
          (by rintro a' rfl; exact h5 (by rw [← h4]; rfl)) (by rw [h4]; exact hu)
        exact h1 ⟨k, r1, g1, g2, (by rintro ⟨_, _, rfl⟩; cases g3), (by rintro a rfl; cases g3)⟩
      · obtain ⟨k, r1, g1, g2, g3, -⟩ := P1684.birth_here N hi hc (fun a ha => hf ⟨a, ha⟩) hu
        exact h1 ⟨k, r1, g1, g2, (by rintro ⟨_, _, rfl⟩; cases g3), (by rintro a rfl; cases g3)⟩
  have e1 : P866.freshAt x b = some d.fresh := by rw [P866.freshAt, hd]; rfl
  have e2 : P866.freshAt x' b = some d'.fresh := by rw [P866.freshAt, hd']; rfl
  rw [e1, e2] at key
  cases h1 : d.fresh <;> cases h2 : d'.fresh <;> simp_all

end CriticalFK.P2123
#print axioms CriticalFK.P2123.fresh_code
