import CriticalFK.P1629Normal
import CriticalFK.P866Affine
import CriticalFK.P1337Mark

/-! P1803: the length ledger, second part. The perimeter of a disk at its birth and the source of a caller. A request at or below `a`
gives a terminal of `a` (`NormalQ.chains`), so `P865.aff_birth` applies; the blue root is the sum of the central slices.
The source of an explored fresh caller is the coordinate `.freshMark` of its own birth; a caller which is not fresh has source index 0. -/
noncomputable section
open Set
open scoped Classical
namespace CriticalFK.P1803
open I01 P872 P873
open P865 (Adm adm_of Aff reqs centrals outerAt mem_centrals Occurs Under)
open P866 (rim sourceAt freshAt Known explores)

variable {c : FiniteChartCode} {x : PalmSample} {P : ℝ} {m : MosaicMarks}

/-- A prefix is an ancestor. -/
theorem under_of_prefix {a b : S12.Address} (h : a <+: b) (ha : a ≠ []) : Under a b := by
  obtain ⟨d, rfl⟩ := h
  induction d using List.reverseRecOn with
  | nil => rw [List.append_nil]; exact .refl
  | append_singleton d s ih =>
    refine ih.tail ⟨s, ?_⟩
    rw [child, ite_eq_right (by simp [ha]), List.append_assoc]

theorem known_cases {a : S12.Address} (h : Known c a) : a = [] ∨ Occurs (reqs c) a := by
  obtain ⟨r, hr, hp⟩ := h
  by_cases ha : a = []
  · exact .inl ha
  · refine .inr ⟨r, hr, ?_, under_of_prefix hp ha⟩
    rintro ⟨t, u, rfl⟩
    exact ha (List.prefix_nil.1 hp)

/-- A code with a request cuts its loop into two disks. -/
theorem roots (hR : c.Realized x P m) {r} (hr : r ∈ reqs c) : ∃ pair, embeddedCut (markedLoop x) = some pair := by
  obtain ⟨i, hi⟩ := List.mem_iff_getElem?.1 hr
  have hv := (adm_of hR.1).valid i r hi
  obtain ⟨d, hd⟩ : ∃ d, mosaicCaller x r.address = some d := by
    by_cases hc : IsCentral r
    · obtain ⟨t, u, rfl⟩ := hc
      obtain ⟨z, hz⟩ := Option.isSome_iff_exists.1 hv.2.1
      change mosaicState x [] 0 = some z at hz
      change ∃ d, mosaicCaller x [] = some d
      cases h : mosaicCaller x [] with
      | none => simp [mosaicState, h] at hz
      | some d => exact ⟨d, rfl⟩
    · exact P865.caller_of hv hc
  exact P865.cut_of hd

theorem perimeter_of (hN : P1629.Normal c) (a : S12.Address) (ha : Known c a) : Aff c fun x _ _ => ((rim x a).length : ℤ) := by
  have hrim : ∀ x : PalmSample, ((rim x a).length : ℤ) = ((mosaicCaller x a).map fun d => (d.disk.filling.1 : ℤ)).getD 0 := by
    intro x
    unfold P866.rim
    cases mosaicCaller x a with
    | none => rfl
    | some d => simp [P656.boundary_length]
  rcases known_cases ha with rfl | hocc
  · obtain ⟨r, hr, -⟩ := ha
    refine (Aff.sum (f := fun i x P m => outerAt x P m (reqs c) i) (centrals (reqs c)) fun i hi => ?_).congr fun x P m hR => ?_
    · obtain ⟨t, u, h⟩ := mem_centrals.1 hi
      exact P865.aff_outer h rfl
    · obtain ⟨pair, hp⟩ := roots hR hr
      rw [hrim, (P865.central_lengths (adm_of hR.1) hp).1, ← (P874.central_split x hp).2.1]
      simp [mosaicCaller, hp, freshCaller]
  · obtain ⟨_, _, i, t, hi, -⟩ := hN.chains a hocc
    exact (P865.aff_birth (P865.births_of hN.chains hN.names hN.links) hi).congr fun x P m _ => hrim x

/-- A caller which is not fresh starts at its attachment point. -/
theorem source_zero {a : S12.Address} {d} (hd : mosaicCaller x a = some d) (hf : d.fresh = false) : d.sourceIndex = 0 := by
  rcases P1311.address_cases a with rfl | rfl | ⟨n, s, rfl⟩
  · obtain ⟨D, b, -, rfl⟩ := P964.root_call (.inl rfl) hd; cases hf
  · obtain ⟨D, b, -, rfl⟩ := P964.root_call (.inr rfl) hd; cases hf
  · obtain ⟨d', -, e, -, rfl⟩ := P964.child_call hd
    rcases P957.detached_shape x.2.1 d' e with ⟨pos, h⟩ | ⟨-, h⟩
    · rw [h] at hf; cases hf
    · rw [h]

/-- The source of a fresh caller which is explored is a coordinate. -/
theorem fresh_source (hR : c.Realized x P m) {a : S12.Address} {r} (hr : r ∈ reqs c) (ha : r.address = a) (he : explores r = true)
    (hf : freshAt x a = some true) : (a, 0) ∈ c.key.marks := by
  have hk : c.key.marks = chartMarkKeys x c.key.requests := congrArg (fun c : FiniteChartCode => c.key.marks) hR.2.symm
  rw [hk]
  obtain ⟨d, hd, hdf⟩ := Option.map_eq_some_iff.1 hf
  have hA := P1337.apart_of hR.1 hr
  rw [ha] at hA
  obtain ⟨b, -, -, -, hb⟩ := P1337.birth_of hA hd
  refine List.mem_dedup.2 (List.mem_flatMap.2 ⟨r, hr, ?_⟩)
  have hm : (a, 0) ∈ callerMarkKeys x r.address := by
    rw [ha, callerMarkKeys, hb.1 hdf]; exact List.mem_cons_self
  cases r with
  | terminal b t => cases t <;> first | exact hm | cases he
  | central t u => cases he
  | _ => exact hm

theorem source_of (a : S12.Address)
    (h : (∃ r ∈ reqs c, r.address = a ∧ explores r = true) ∨ ∀ x P m, c.Realized x P m → freshAt x a = some false) :
    Aff c fun x _ _ => sourceAt x a := by
  by_cases hex : ∃ x P m, c.Realized x P m ∧ freshAt x a = some true
  · obtain ⟨x0, P0, m0, h0, hf0⟩ := hex
    obtain ⟨r, hr, hra, he⟩ := h.resolve_right fun h => by have := h x0 P0 m0 h0; rw [hf0] at this; cases this
    have hmem : S12.CoordinateKey.freshMark (Encodable.encode a) 0 ∈ c.key.schema.first :=
      List.mem_append_right _ (List.mem_map.2 ⟨(a, 0), fresh_source h0 hr hra he hf0, rfl⟩)
    have hi := List.idxOf_lt_length_iff.mpr hmem
    have hk : c.key.schema.first[(⟨_, hi⟩ : Fin c.key.schema.first.length)] = .freshMark (Encodable.encode a) 0 := List.getElem_idxOf hi
    refine ⟨.first ⟨_, hi⟩, fun x P m _ => ?_⟩
    simp only [S12.SlotExpression.eval, chartCoordinates]
    rw [hk]
    simp only [Encodable.encodek, Option.getD_some, birthMarkValue, sourceAt]
    cases mosaicCaller x a <;> rfl
  · refine (Aff.const 0).congr fun x P m hR => ?_
    unfold P866.sourceAt
    cases hd : mosaicCaller x a with
    | none => rfl
    | some d =>
      have hf : d.fresh = false := by
        by_contra h'
        exact hex ⟨x, P, m, hR, by rw [P866.freshAt, hd, Option.map_some, Bool.eq_true_of_not_eq_false h']⟩
      simp [source_zero hd hf]

end CriticalFK.P1803
#print axioms CriticalFK.P1803.perimeter_of
#print axioms CriticalFK.P1803.source_of
