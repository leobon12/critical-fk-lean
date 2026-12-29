import CriticalFK.P1972Steps
import CriticalFK.P1972Make

/-! P1972: births, targets, marks and codes of the callers of two corresponding maps. -/
noncomputable section
open Set
open scoped Classical
namespace CriticalFK.P1972
open I01 S03 S08 S48 P656 P659
open P1302 (callers codeOf)

variable {x y : PalmSample}

theorem size_eq {R : TutteSide (Mp x) → TutteSide (Mp y) → Prop} {D : Dk x} {E : Dk y} (h : DiskRel R D E) : E.filling.1 = D.filling.1 :=
  (congrArg Sigma.fst h.choose).symm

theorem key_positive {v : PalmSample} {D : Dk v} (h : 0 < D.filling.1) :
    D.key = (if D.blue then 1 else 0) :: 0 :: D.boundary.mergeSort (· ≤ ·) := by
  unfold EmbeddedDisk.key; rw [ite_eq_right (Nat.pos_iff_ne_zero.1 h)]

theorem sorted_eq {l l' : List ℕ} : l.mergeSort (· ≤ ·) = l'.mergeSort (· ≤ ·) ↔ l.Perm l' := by
  constructor
  · intro h
    exact (List.mergeSort_perm l _).symm.trans (h ▸ List.mergeSort_perm l' _)
  · intro h
    refine List.Perm.eq_of_pairwise (le := (· ≤ ·)) (fun a b _ _ h1 h2 => le_antisymm h1 h2) (List.pairwise_mergeSort' (· ≤ ·) l)
      (List.pairwise_mergeSort' (· ≤ ·) l') (((List.mergeSort_perm l _).trans h).trans (List.mergeSort_perm l' _).symm)

/-- Equal keys stay equal. -/
theorem Keyed.iff {W : Across x.2.1 y.2.1} {k k' l l' : List ℕ} (h : Keyed W k k') (h' : Keyed W l l') : k = l ↔ k' = l' := by
  obtain ⟨D, E, a1, a2, a3, rfl, rfl⟩ := h
  obtain ⟨D', E', b1, b2, b3, rfl, rfl⟩ := h'
  rw [key_positive a1, key_positive b1, key_positive (size_eq a2 ▸ a1), key_positive (size_eq b2 ▸ b1), a3, b3,
    a2.boundary W.number, b2.boundary W.number]
  simp only [List.cons.injEq, sorted_eq]
  refine and_congr_right fun _ => and_congr_right fun _ => ?_
  exact ⟨fun h => h.map _, fun h => (List.map_perm_map_iff W.names.injective).1 h⟩

theorem Pal.keyed {W : Across x.2.1 y.2.1} {d : Cl x} {e : Cl y} (h : Pal W d e) (hp : 0 < d.disk.filling.1) :
    Keyed W d.disk.key e.disk.key := .of h.rel hp

/-- The allowed entries of the two lists have the same numbers. -/
theorem Pal.allowed {W : Across x.2.1 y.2.1} {d : Cl x} {e : Cl y} (h : Pal W d e) (hp : 0 < d.disk.filling.1) (j : ℕ) :
    (∃ t, e.targetAt y.2.1 j = some t ∧ t ∈ e.eligible ∧ t ≠ e.active) ↔ ∃ t, d.targetAt x.2.1 j = some t ∧ t ∈ d.eligible ∧ t ≠ d.active := by
  rw [h.rel.targetAt hp, h.rel.eligible, h.rel.active h.valid hp]
  constructor
  · rintro ⟨t, h1, h2, h3⟩
    obtain ⟨u, hu, rfl⟩ := Option.map_eq_some_iff.1 h1
    exact ⟨u, hu, (List.mem_map_of_injective W.names.injective).1 h2, fun h => h3 (congrArg _ h)⟩
  · rintro ⟨t, h1, h2, h3⟩
    exact ⟨W.names t, by rw [h1]; rfl, List.mem_map_of_mem h2, fun h => h3 (W.names.injective h)⟩

variable (T : Twin x y)
include T

theorem Twin.index {a : S12.Address} (h : Here T.W a) : targetPoolIndex y a = targetPoolIndex x a := by
  obtain ⟨d, e, hd, he, hp, h0⟩ := h
  unfold targetPoolIndex
  rw [hd, he]
  dsimp only
  have key : ∀ {p q : ℕ → Prop} [hp : DecidablePred p] [hq : DecidablePred q], (∀ j, q j ↔ p j) →
      (if h : ∃ j, q j then some (Nat.find h) else none) = if h : ∃ j, p j then some (Nat.find h) else none := by
    intro p q hp hq h
    obtain rfl : q = p := funext fun j => propext (h j)
    obtain rfl : hq = hp := Subsingleton.elim _ _
    rfl
  exact key (hp.allowed h0)

/-- An allowed target exists in both maps. -/
theorem Twin.aimed {a : S12.Address} (h : Here T.W a) (hx : ∀ d, mosaicCaller x a = some d → (∃ t ∈ d.eligible, t ≠ d.active) →
    (targetPoolIndex x a).isSome) : ∀ e, mosaicCaller y a = some e → (∃ t ∈ e.eligible, t ≠ e.active) → (targetPoolIndex y a).isSome := by
  intro e' he' ht
  rw [T.index h]
  obtain ⟨d, e, hd, he, hp, h0⟩ := h
  obtain rfl := Option.some.inj (he.symm.trans he')
  refine hx d hd ?_
  obtain ⟨t, h1, h2⟩ := ht
  rw [hp.rel.eligible] at h1
  rw [hp.rel.active hp.valid h0] at h2
  obtain ⟨u, hu, rfl⟩ := List.mem_map.1 h1
  exact ⟨u, hu, fun h => h2 (congrArg _ h)⟩

theorem Twin.birth {a : S12.Address} (h : ∀ j, Here T.W (a.take j)) : poolBirth y a = poolBirth x a := by
  obtain ⟨d, e, hd, he, hp, h0⟩ := (by simpa using h a.length : Here T.W a)
  unfold poolBirth
  rw [hd, he]
  dsimp only
  congr 2
  congr 1
  funext j
  obtain ⟨d', e', hd', he', hp', h0'⟩ := h j
  rw [hd', he']
  simp only [Option.map_some, Option.getD_some]
  exact decide_eq_decide.2 ((hp'.pool h0').iff (hp.pool h0)).symm

theorem Twin.marks {h : ℕ} (H : ∀ r ∈ mosaicRequests h, ∀ j, Here T.W (r.address.take j)) : chartMarkKeys y h = chartMarkKeys x h := by
  unfold chartMarkKeys
  congr 1
  refine List.flatMap_congr fun r hr => ?_
  have key : callerMarkKeys y r.address = callerMarkKeys x r.address := by
    unfold callerMarkKeys
    rw [T.birth (H r hr), T.index (by simpa using H r hr r.address.length)]
  rcases r with a | ⟨a, t, u⟩ | ⟨a, κ⟩ | ⟨a, κ⟩ | ⟨a, κ, t, u⟩ | ⟨t, u⟩ | ⟨a, t⟩
  all_goals first | exact key | rfl | skip
  cases t <;> first | rfl | exact key

theorem Twin.code_eq {a : S12.Address} (L : ℕ) (E : List ℕ) (s t : Bool) :
    ((mosaicCaller y a).map fun d => codeOf y.2.1 d L E s t) = (mosaicCaller x a).map fun d => codeOf x.2.1 d L E s t := by
  have h := T.code a
  generalize mosaicCaller x a = o at h ⊢
  generalize mosaicCaller y a = o' at h ⊢
  cases h with
  | none => rfl
  | some h => exact congrArg some (P1596.code_related h.rel h.valid h.valid' h.loc h.loc' L E s t)

theorem Twin.slot {a : S12.Address} (h : Here T.W a) (j : ℕ) :
    ((mosaicCaller y a).bind fun d => (d.targetAt y.2.1 j).map fun t => d.originalRim.idxOf t).getD 0 =
      ((mosaicCaller x a).bind fun d => (d.targetAt x.2.1 j).map fun t => d.originalRim.idxOf t).getD 0 := by
  obtain ⟨d, e, hd, he, hp, h0⟩ := h
  rw [hd, he]
  simp only [Option.bind_some]
  rw [hp.rel.targetAt h0, hp.rel.rim, Option.map_map]
  congr 2
  funext t
  exact idxOf_map_perm _ _ _

theorem Twin.rim (a : S12.Address) : P1751.rimLen y a = P1751.rimLen x a := by
  have h := T.code a
  unfold P1751.rimLen
  generalize mosaicCaller x a = o at h ⊢
  generalize mosaicCaller y a = o' at h ⊢
  cases h with
  | none => rfl
  | some h => simp [h.rel.rim]

end CriticalFK.P1972
