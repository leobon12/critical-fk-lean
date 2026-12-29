import CriticalFK.P487Disk
import CriticalFK.P70Permutations

/-! P656: boundary labels are genuine, distinct dart occurrences. -/
noncomputable section
open scoped Classical
namespace CriticalFK.P656
open I01 S03

theorem flagNumber_injective {n : ℕ+} : Function.Injective (@flagNumber n) := by
  rintro ⟨⟨i, b⟩, c⟩ ⟨⟨j, d⟩, e⟩ h
  cases b <;> cases c <;> cases d <;> cases e <;>
    simp only [flagNumber, Bool.false_eq_true, ↓reduceIte] at h <;>
    first | omega | (congr 2; apply Fin.ext; omega)

theorem sideNumber_injective {n : ℕ+} {M : ST1.Decorated n} :
    Function.Injective (@sideNumber n M) := by
  have hs (q : TutteTriangle M) :
      ∃ t, flagNumber t = sInf {i | ∃ t, flagNumber t = i ∧ triangleOf M t = q} ∧
        triangleOf M t = q := by
    have hne : {i | ∃ t : ST1.Flag n, flagNumber t = i ∧ triangleOf M t = q}.Nonempty :=
      ⟨flagNumber (triangleFlag M q), triangleFlag M q, rfl,
        P70.triangleOf_triangleFlag M q⟩
    exact Nat.sInf_mem hne
  intro a b h
  cases a with
  | inl a =>
    cases b with
    | inl b =>
      have hab : flagNumber a = flagNumber b := by
        simp only [sideNumber] at h
        omega
      exact congrArg Sum.inl (flagNumber_injective hab)
    | inr b => simp only [sideNumber] at h; omega
  | inr a =>
    cases b with
    | inl b => simp only [sideNumber] at h; omega
    | inr b =>
      obtain ⟨t, ht, hta⟩ := hs a
      obtain ⟨u, hu, hub⟩ := hs b
      have htu : flagNumber t = flagNumber u := by
        simp only [sideNumber] at h
        omega
      obtain rfl := flagNumber_injective htu
      exact congrArg Sum.inr (hta.symm.trans hub)

variable {n : ℕ+} {M : ST1.Decorated n}

def slotDart (D : EmbeddedDisk M) (hp : 0 < D.filling.1) (i : ℕ) :
    DiskDart D.filling.2 := (P487.bd_exists D.filling.2 hp i).choose

theorem slotDart_spec (D : EmbeddedDisk M) (hp : 0 < D.filling.1) (i : ℕ) :
    boundaryDart D.filling.2 i = some (slotDart D hp i) :=
  (P487.bd_exists D.filling.2 hp i).choose_spec

theorem boundary_eq_map (D : EmbeddedDisk M) (hp : 0 < D.filling.1) :
    D.boundary = (List.range D.filling.1).map
      (fun i => sideNumber (D.dart (slotDart D hp i))) := by
  apply List.filterMap_eq_map_iff_forall_eq_some.mpr
  intro i _
  rw [slotDart_spec]
  rfl

theorem boundary_length (D : EmbeddedDisk M) : D.boundary.length = D.filling.1 := by
  rcases Nat.eq_zero_or_pos D.filling.1 with hp | hp
  · simp [EmbeddedDisk.boundary, hp]
  · simp [boundary_eq_map D hp]

theorem boundary_get (D : EmbeddedDisk M) {i : ℕ} (hi : i < D.filling.1) :
    D.boundary[i]? = some (sideNumber (D.dart (slotDart D (by omega) i))) := by
  rw [boundary_eq_map D (by omega)]
  simp [hi]

theorem boundary_mem (D : EmbeddedDisk M) {v : ℕ} : v ∈ D.boundary ↔
    ∃ i < D.filling.1, ∃ d, boundaryDart D.filling.2 i = some d ∧
      sideNumber (D.dart d) = v := by
  simp only [EmbeddedDisk.boundary, List.mem_filterMap, List.mem_range,
    Option.map_eq_some_iff, Function.comp_apply]

theorem boundary_nodup (D : EmbeddedDisk M) (hD : Function.Injective D.dart) :
    D.boundary.Nodup := by
  rcases Nat.eq_zero_or_pos D.filling.1 with hp | hp
  · simp [EmbeddedDisk.boundary, hp]
  · rw [boundary_eq_map D hp]
    apply List.Nodup.map_on _ List.nodup_range
    intro i hi j hj hij
    have h := hD (sideNumber_injective hij)
    apply P487.bd_inj D.filling.2 (List.mem_range.mp hi) (List.mem_range.mp hj)
    rw [slotDart_spec D hp i, slotDart_spec D hp j, h]

end CriticalFK.P656
