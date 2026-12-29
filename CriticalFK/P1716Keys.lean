import CriticalFK.P1664Defs
import CriticalFK.P955Geometry
import CriticalFK.P843Birth

/-! P1716: two tapes which agree outside of the numbers of a disk `D` have the same coins at all
loops which do not meet `D`, and the same source and targets at every key with a slot outside of `D`. -/
noncomputable section
open Set
open scoped Classical
namespace CriticalFK.P1716
open I01 S03 P656 P659 P843

variable {k : ℕ} {y : ST1.Sample (ST4.size k)}

/-- The two tapes agree at everything which does not belong to `D`. -/
structure Safe (y : ST1.Sample (ST4.size k)) (D : EmbeddedDisk (ST1.representative y.1)) (w u : Seeds) : Prop where
  coin : ∀ t, (∀ b, D.dart b ≠ .inl t) → physicalDirection (k := k) (y,w) t = physicalDirection (k := k) (y,u) t
  pool : ∀ l : List ℕ, (∃ s ∈ l.drop 2, Avoids D s) →
    sourceSeed w l = sourceSeed u l ∧ ∀ j, targetSeed w l j = targetSeed u l j

theorem safe_of {D : EmbeddedDisk (ST1.representative y.1)} (hD : P1118.Fit D)
    (J : JoinedDisk D.filling.1 D.filling.2) {w u : Seeds}
    (h : ∀ q ∉ range (P1118.diskIndex D J), u q = w q) : Safe y D w u := by
  have spare : ∀ {a q : SeedKey}, q.1 ≠ 5 → P1118.diskIndex D J a = q → P1118.moved D J a = some q := by
    intro a q hq ha
    unfold P1118.diskIndex at ha
    cases hm : P1118.moved D J a with
    | none => rw [hm] at ha; exact absurd (congrArg Prod.fst ha).symm hq
    | some v => rw [hm] at ha; exact congrArg some ha
  constructor
  · intro t ht
    have hq : ((0 : Fin 6), ([] : List ℕ), physicalLoopKey (ST1.representative y.1) t) ∉
        range (P1118.diskIndex D J) := by
      rintro ⟨a, ha⟩
      rcases localKeys_cases (P1118.moved_local (spare (show (0 : Fin 6) ≠ 5 by decide) ha)) with
        ⟨i, j, -, he, hl⟩ | ⟨c, a, b, j, hc, -, he, -⟩
      · obtain ⟨b, t', v, -, -, hv, hk⟩ := translatedLoop_some hl
        have hj : physicalLoopKey (ST1.representative y.1) t = j := congrArg (fun q : SeedKey => q.2.2) he
        obtain ⟨b', hb'⟩ := P1118.exact_whole hD.exact hv (hk.trans hj.symm)
        exact ht b' hb'
      · have h1 : (0 : Fin 6) = c := congrArg Prod.fst he
        rcases hc with rfl | rfl
        · exact absurd h1 (by decide)
        · exact absurd h1 (by decide)
    exact congrArg (fun r : ℝ => decide (r < 1 / 2)) (h _ hq).symm
  · rintro l ⟨s, hs, hav⟩
    have key : ∀ (c : Fin 6) (j : ℕ), c = 1 ∨ c = 2 → u (c,l,j) = w (c,l,j) := by
      intro c j hc
      apply h
      rintro ⟨a, ha⟩
      have h5 : c ≠ 5 := by rcases hc with rfl | rfl <;> decide
      rcases localKeys_cases (P1118.moved_local (spare h5 ha)) with
        ⟨i, j, -, he, -⟩ | ⟨c', a, b, j', -, -, he, hb⟩
      · have h1 : c = 0 := congrArg Prod.fst he
        subst h1
        rcases hc with hc | hc
        · exact absurd hc (by decide)
        · exact absurd hc (by decide)
      · obtain rfl : l = b := congrArg (fun q : SeedKey => q.2.1) he
        obtain ⟨φ, hφ⟩ := hD.names (J := J)
        obtain ⟨c₁, l₁, -, -, -, -, hin, rfl⟩ := birthMap_some (P1118.birth_map hφ hb)
        obtain ⟨i, hi, rfl⟩ := List.mem_map.mp ((List.mergeSort_perm _ _).mem_iff.mp hs)
        obtain ⟨d, rfl⟩ := hin i hi
        exact hav d (hφ d).symm
    exact ⟨(key 1 0 (.inl rfl)).symm, fun j => (key 2 j (.inr rfl)).symm⟩

theorem mem_key {n : ℕ+} {M : ST1.Decorated n} {D : EmbeddedDisk M} {s : ℕ} (h : s ∈ D.boundary) :
    s ∈ D.key.drop 2 :=
  (List.mergeSort_perm D.boundary (· ≤ ·)).mem_iff.mpr h

end CriticalFK.P1716
