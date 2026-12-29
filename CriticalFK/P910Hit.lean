import CriticalFK.P910Data
import CriticalFK.P912Code

/-! P910: the hits of the finite fan are events. For a fixed disk the callers are countable and measurable in the seeds. -/
noncomputable section
open Set MeasureTheory
open scoped Classical
open scoped CriticalFK.P912
namespace CriticalFK.P910
open S48 P658 P912 I01

variable {D : S08.Filling} (J : JoinedDisk D.1 D.2)

theorem look_measurable (c : JCl J) (S : Set Look) : MeasurableSet {u : Seeds | look (seeded J u) c ∈ S} := by
  have e : {u : Seeds | look (seeded J u) c ∈ S} =
      ⋃ r ∈ {r : Rec J 0 | ((c.disk.filling, c.sourceIndex, r.2.2.1, r.2.2.2.1) : Look) ∈ S}, {u : Seeds | record J 0 u c = r} := by
    ext u
    simp only [mem_ofPred_eq, mem_iUnion, exists_prop]
    constructor
    · intro h; exact ⟨record J 0 u c, h, rfl⟩
    · rintro ⟨r, h, rfl⟩; exact h
  rw [e]
  exact MeasurableSet.biUnion (to_countable _) fun r _ => measurableSet_record J 0 c r

theorem at_measurable (w : Window) (a : List ℕ) (c : JCl J) : MeasurableSet {u : Seeds | fanFrom J u w a = some c} :=
  (fanFrom_measurable J w a) (MeasurableSet.of_discrete (s := {some c}))

theorem robust_measurable (w : Window) (a : List ℕ) (m : ℕ) : MeasurableSet {u : Seeds | Robust J u w a m} := by
  have e : {u : Seeds | Robust J u w a m} = ⋂ b : List ℕ, ⋂ i : ℕ, ⋂ _ : b ++ [i] <+: a, ⋃ p : JCl J, ⋃ c : JCl J, ⋃ c' : JCl J,
      {u : Seeds | fanFrom J u w b = some p} ∩ ({u : Seeds | fanFrom J u w (b ++ [i]) = some c} ∩
        ({u : Seeds | fanFrom J u w (b ++ [i + m]) = some c'} ∩ ({_u : Seeds | 0 < c'.disk.filling.1} ∩
          {u : Seeds | look (seeded J u) p ∈ {l : Look | rest l.2.2.1 l.2.2.2 < c.disk.filling.1}}))) := by
    ext u
    simp only [mem_iInter, mem_iUnion]
    rfl
  rw [e]
  exact .iInter fun b => .iInter fun i => .iInter fun _ => .iUnion fun p => .iUnion fun c => .iUnion fun c' =>
    (at_measurable J w _ p).inter ((at_measurable J w _ c).inter ((at_measurable J w _ c').inter
      ((MeasurableSet.const _).inter (look_measurable J p _))))

theorem hit_measurable (w : Window) (a : List ℕ) (m : ℕ) (S : Set Look) : MeasurableSet (hit w a m S) := by
  have e : hit w a m S = ⋃ D : S08.Filling, {D} ×ˢ {u : Seeds | (D, u) ∈ hit w a m S} := by
    ext ⟨D, u⟩; simp
  rw [e]
  refine .iUnion fun D => (measurableSet_singleton D).prod ?_
  cases hJ : joinedDisk D.2 with
  | none =>
    have : {u : Seeds | (D, u) ∈ hit w a m S} = ∅ := by
      ext u
      simp only [mem_ofPred_eq, mem_empty_iff_false, iff_false]
      rintro ⟨J, h, -⟩
      exact absurd (hJ.symm.trans h) (by simp)
    rw [this]; exact .empty
  | some J =>
    have : {u : Seeds | (D, u) ∈ hit w a m S} = ⋃ c : JCl J, {u : Seeds | fanFrom J u w a = some c} ∩
        ({u : Seeds | Robust J u w a m} ∩ {u : Seeds | look (seeded J u) c ∈ S}) := by
      ext u
      simp only [mem_iUnion]
      constructor
      · rintro ⟨J', h, c, h1, h2, h3⟩
        obtain rfl := Option.some.inj (hJ.symm.trans h)
        exact ⟨c, h1, h2, h3⟩
      · rintro ⟨c, h1, h2, h3⟩
        exact ⟨J, hJ, c, h1, h2, h3⟩
    rw [this]
    exact .iUnion fun c => (at_measurable J w a c).inter ((robust_measurable J w a m).inter (look_measurable J c S))

end CriticalFK.P910
