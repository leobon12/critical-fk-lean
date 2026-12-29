import CriticalFK.P914Transfer

/-! P914: countably many seed arrays represent all finite readouts. -/
noncomputable section
open Set
open scoped Classical
namespace CriticalFK.P914
open S48

theorem countable_step : Countable F14.Step := by
  refine Function.Injective.countable (f := fun s : F14.Step =>
    (match s with
      | .bridge s j => (decide (s = .left), .inl j)
      | .face s r => (decide (s = .left), .inr r) : Bool × (ℕ ⊕ List ℕ))) ?_
  rintro (⟨s, j⟩ | ⟨s, r⟩) (⟨s', j'⟩ | ⟨s', r'⟩) h <;> cases s <;> cases s' <;> simp_all

theorem countable_sides : Countable S08.SideLengths :=
  Function.Injective.countable (f := fun s : S08.SideLengths => (s.left, s.right))
    (by rintro ⟨a, b⟩ ⟨c, d⟩ h; simp_all)

theorem countable_disk {n : ℕ+} (M : ST1.Decorated n) : Countable (I01.EmbeddedDisk M) := by
  have : Countable S08.Filling := inferInstanceAs (Countable (Σ p : ℕ, S03.Disk p))
  have h : ∀ F : S08.Filling, Countable (S03.DiskDart F.2 → S03.TutteSide M) := fun F => inferInstance
  refine Function.Injective.countable (f := fun p : I01.EmbeddedDisk M =>
    ((⟨p.filling, p.dart⟩ : Σ F : S08.Filling, S03.DiskDart F.2 → S03.TutteSide M), p.anchor, p.blue)) ?_
  rintro ⟨a, b, c, d⟩ ⟨a', b', c', d'⟩ h
  cases h; rfl

theorem countable_caller {n : ℕ+} (M : ST1.Decorated n) : Countable (I01.FanCaller M) := by
  have := countable_disk M
  refine Function.Injective.countable (f := fun p : I01.FanCaller M =>
    (p.disk, p.poolKey, p.originalRim, p.eligible, p.sourceIndex, p.fresh, p.positive)) ?_
  rintro ⟨a, b, c, d, e, f, g⟩ ⟨a', b', c', d', e', f', g'⟩ h
  cases h; rfl

/-- Addresses of length `≤ d` with labels `< N`. -/
abbrev Short (d N : ℕ) := {a : List ℕ // a.length ≤ d ∧ ∀ i ∈ a, i < N}

theorem finite_short (d N : ℕ) : Finite (Short d N) := by
  have h : ((List.map (Fin.val : Fin N → ℕ)) '' {l : List (Fin N) | l.length ≤ d}).Finite :=
    (List.finite_length_le (Fin N) d).image _
  suffices h' : {a : List ℕ | a.length ≤ d ∧ ∀ i ∈ a, i < N}.Finite from h'.to_subtype
  refine h.subset ?_
  rintro a ⟨h1, h2⟩
  exact ⟨a.pmap Fin.mk h2, by simpa using h1, by simp [List.map_pmap]⟩

/-- Everything which `CallerNear` reads from the seeds, with rounded numbers. -/
def callerCode {D : S08.Filling} (J : I01.JoinedDisk D.1 D.2) (N : ℕ) (η : ℝ) (u : I01.Seeds)
    (c : I01.FanCaller (ST1.representative J.sample.1)) :
    I01.FanCaller (ST1.representative J.sample.1) × Bool × ℤ × (Fin N → ℤ) × (Fin N → Option ℕ) ×
      S08.SideLengths × List F14.Step :=
  (c, I01.callerDirection (seeded J u) c, ⌊I01.sourceSeed u c.disk.key / η⌋,
    fun j => ⌊I01.targetSeed u c.poolKey j / η⌋, fun j => c.targetAt (seeded J u) j,
    callerSplit (seeded J u) c, callerSteps (seeded J u) c)

theorem close_of_floor {η s t : ℝ} (hη : 0 < η) (h : ⌊s / η⌋ = ⌊t / η⌋) : |s - t| ≤ η := by
  have h1 := Int.abs_sub_lt_one_of_floor_eq_floor h
  rw [← sub_div, abs_div, abs_of_pos hη, div_lt_one hη] at h1
  exact h1.le

theorem same_of_code {D : S08.Filling} {J : I01.JoinedDisk D.1 D.2} {N : ℕ} {η : ℝ} (hη : 0 < η) {u u' : I01.Seeds}
    {c c' : I01.FanCaller (ST1.representative J.sample.1)} (h : callerCode J N η u c = callerCode J N η u' c') :
    c = c' ∧ SameNumbers J u u' N η c := by
  simp only [callerCode, Prod.mk.injEq] at h
  obtain ⟨rfl, h1, h2, h3, h4, h5, h6⟩ := h
  exact ⟨rfl, h1, close_of_floor hη h2, fun j hj => close_of_floor hη (congrFun h3 ⟨j, hj⟩),
    fun j hj => congrFun h4 ⟨j, hj⟩, h5, h6⟩

def fanCode {D : S08.Filling} (J : I01.JoinedDisk D.1 D.2) (w : Option (ℕ × ℕ)) (d N : ℕ) (η : ℝ) (u : I01.Seeds)
    (a : Short d N) := (fanFrom J u w a.1).map (callerCode J N η u)

theorem agree_of_code {D : S08.Filling} {J : I01.JoinedDisk D.1 D.2} {w} {d N : ℕ} {η : ℝ} (hη : 0 < η)
    {u u' : I01.Seeds} (h : fanCode J w d N η u = fanCode J w d N η u') : Agree J u u' w d N η := by
  intro a ha hl
  have h1 : (fanFrom J u w a).map (callerCode J N η u) = (fanFrom J u' w a).map (callerCode J N η u') :=
    congrFun h ⟨a, ha, hl⟩
  cases hc : fanFrom J u w a with
  | none =>
    cases hc' : fanFrom J u' w a with
    | none => exact ⟨rfl, fun c h => by cases h⟩
    | some c' => rw [hc, hc'] at h1; cases h1
  | some c =>
    cases hc' : fanFrom J u' w a with
    | none => rw [hc, hc'] at h1; cases h1
    | some c' =>
      rw [hc, hc'] at h1
      obtain ⟨rfl, h2⟩ := same_of_code hη (Option.some.inj h1)
      exact ⟨rfl, fun c h => by cases h; exact h2⟩

/-- **Countably many inputs represent all.** -/
theorem exists_representatives (w : Option (ℕ × ℕ)) (d N : ℕ) {η : ℝ} (hη : 0 < η) :
    ∃ S : Set FanInput, S.Countable ∧ ∀ (D : S08.Filling) (u : I01.Seeds), ∃ u', (D, u') ∈ S ∧
      ∀ J, I01.joinedDisk D.2 = some J → Agree J u u' w d N η := by
  have : Countable S08.Filling := inferInstanceAs (Countable (Σ p : ℕ, S03.Disk p))
  have key : ∀ D : S08.Filling, ∃ S : Set I01.Seeds, S.Countable ∧ ∀ u, ∃ u' ∈ S,
      ∀ J, I01.joinedDisk D.2 = some J → Agree J u u' w d N η := by
    intro D
    cases hJ : I01.joinedDisk D.2 with
    | none => exact ⟨{0}, countable_singleton _, fun u => ⟨0, rfl, fun J h => by cases h⟩⟩
    | some J =>
      have := countable_step
      have := countable_sides
      have := countable_caller (ST1.representative J.sample.1)
      have := finite_short d N
      refine ⟨range (Function.invFun (fanCode J w d N η)), countable_range _, fun u => ⟨_, mem_range_self (fanCode J w d N η u), ?_⟩⟩
      intro J' h
      cases h
      exact agree_of_code hη (Function.invFun_eq (f := fanCode J w d N η) ⟨u, rfl⟩).symm
  choose S hS h using key
  refine ⟨⋃ D, Prod.mk D '' S D, countable_iUnion fun D => (hS D).image _, fun D u => ?_⟩
  obtain ⟨u', hu, h'⟩ := h D u
  exact ⟨u', mem_iUnion.2 ⟨D, u', hu, rfl⟩, h'⟩

#print axioms exists_representatives
end CriticalFK.P914
