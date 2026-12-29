import CriticalFK.P551Readouts

/-! P962: readers of the tape with countably many values.
`Disc f` says that all level sets of `f` are measurable; no sigma algebra on the
target is needed, and the property is closed under dependent composition. -/
noncomputable section
open Set MeasureTheory
open scoped Classical
namespace CriticalFK.P962
open I01

def Disc {Ω C : Type*} [MeasurableSpace Ω] (f : Ω → C) : Prop :=
  ∀ c, MeasurableSet {u | f u = c}

section
variable {Ω C D E B : Type*} [MeasurableSpace Ω]

theorem Disc.const (c : C) : Disc (fun _ : Ω => c) := fun _ => MeasurableSet.const _

theorem Disc.set [Countable C] {f : Ω → C} (hf : Disc f) (Q : C → Prop) :
    MeasurableSet {u | Q (f u)} := by
  have : {u | Q (f u)} = ⋃ c : {c // Q c}, {u | f u = c.1} := by
    ext u; simp
  rw [this]
  exact MeasurableSet.iUnion fun c => hf c.1

/-- Dependent composition: only the inner reader needs countably many values. -/
theorem Disc.bind [Countable C] {f : Ω → C} (hf : Disc f) {g : C → Ω → D}
    (hg : ∀ c, Disc (g c)) : Disc (fun u => g (f u) u) := by
  intro d
  have : {u | g (f u) u = d} = ⋃ c, {u | f u = c} ∩ {u | g c u = d} := by
    ext u; simp
  rw [this]
  exact MeasurableSet.iUnion fun c => (hf c).inter (hg c d)

theorem Disc.comp [Countable C] {f : Ω → C} (hf : Disc f) (h : C → D) :
    Disc (fun u => h (f u)) := fun d => hf.set (fun c => h c = d)

theorem Disc.comp₂ [Countable C] [Countable D] {f : Ω → C} {g : Ω → D}
    (hf : Disc f) (hg : Disc g) (h : C → D → E) : Disc (fun u => h (f u) (g u)) :=
  hf.bind (g := fun c u => h c (g u)) fun c => hg.comp (h c)

theorem Disc.read [Countable C] [MeasurableSpace B] {f : Ω → C} (hf : Disc f)
    {g : C → Ω → B} (hg : ∀ c, Measurable (g c)) : Measurable (fun u => g (f u) u) := by
  intro s hs
  have : (fun u => g (f u) u) ⁻¹' s = ⋃ c, {u | f u = c} ∩ g c ⁻¹' s := by
    ext u; simp
  rw [this]
  exact MeasurableSet.iUnion fun c => (hf c).inter (hg c hs)

theorem Disc.measurable [Countable C] [MeasurableSpace B] {f : Ω → C} (hf : Disc f)
    (h : C → B) : Measurable (fun u => h (f u)) :=
  hf.read (g := fun c _ => h c) fun _ => measurable_const

theorem Disc.of_measurable [MeasurableSpace C] [MeasurableSingletonClass C] {f : Ω → C}
    (hf : Measurable f) : Disc f := fun c => hf (measurableSet_singleton c)

/-- Search for the first success, with failure recorded. -/
theorem Disc.find {p : Ω → ℕ → Prop} (hp : ∀ j, MeasurableSet {u | p u j}) :
    Disc (fun u => if h : ∃ j, p u j then some (Nat.find h) else none) := by
  intro o
  cases o with
  | none =>
    have : {u | (if h : ∃ j, p u j then some (Nat.find h) else none) = none} =
        (⋃ j, {u | p u j})ᶜ := by
      ext u; simp
    rw [this]
    exact (MeasurableSet.iUnion hp).compl
  | some j =>
    have : {u | (if h : ∃ j, p u j then some (Nat.find h) else none) = some j} =
        {u | p u j} ∩ ⋂ i : Fin j, {u | p u i.1}ᶜ := by
      ext u
      simp only [mem_ofPred_eq, mem_inter_iff, mem_iInter, mem_compl_iff]
      by_cases h : ∃ j, p u j
      · rw [dite_eq_left h, Option.some.injEq, Nat.find_eq_iff]
        exact and_congr_right fun _ => ⟨fun H i => H i.1 i.2, fun H i hi => H ⟨i,hi⟩⟩
      · rw [dite_eq_right h]
        exact ⟨fun H => by simp at H, fun H => (h ⟨j,H.1⟩).elim⟩
    rw [this]
    exact (hp j).inter (MeasurableSet.iInter fun i => (hp i.1).compl)

theorem Disc.list_map {A : Type*} [Countable C] {f : A → Ω → C} (hf : ∀ a, Disc (f a)) (l : List A) :
    Disc (fun u => l.map (fun a => f a u)) := by
  induction l with
  | nil => exact Disc.const _
  | cons a l ih => exact (hf a).comp₂ ih (fun x y => x :: y)
end

theorem cyclicSlot_disc (p : ℕ) (key : SeedKey) :
    Disc (fun u : Seeds => cyclicSlot p (u key)) := by
  by_cases hp : 0 < p
  · have hf : Disc (fun u : Seeds => ⌊u key * p⌋₊) :=
      Disc.of_measurable ((measurable_pi_apply key).mul_const _).nat_floor
    have := hf.comp (fun m => (some ⟨m % p, Nat.mod_lt _ hp⟩ : Option (Fin p)))
    simpa only [cyclicSlot, dite_eq_left hp] using this
  · simpa only [cyclicSlot, dite_eq_right hp] using Disc.const (none : Option (Fin p))

end CriticalFK.P962
