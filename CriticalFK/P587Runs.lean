import CriticalFK.P587Observe
import CriticalFK.P419Raw

/-! The charges of one run: their event reads the start of the run and its continued word only,
and costs the auxiliary bound of their number. -/
noncomputable section
open MeasureTheory
open scoped Classical BigOperators ENNReal
namespace CriticalFK.P587
open I01 F14 S19 S21 P574

variable {d : ℕ}

/-- The actual observation at fixed bases. -/
def witness (s : Scales) (t : Fin d → ℤ) (x : HelperSample) : WitnessObservation d where
  main := labelPath x.main
  base := t
  helper a i g := taggedHelper x t (s.r i) a g

def reading (s : Scales) (t : Fin d → ℤ) (x : HelperSample) (y : AuxiliaryCharge d) :
    HelperObservation := taggedHelper x t (s.r y.probe) y.base y.tag

/-- The run which is read by a charge. -/
def runIndex (s : Scales) (t : Fin d → ℤ) (x : HelperSample) (y : AuxiliaryCharge d) : ℕ :=
  child x t (s.r y.probe) y.base y.tag * (2*d) + y.tag.path.val

def Split (s : Scales) (t : Fin d → ℤ) (L c : ℝ) (y y' : AuxiliaryCharge d)
    (o o' : HelperObservation) : Prop :=
  y.probe = y'.probe → s.r y.probe < |(t y.base : ℝ) - t y'.base| → o.filling = o'.filling →
    c * Real.exp (2*L) * s.P y.probe ≤
      min |o.center - o'.center| (o.circumference - |o.center - o'.center|)

/-- All charges of run `n` hold, and their targets are separated. -/
def runEvent (s : Scales) (t : Fin d → ℤ) (L C c α : ℝ) (Y : Finset (AuxiliaryCharge d)) (n : ℕ) :
    Set HelperSample :=
  {x | ∀ y ∈ Y, runIndex s t x y = n →
    AuxiliaryTest (witness s t x) s L C c α y.base y.probe y.level y.tag ∧
    ∀ y' ∈ Y, runIndex s t x y' = n → Split s t L c y y' (reading s t x y) (reading s t x y')}

variable {s : Scales} {t : Fin d → ℤ} {L C c α : ℝ} {Y : Finset (AuxiliaryCharge d)}

lemma test_congr {o o' : WitnessObservation d} {y : AuxiliaryCharge d}
    (h : o.helper y.base y.probe y.tag = o'.helper y.base y.probe y.tag)
    (ht : AuxiliaryTest o s L C c α y.base y.probe y.level y.tag) :
    AuxiliaryTest o' s L C c α y.base y.probe y.level y.tag := by
  unfold AuxiliaryTest at ht ⊢
  rw [← h]; exact ht

lemma index_split {n u k : ℕ} (hk : k < 2*d) (h : u*(2*d)+k = n) :
    u = n/(2*d) ∧ k = n%(2*d) := by
  subst h
  rw [mul_comm u, Nat.mul_add_div (by omega), Nat.div_eq_of_lt hk, Nat.mul_add_mod,
    Nat.mod_eq_of_lt hk]
  exact ⟨rfl,rfl⟩

lemma reading_congr {x x' : HelperSample} {n : ℕ} (hp : x.main.1 = x'.main.1)
    (hw : x.main.word = x'.main.word)
    (he : ∀ i < n%(2*d), earlier x t (n/(2*d)) i = earlier x' t (n/(2*d)) i)
    (haug : helperAugmentedWord x t (n/(2*d)) (n%(2*d)) =
      helperAugmentedWord x' t (n/(2*d)) (n%(2*d))) {y : AuxiliaryCharge d}
    (hy : runIndex s t x y = n) :
    runIndex s t x' y = n ∧ reading s t x y = reading s t x' y := by
  have hc := child_congr (t := t) (r := s.r y.probe) (a := y.base) (g := y.tag) hp hw
  refine ⟨by unfold runIndex at hy ⊢; rw [← hc]; exact hy, ?_⟩
  unfold reading
  by_cases hk : y.tag.path.val < 2*d
  · obtain ⟨h1,h2⟩ := index_split hk hy
    rw [← h1, ← h2] at he haug
    exact tagged_congr hp hw he haug
  · have hno : ∀ z : HelperSample, taggedHelper z t (s.r y.probe) y.base y.tag = noHelper := by
      intro z
      rcases reads_or z t (s.r y.probe) y.base y.tag with h | ⟨_,_,_,h⟩
      · exact h
      · exact absurd h.path hk
    rw [hno, hno]

theorem runEvent_shared (w : Word) (p n : ℕ) :
    Shared (runEvent s t L C c α Y n) t w p (n/(2*d)) (n%(2*d)) := by
  have key : ∀ x x' : HelperSample, x.main.1 = x'.main.1 → x.main.word = x'.main.word →
      (∀ i < n%(2*d), earlier x t (n/(2*d)) i = earlier x' t (n/(2*d)) i) →
      helperAugmentedWord x t (n/(2*d)) (n%(2*d)) =
        helperAugmentedWord x' t (n/(2*d)) (n%(2*d)) →
      x ∈ runEvent s t L C c α Y n → x' ∈ runEvent s t L C c α Y n := by
    intro x x' hp hw he haug hx y hy hn
    obtain ⟨h1,h2⟩ := reading_congr (s := s) hp.symm hw.symm (fun i hi => (he i hi).symm)
      haug.symm hn
    obtain ⟨h3,h4⟩ := hx y hy h1
    refine ⟨test_congr (o := witness s t x) h2.symm h3, fun y' hy' hn' => ?_⟩
    obtain ⟨h1',h2'⟩ := reading_congr (s := s) hp.symm hw.symm (fun i hi => (he i hi).symm)
      haug.symm hn'
    rw [h2, h2']
    exact h4 y' hy' h1'
  intro x x' hx hx' hw hw' he haug
  exact ⟨key x x' (hx.trans hx'.symm) (hw.trans hw'.symm) he haug,
    key x' x (hx'.trans hx.symm) (hw'.trans hw.symm) (fun i hi => (he i hi).symm) haug.symm⟩

/-- Deterministic facts about the charges of one exact choice and about the scales. -/
structure Plan (s : Scales) (t : Fin d → ℤ) (L C c α M A : ℝ) (p₀ : ℕ)
    (Y : Finset (AuxiliaryCharge d)) : Prop where
  level : ∀ y ∈ Y, y.level ≤ s.J ∧ y.probe ≤ s.J
  probe : ∀ y ∈ Y, ∀ y' ∈ Y, y.level = y'.level → y.probe = y'.probe
  base : ∀ y ∈ Y, ∀ y' ∈ Y, y ≠ y' → y.level = y'.level →
    s.r y.probe < |(t y.base : ℝ) - t y'.base|
  near : ∀ y ∈ Y, A * s.P y.level < c * Real.exp (2*L) * s.P y.probe
  thin : ∀ y ∈ Y, C * s.P y.probe ≤ s.P (y.level+1)
  wide : ∀ i ≤ s.J, M * (C * s.P i) ≤ c * Real.exp (2*L) * s.P i
  offset : ∀ i ≤ s.J, 2 * (α * s.P i) < c * Real.exp (2*L) * s.P i
  size : ∀ i ≤ s.J, (p₀:ℝ) ≤ c * Real.exp (2*L) * s.P i
  anti : ∀ i i', i ≤ i' → i' ≤ s.J → s.P i' ≤ s.P i
  radius : ∀ j ≤ s.J, s.r (j+1) ≤ 2 * s.r j
  pos : ∀ j ≤ s.J, 0 ≤ s.P (j+1)
  posA : ∀ j ≤ s.J, 0 < A * s.P j

/-- What a reading says in terms of the run. -/
lemma run_data {x : HelperSample} {r : ℝ} {a : Fin d} {g : AuxiliaryTag d} {y : ℕ}
    {q : HelperRun} {pos : ℕ} (h : Reads x t r a g y q pos) :
    let o := taggedHelper x t r a g
    let P := helperPolygons x t (child x t r a g) g.path.val
    let J := x.trace.fillingAt (child x t r a g)
    o.placement.rightMargin = P.margin J y true ∧
    (dep o.placement 0 = (((pos + q.filling.1 - q.slot) % q.filling.1 : ℕ) : ℝ) ∧
      dep o.placement 1 = (((q.slot + q.filling.1 - pos) % q.filling.1 : ℕ) : ℝ)) ∧
    (∀ ε : ℝ, |o.placement.originOffset| ≤ ε →
      (((pos + q.filling.1 - q.slot) % q.filling.1 : ℕ) : ℝ) ≤ ε ∨
      (((q.slot + q.filling.1 - pos) % q.filling.1 : ℕ) : ℝ) ≤ ε) ∧
    o.center = y ∧ o.circumference = J.1 ∧ o.filling = child x t r a g := by
  intro o P J
  have ho : o = (mkCharge x t r a g y q pos).observation J := h.value
  rw [ho]
  refine ⟨rfl,⟨rfl,rfl⟩,?_,rfl,rfl,rfl⟩
  intro ε hε
  change |(((if (pos + q.filling.1 - q.slot) % q.filling.1 ≤
      (q.slot + q.filling.1 - pos) % q.filling.1
    then (((pos + q.filling.1 - q.slot) % q.filling.1 : ℕ) : ℤ)
    else -(((q.slot + q.filling.1 - pos) % q.filling.1 : ℕ) : ℤ) : ℤ)) : ℝ)| ≤ ε at hε
  split_ifs at hε
  · left; rwa [Int.cast_natCast, abs_of_nonneg (Nat.cast_nonneg _)] at hε
  · right
    rwa [Int.cast_neg, Int.cast_natCast, abs_neg, abs_of_nonneg (Nat.cast_nonneg _)] at hε

lemma test_margin {o : WitnessObservation d} {y : AuxiliaryCharge d}
    (h : AuxiliaryTest o s L C c α y.base y.probe y.level y.tag) :
    (o.helper y.base y.probe y.tag).placement.available = true ∧
    c * Real.exp (2*L) * s.P y.probe < (o.helper y.base y.probe y.tag).placement.rightMargin ∧
    (y.tag.kind = .obstruction → LongPlacement (o.helper y.base y.probe y.tag).placement
      (c * Real.exp (2*L) * s.P y.probe)) ∧
    (y.tag.kind = .origin →
      |(o.helper y.base y.probe y.tag).placement.originOffset| ≤ α * s.P y.probe) := by
  unfold AuxiliaryTest at h
  cases hk : y.tag.kind with
  | obstruction =>
    simp only [hk] at h
    exact ⟨h.1.1,h.1.2.2.2.2.1,fun _ => h.1,fun h' => by cases h'⟩
  | origin =>
    simp only [hk] at h
    exact ⟨h.1.1,h.1.2.2.2.2,fun h' => (by cases h'),fun _ => h.2.1⟩

lemma margin_le {P : PolygonState} {J F : S08.Filling} {y a : ℕ} {key : List ℕ}
    (hy : P.place y = some (key,a)) (hF : P.polygon key = some F) (b : Bool) :
    P.margin J y b ≤ F.1 := by
  rw [margin_eq, hy]
  simp only [hF, Option.map_some]
  exact (Nat.findGreatest_le _).trans (min_le_right _ _)

end CriticalFK.P587
