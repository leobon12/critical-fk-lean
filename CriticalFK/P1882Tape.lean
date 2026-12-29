import CriticalFK.P1302Tape
import CriticalFK.P1716

/-! P1882: resampling with a code. The seeds at the keys `f (g x)` are fresh given a countable code `g x`, if the code does not
read them. And: the walk to a caller above a disk does not read the numbers inside of the disk (from `P1716`). -/
noncomputable section
open Set MeasureTheory
open scoped Classical ENNReal
namespace CriticalFK.P1882
open I01 S03 S48 P562 P656 P659 P843 P1664 P1716

/-- **Fresh numbers given a code.** -/
theorem tape_bound {Γ A : Type} [Countable Γ] [Countable A] {P : ℝ} [IsProbabilityMeasure (pairLaw P)] (g : PalmSample → Γ)
    (hg : ∀ γ, MeasurableSet (g ⁻¹' {γ})) (f : Γ → A → SeedKey) (S : Γ → Set (A → ℝ)) (E : Set PalmSample) {t : ℝ≥0∞}
    (blind : ∀ x ∈ E, ∀ u : Seeds, (∀ s ∉ range (f (g x)), u s = palmTape x s) → g (P1302.setTape x u) = g x)
    (h : ∀ x ∈ E, Function.Injective (f (g x)) ∧ MeasurableSet (S (g x)) ∧
      (Measure.infinitePi fun _ : A => seedLaw) (S (g x)) ≤ t) :
    pairLaw P {x | x ∈ E ∧ (fun a => palmTape x (f (g x) a)) ∈ S (g x)} ≤ t := by
  have h1 : ∀ γ, pairLaw P {x | x ∈ E ∩ g ⁻¹' {γ} ∧ (fun a => palmTape x (f γ a)) ∈ S γ} ≤ pairLaw P (g ⁻¹' {γ}) * t := by
    intro γ
    rcases (E ∩ g ⁻¹' {γ}).eq_empty_or_nonempty with h0 | ⟨x₀, hx₀, hγ⟩
    · simp [h0]
    obtain rfl : g x₀ = γ := hγ
    obtain ⟨a1, a2, a3⟩ := h x₀ hx₀
    refine (P1302.fresh (f (g x₀)) a1 P _ _ a2).trans (mul_le_mul' (measure_mono ?_) a3)
    rintro x ⟨u, ⟨hu, hc⟩, hs⟩
    have hc : g (P1302.setTape x u) = g x₀ := hc
    have h2 := blind _ hu (palmTape x) fun s hs' => (hs s (hc ▸ hs')).symm
    exact h2.trans hc
  calc _ ≤ pairLaw P (⋃ γ, {x | x ∈ E ∩ g ⁻¹' {γ} ∧ (fun a => palmTape x (f γ a)) ∈ S γ}) :=
        measure_mono fun x hx => mem_iUnion.2 ⟨g x, ⟨hx.1, rfl⟩, hx.2⟩
    _ ≤ ∑' γ, pairLaw P (g ⁻¹' {γ}) * t := (measure_iUnion_le _).trans (ENNReal.tsum_le_tsum h1)
    _ = pairLaw P (⋃ γ, g ⁻¹' {γ}) * t := by
        rw [ENNReal.tsum_mul_right, measure_iUnion (fun γ γ' hne => ?_) hg]
        exact disjoint_left.2 fun x h1 h2 => hne (h1.symm.trans h2)
    _ ≤ t := mul_le_of_le_one_left' prob_le_one

variable {k : ℕ} {y : ST1.Sample (ST4.size k)} {w u : Seeds} {D : EmbeddedDisk (ST1.representative y.1)}

/-- The walk to a caller above `D` is the same in both tapes. -/
theorem walk_same (hs : Safe y D w u) (fs : List Rule) : ∀ {c c' d : FanCaller (ST1.representative y.1)}, Twin y w u c c' →
    Located c.disk → Function.Injective c.disk.dart → walk (k := k) (y,w) c fs = some d → Below D d.disk →
      ∃ d', walk (k := k) (y,u) c' fs = some d' ∧ Twin y w u d d' := by
  induction fs with
  | nil => intro c c' d h _ _ hd _; cases hd; exact ⟨c', rfl, h⟩
  | cons f fs ih =>
    intro c c' d h hc hi hd hD
    unfold walk at hd
    obtain ⟨i, hf, hd⟩ := Option.bind_eq_some_iff.1 hd
    obtain ⟨e, he, hd⟩ := Option.bind_eq_some_iff.1 hd
    have hm := List.mem_of_getElem? he
    have h1 := detached_located (x := (y,w)) hc hm
    have h2 : Function.Injective (detachedCaller (k := k) (y,w) c e).disk.dart := by
      rw [P505.detachedCaller_disk]; exact (P505.callerTrace_injective (k := k) (y,w) c hm).1
    have hb := (found_below .whole fs h1 h2 (D := d.disk) (by unfold found; rw [hd]; rfl)).2
    rw [P505.detachedCaller_disk] at hb
    have hp := (h.step hm).1
    obtain ⟨t, h3, h4⟩ := id hp
    obtain ⟨rfl, ht⟩ := h.same hs ⟨t, h3, Below.avoids hD (Below.avoids hb h4)⟩
    have htr := trace_kid hs hc ht hm (hD.trans hb)
    obtain ⟨d', h5, h6⟩ := ih (Twin.detached (w := w) (u := u) hp) h1 h2 hd hD
    refine ⟨d', ?_, h6⟩
    unfold walk
    simp only [callerSteps, htr]
    rw [show f ((callerTrace (k := k) (y,w) c').map (·.step)) = some i from hf, Option.bind_some, he, Option.bind_some]
    exact h5

theorem Safe.self : Safe y D w w := ⟨fun _ _ => rfl, fun _ _ => ⟨rfl, fun _ => rfl⟩⟩

/-- What a walk from a new caller ends at. -/
theorem walk_twin {E b} {fs : List Rule} {d} (hc : Located E) (hi : Function.Injective E.dart)
    (h : walk (k := k) (y,w) (freshCaller (k := k) (y,w) E b) fs = some d) : Twin y w w d d := by
  obtain ⟨d', h1, h2⟩ := walk_same (D := d.disk) (Safe.self (w := w)) fs (.inr ⟨E, b, rfl, rfl⟩) hc hi h subset_rfl
  rw [h] at h1; cases h1; exact h2

/-- A caller above `D` whose list has a slot outside of `D` is the same in both tapes, with its list. -/
theorem walk_pool (hs : Safe y D w u) {E b} {fs : List Rule} {d} (hc : Located E) (hi : Function.Injective E.dart)
    (h : walk (k := k) (y,w) (freshCaller (k := k) (y,w) E b) fs = some d) (hD : Below D d.disk)
    (hp : ∃ s ∈ d.poolKey.drop 2, Avoids D s) :
    walk (k := k) (y,u) (freshCaller (k := k) (y,u) E b) fs = some d ∧ ∀ j, targetSeed w d.poolKey j = targetSeed u d.poolKey j := by
  obtain ⟨d', h1, h2⟩ := walk_same hs fs (.inr ⟨E, b, rfl, rfl⟩) hc hi h hD
  obtain ⟨rfl, -⟩ := h2.same hs hp
  exact ⟨h1, (hs.pool _ hp).2⟩

end CriticalFK.P1882
