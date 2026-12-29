import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.Nat.Find

noncomputable section
open Set
namespace CriticalFK.P05

/-- Locate the first failing time block. All preceding times obey the barrier. -/
lemma first_crossing_block {X : Type*} (F : ℝ → X → ℝ) (K : Set X)
    {d M b : ℝ} (hd : 0 < d) (hb : M ≤ b)
    (hinit : ∀ t ∈ Icc (0 : ℝ) (3 * d), ∀ x ∈ K, F t x ≤ M)
    (hbad : ∃ t ≥ (0 : ℝ), ∃ x ∈ K, 2 * t + b < F t x) :
    ∃ n : ℕ, ∃ t ∈ Icc (((n : ℝ) + 3) * d) (((n : ℝ) + 4) * d),
      ∃ x ∈ K, 2 * t + b < F t x ∧
      ∀ u ∈ Icc (0 : ℝ) (((n : ℝ) + 1) * d), ∀ y ∈ K,
        F u y ≤ 2 * u + b := by
  classical
  let A : ℕ → Prop := fun n => ∃ t ∈ Icc (0 : ℝ) (((n : ℝ) + 4) * d),
    ∃ x ∈ K, 2 * t + b < F t x
  have hex : ∃ n, A n := by
    obtain ⟨t, ht, x, hx, htx⟩ := hbad
    obtain ⟨n, hn⟩ := exists_nat_gt (t / d)
    refine ⟨n, t, ⟨ht, ?_⟩, x, hx, htx⟩
    have := (div_lt_iff₀ hd).1 hn
    nlinarith
  let n := Nat.find hex
  have hpast : ∀ u ∈ Icc (0 : ℝ) (((n : ℝ) + 3) * d), ∀ y ∈ K,
      F u y ≤ 2 * u + b := by
    intro u hu y hy
    by_cases hn : n = 0
    · have hu' : u ≤ 3 * d := by simpa [hn] using hu.2
      have := hinit u ⟨hu.1, hu'⟩ y hy
      linarith [hu.1]
    · by_contra! hfail
      have hm : n - 1 < Nat.find hex := Nat.sub_lt (Nat.pos_of_ne_zero hn) (by decide)
      apply Nat.find_min hex hm
      refine ⟨u, ⟨hu.1, ?_⟩, y, hy, hfail⟩
      have hn1 : 1 ≤ n := Nat.one_le_iff_ne_zero.2 hn
      rw [Nat.cast_sub hn1, Nat.cast_one]
      nlinarith [hu.2]
  obtain ⟨t, ht, x, hx, htx⟩ := Nat.find_spec hex
  have htlow : ((n : ℝ) + 3) * d ≤ t := by
    by_contra! hlt
    have := hpast t ⟨ht.1, hlt.le⟩ x hx
    linarith
  refine ⟨n, t, ⟨htlow, ht.2⟩, x, hx, htx, ?_⟩
  intro u hu y hy
  exact hpast u ⟨hu.1, by nlinarith [hu.2]⟩ y hy

end CriticalFK.P05
