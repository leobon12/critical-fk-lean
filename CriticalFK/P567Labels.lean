import CriticalFK.I01StatementsActual9
import CriticalFK.I01StatementsOrdinaryShortcuts
import Mathlib.Data.Int.Interval

/-! The label-density part of the shell construction. A fixed offset can
discard only finitely many labels. Thus the fraction can be fixed before
choosing that offset, and in particular before the failure tolerance. -/
noncomputable section
open Set MeasureTheory Filter Topology IGBlueprint
open scoped Classical ENNReal NNReal

namespace CriticalFK.P567

/-- Translating a half-dense set by a fixed nonnegative offset leaves a
quarter-dense set in the same interval, once the interval is long enough. -/
theorem shifted_goodLabels (N m : ℕ) (H : Finset ℤ)
    (hH : ∀ j ∈ H, (N : ℤ) ≤ j ∧ j ≤ 2 * N)
    (hd : (1 / 2 : ℝ) * ((N : ℝ) + 1) ≤ H.card)
    (hN : 4 * m ≤ N) :
    ∃ G : Finset ℤ, S15.GoodLabels (1 / 4) N G ∧
      ∀ i ∈ G, i + (m : ℤ) ∈ H := by
  let J := Finset.Ico (N : ℤ) ((N : ℤ) + m)
  let T := H \ J
  let G := T.image (fun j => j - (m : ℤ))
  have hJ : J.card = m := by simp [J, Int.card_Ico]
  have hG : G.card = T.card :=
    Finset.card_image_of_injective T (fun _ _ h => sub_left_injective h)
  have hcard : H.card ≤ T.card + m := by
    simpa only [T, hJ] using (Finset.card_le_card_sdiff_add_card (s := H) (t := J))
  refine ⟨G, ⟨?_, ?_⟩, ?_⟩
  · intro i hi
    obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hi
    obtain ⟨hjH, hjJ⟩ := Finset.mem_sdiff.mp hj
    obtain ⟨hjlo, hjhi⟩ := hH j hjH
    have hjm : (N : ℤ) + m ≤ j := by
      by_contra hn
      exact hjJ (Finset.mem_Ico.mpr ⟨hjlo, lt_of_not_ge hn⟩)
    constructor <;> omega
  · rw [hG]
    have hc : (H.card : ℝ) ≤ (T.card : ℝ) + m := by exact_mod_cast hcard
    have hn : 4 * (m : ℝ) ≤ N := by exact_mod_cast hN
    linarith
  · intro i hi
    obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hi
    simpa only [sub_add_cancel] using (Finset.mem_sdiff.mp hj).1

/-- The same quarter works for every subsequently chosen fixed offset. -/
theorem eventually_shifted_goodLabels (P : ℤ → Prop)
    (hP : ∀ᶠ N : ℕ in atTop,
      (1 / 2 : ℝ) * ((N : ℝ) + 1) ≤
        ((Finset.Icc (N : ℤ) (2 * N)).filter P).card) :
    ∀ m : ℕ, ∀ᶠ N : ℕ in atTop, ∃ G : Finset ℤ,
      S15.GoodLabels (1 / 4) N G ∧ ∀ i ∈ G, P (i + (m : ℤ)) := by
  intro m
  filter_upwards [hP, eventually_ge_atTop (4 * m)] with N hN hm
  obtain ⟨G, hG, hGP⟩ := shifted_goodLabels N m
    ((Finset.Icc (N : ℤ) (2 * N)).filter P)
    (fun _ hj => Finset.mem_Icc.mp (Finset.mem_filter.mp hj).1) hN hm
  exact ⟨G, hG, fun i hi => (Finset.mem_filter.mp (hGP i hi)).2⟩

/-- In an actual gap experiment there is a single positive shortcut
probability and a fraction `1/4` of usable labels for every fixed offset.
No offset or failure tolerance enters the choices of `c₁`, `d`, `δ`, `p`. -/
theorem shortcut_labels_of (h : I01.L9_5_density_actual) :
    I01.ForGapExtractions (fun _ _ _ x ξ D =>
      ∃ (c₁ : ℝ≥0) (d δ p : ℝ),
        (x.comparison ξ D).c 0 < c₁ ∧ (c₁ : ℝ≥0∞) < (x.comparison ξ D).C 0 ∧
        0 < d ∧ 0 < δ ∧
        d + δ < (I01.shellGeometry.outer - I01.shellGeometry.inner) / 100 ∧
        0 < p ∧ p < 1 ∧
        ∀ m : ℕ, ∀ᶠ N : ℕ in atTop, ∃ G : Finset ℤ,
          S15.GoodLabels (1 / 4) N G ∧ ∀ i ∈ G,
            ENNReal.ofReal p ≤ x.law (I01.ordinaryShortcutEvent x ξ D d δ c₁ (i + m))) := by
  classical
  intro ξ D hD Ω _ _ x hu _ hC hcC
  have hCtop : (x.val.comparison ξ D).C 0 ≠ ∞ := ne_of_lt hC
  have hctop : (x.val.comparison ξ D).c 0 ≠ ∞ := ne_of_lt (hcC.trans hC)
  let c := ((x.val.comparison ξ D).c 0).toNNReal
  let C := ((x.val.comparison ξ D).C 0).toNNReal
  have hc : (c : ℝ≥0∞) = (x.val.comparison ξ D).c 0 := ENNReal.coe_toNNReal hctop
  have hC' : (C : ℝ≥0∞) = (x.val.comparison ξ D).C 0 := ENNReal.coe_toNNReal hCtop
  have hcC' : c < C := by
    apply ENNReal.coe_lt_coe.mp
    rwa [hc, hC']
  obtain ⟨c₁, hc₁, hc₁'⟩ := exists_between hcC'
  obtain ⟨d, δ, p, hd, hδ, hsize, hp, hp', hden⟩ :=
    h ξ D hD Ω x hu c C c₁
      ((I01.ordinary_lowerOptimum x.val ξ D).symm.trans hc.symm)
      ((I01.ordinary_upperOptimum x.val ξ D).symm.trans hC'.symm) hc₁ hc₁'
  refine ⟨c₁, d, δ, p, ?_, ?_, hd, hδ, hsize, hp, hp', ?_⟩
  · rw [← hc]
    exact ENNReal.coe_lt_coe.mpr hc₁
  · rw [← hC']
    exact ENNReal.coe_lt_coe.mpr hc₁'
  · apply eventually_shifted_goodLabels (fun i =>
      ENNReal.ofReal p ≤ x.val.law (I01.ordinaryShortcutEvent x.val ξ D d δ c₁ i))
    filter_upwards [hden] with N hN
    unfold S17.ShortcutDensity at hN
    apply hN.trans
    apply Nat.cast_le.mpr
    apply Finset.card_le_card
    intro i hi
    obtain ⟨hiI, hprob⟩ := Finset.mem_filter.mp hi
    refine (@Finset.mem_filter ℤ (fun j =>
      ENNReal.ofReal p ≤ x.val.law (I01.ordinaryShortcutEvent x.val ξ D d δ c₁ j))
      (fun _ => Classical.propDecidable _) (Finset.Icc (N : ℤ) (2 * N)) i).mpr ⟨hiI, ?_⟩
    simpa only [I01.ordinaryShortcutEvent, I01.prototypeShell,
      mul_one, add_zero] using hprob

end CriticalFK.P567
