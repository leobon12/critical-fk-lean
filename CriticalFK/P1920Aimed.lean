import CriticalFK.P1920Mass
import CriticalFK.P1715

/-! P1920: almost surely every seed lies strictly between 0 and 1 and every caller with an allowed target finds one. (On the
other maps a disk which is kept whole may have no target although another tape has one; a class of such maps is null.) -/
noncomputable section
open Set MeasureTheory
open scoped Classical ENNReal
namespace CriticalFK.P1920
open I01 S03 S48 P659
open P1302 (callers)

variable {c : FiniteChartCode} {P : ℝ} {x : PalmSample}

/-- Every caller of the chart with an allowed target has one in its list. -/
def Aimed (c : FiniteChartCode) (x : PalmSample) : Prop :=
  ∀ a ∈ callers c, ∀ d, mosaicCaller x a = some d → (∃ t ∈ d.eligible, t ≠ d.active) → (targetPoolIndex x a).isSome

theorem eligible_rim : ∀ (n : ℕ) (a : S12.Address), a.length = n → ∀ {d}, mosaicCaller x a = some d →
    ∀ t ∈ d.eligible, t ∈ d.originalRim := by
  have hfr : ∀ (D : EmbeddedDisk (ST1.representative x.2.1.1.1)) b, ∀ t ∈ (freshCaller x.2.1 D b).eligible,
      t ∈ (freshCaller x.2.1 D b).originalRim := fun D b t ht => by simpa [freshCaller] using ht
  intro n
  induction n with
  | zero =>
    intro a ha d hd
    obtain rfl := List.eq_nil_of_length_eq_zero ha
    obtain ⟨pair, -, h⟩ := Option.bind_eq_some_iff.mp hd
    rw [← Option.some.inj h]; exact hfr _ _
  | succ n ih =>
    intro a ha d hd
    rcases P1311.address_cases a with rfl | rfl | ⟨b, s, rfl⟩
    · simp at ha
    · obtain ⟨pair, -, h⟩ := Option.bind_eq_some_iff.mp hd
      rw [← Option.some.inj h]; exact hfr _ _
    · obtain ⟨d', l, e, h1, -, -, h2⟩ := P1596.child_exists hd
      rw [P873.child_length] at ha
      rcases P1595.detached_cases (x := x.2.1) d' e with ⟨v, h⟩ | h
      · rw [h2, h]; exact hfr _ _
      · rw [h2, h]
        exact fun t ht => ih b (by omega) h1 t (List.mem_filter.1 ht).1

theorem aimed_of (h : P657.DenseSeeds x.2.1.2) : Aimed c x := by
  rintro a - d hd ⟨t, ht, hne⟩
  obtain ⟨i, hi⟩ := List.mem_iff_getElem?.1 (eligible_rim _ a rfl hd t ht)
  have hl := (List.getElem?_eq_some_iff.1 hi).1
  obtain ⟨j, hj⟩ := (h d.poolKey d.originalRim.length ⟨i, hl⟩).nonempty
  have hj : cyclicSlot d.originalRim.length (targetSeed x.2.1.2 d.poolKey j) = some ⟨i, hl⟩ := hj
  have hex : ∃ j, ∃ t, d.targetAt x.2.1 j = some t ∧ t ∈ d.eligible ∧ t ≠ d.active :=
    ⟨j, t, by unfold FanCaller.targetAt; rw [hj]; exact hi, ht, hne⟩
  unfold targetPoolIndex
  rw [hd]
  dsimp only
  rw [dite_eq_left hex]; rfl

theorem open_ae : ∀ᵐ u ∂seedsLaw, ∀ q, 0 < u q ∧ u q < 1 := by
  have := P659.seed_probability
  refine ae_all_iff.2 fun q => ?_
  have h : ∀ᵐ r ∂seedLaw, 0 < r ∧ r < 1 := by
    have h0 : ∀ᵐ r ∂seedLaw, r ≠ (0 : ℝ) := ae_restrict_of_ae (Measure.ae_ne volume 0)
    filter_upwards [ae_restrict_mem measurableSet_Ico, h0] with r h1 h2 using ⟨lt_of_le_of_ne h1.1 h2.symm, h1.2⟩
  rw [← Measure.infinitePi_map_eval (fun _ : SeedKey => seedLaw) q] at h
  exact ae_of_ae_map (measurable_pi_apply q).aemeasurable h

/-- The good samples. -/
theorem good_ae (c : FiniteChartCode) (hP : 0 < P) :
    ∀ᵐ x ∂pairLaw P, x.2.2.2 = false ∧ Aimed c x ∧ ∀ q, 0 < x.2.1.2 q ∧ x.2.1.2 q < 1 := by
  have p1 : IsProbabilityMeasure seedsLaw := seeds_probability
  have p2 : IsProbabilityMeasure (mixedCode P) := mixedCode_probability P505.ring_law hP
  have hm : Measurable fun x : PalmSample => x.2.1.2 := by
    refine measurable_pi_iff.mpr fun q => ?_
    exact readSeed_measurable (fun _ _ _ => q)
  have h := pairLaw_independent P505.ring_law hP (fun x : PalmSample => x.2.1.2) hm seedsLaw (fun k y t => Measure.map_id)
  have h1 : ∀ᵐ z ∂(pairLaw P).map (fun x : PalmSample => (readCode x, x.2.1.2)), ∀ q, 0 < z.2 q ∧ z.2 q < 1 := by
    rw [h]
    exact Measure.quasiMeasurePreserving_snd.ae open_ae
  filter_upwards [P1596.bit_ae P, P1715.dense_pair hP, ae_of_ae_map (readCode_measurable.prodMk hm).aemeasurable h1] with
    x h2 h3 h4 using ⟨h2, aimed_of h3, h4⟩

end CriticalFK.P1920
