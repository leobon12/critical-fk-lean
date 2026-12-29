import CriticalFK.P484Area
import CriticalFK.P484Seam
import CriticalFK.P484Near

/-! P484: `S48.Start`, the coupling to depth 0. -/
noncomputable section
open Set Filter Topology MeasureTheory
open scoped ENNReal NNReal Classical
namespace CriticalFK.P484
open S48

variable {Ω : Type} [MeasurableSpace Ω]

/-- The samples which are near to every large disk without pinches and with nearly the right area. -/
def Fine (T : TreeSpace Ω) (ε : ℝ) (m : ℕ) : Set Ω :=
  {ω | ∀ D : S08.Filling, m ≤ D.1 → D.2 ∉ S09.pinchEvent D.1 (1 / ((m : ℝ) + 1)) →
    |fillingArea D - (T.disk ω).totalArea| < ε → Near T 0 ε (D, fun _ _ => 0) ω}

theorem fine_mono (T : TreeSpace Ω) (ε : ℝ) : Monotone (Fine T ε) := by
  intro m m' h ω hω D hD hp ha
  refine hω D (h.trans hD) (fun hp' => hp ?_) ha
  have h1 : (1 : ℝ) / ((m' : ℝ) + 1) ≤ 1 / ((m : ℝ) + 1) := by
    have : (m : ℝ) ≤ m' := by exact_mod_cast h
    gcongr
  exact (mul_le_mul_of_nonneg_right h1 (Nat.cast_nonneg _)).trans hp'

theorem null_fine (hn : NearMeasurable) {T : TreeSpace Ω} (hT : IsDiskTree T) {ε : ℝ} (hε : 0 < ε) (m : ℕ) :
    NullMeasurableSet (Fine T ε m) T.law := by
  refine null_all fun D => null_all fun _ => null_all fun _ => null_imp ?_ (hn Ω T hT 0 ε hε (D, fun _ _ => 0))
  exact measurableSet_lt (measurable_const.sub (measurable_area.comp hT.2.1)).abs measurable_const

theorem ae_fine (h1 : CapSphere) (h2 : UnpinchedFrame) {T : TreeSpace Ω} (hT : IsDiskTree T) {ε : ℝ} (hε : 0 < ε) :
    ∀ᵐ ω ∂T.law, ∃ m, ω ∈ Fine T ε m := by
  filter_upwards [hT.2.2.2.2.2.2.2] with ω hω
  obtain ⟨η, hη, K, hK⟩ := h2 _ hω.1 ε hε
  obtain ⟨n, hn⟩ := exists_nat_one_div_lt hη
  refine ⟨max 1 (max K n), fun D hD hp ha => ?_⟩
  have hD0 : 0 < D.1 := (le_max_left _ _).trans hD
  have hp' : D.2 ∉ S09.pinchEvent D.1 η := fun h => hp (by
    change η * D.1 ≤ (S09.maximalPinch D.2 : ℝ) at h
    refine le_trans (mul_le_mul_of_nonneg_right ?_ (Nat.cast_nonneg _)) h
    refine le_trans ?_ hn.le
    have : (n : ℝ) ≤ (max 1 (max K n) : ℕ) := by exact_mod_cast (le_max_right _ _).trans (le_max_right _ _)
    gcongr)
  obtain ⟨J, hJ⟩ := (h1 D hD0).1
  obtain ⟨F, rfl, hF⟩ := hK D (((le_max_left _ _).trans (le_max_right _ _)).trans hD) hp' J hJ
  exact near_zero h1 hω.1 hε (x := (D, fun _ _ => 0)) hD0 F (fun z hz => (side_iff F.place F.seam F.outer z).2 hz) hF ha

/-- **C0, start of the induction.** -/
theorem Start_of (h1 : CriticalFK.S48.CapSphere) (h2 : CriticalFK.S48.UnpinchedFrame) : CriticalFK.S48.Start := by
  intro Ω _ _ T hT ε hε
  have := hT.1
  have hn : NearMeasurable := NearMeasurable_of
  have hδ : 0 < ε / 3 := by positivity
  obtain ⟨m, hm⟩ : ∃ m, T.law (Fine T ε m)ᶜ ≤ ENNReal.ofReal (ε / 3) := by
    have h3 := tendsto_measure_iInter_atTop (μ := T.law) (s := fun m => (Fine T ε m)ᶜ)
      (fun m => (null_fine hn hT hε m).compl) (fun m m' h => compl_subset_compl.2 (fine_mono T ε h)) ⟨0, measure_ne_top _ _⟩
    have h4 : T.law (⋂ m, (Fine T ε m)ᶜ) = 0 := by
      refine measure_mono_null (fun ω hω => ?_) (ae_iff.1 (ae_fine h1 h2 hT hε))
      rintro ⟨m, hm⟩
      exact mem_iInter.1 hω m hm
    rw [h4] at h3
    exact (h3.eventually_le_const (ENNReal.ofReal_pos.2 hδ)).exists
  filter_upwards [couple_area hT hε hδ, pinch_small (η := 1 / ((m : ℝ) + 1)) (by positivity) hδ, eventually_ge_atTop m]
    with k ⟨Q, q1, q2, q3, q4⟩ hp hk
  refine ⟨Q, q1, q2, q3, ?_⟩
  let A : Set FDisk := {x | ¬ (x.1.1 = k ∧ x.1.2 ∉ S09.pinchEvent x.1.1 (1 / ((m : ℝ) + 1)))}
  have mA : MeasurableSet A := measurable_fst (MeasurableSet.of_discrete
    (s := {D : S08.Filling | ¬ (D.1 = k ∧ D.2 ∉ S09.pinchEvent D.1 (1 / ((m : ℝ) + 1)))}))
  have hsub : {z : FDisk × Ω | ¬ Near T 0 ε z.1 z.2} ⊆ (Prod.fst ⁻¹' A ∪ Prod.snd ⁻¹' (Fine T ε m)ᶜ) ∪
      {z | ε ≤ |finiteArea z.1 - (T.disk z.2).totalArea|} := by
    rintro ⟨x, ω⟩ hz
    by_contra h
    simp only [mem_union, not_or, mem_preimage, mem_compl_iff, not_not, mem_ofPred_eq, not_le, A] at h
    obtain ⟨⟨⟨h3, h4⟩, h5⟩, h6⟩ := h
    exact hz (h5 x.1 (hk.trans h3.ge) h4 h6)
  have e1 : Q (Prod.fst ⁻¹' A) ≤ ENNReal.ofReal (ε / 3) := by
    rw [← Measure.map_apply measurable_fst mA, q2]; exact hp
  have e2 : Q (Prod.snd ⁻¹' (Fine T ε m)ᶜ) ≤ ENNReal.ofReal (ε / 3) := by
    rw [← Measure.map_apply₀ measurable_snd.aemeasurable (by rw [q3]; exact (null_fine hn hT hε m).compl), q3]; exact hm
  calc Q {z | ¬ Near T 0 ε z.1 z.2} ≤ _ := measure_mono hsub
    _ ≤ (Q _ + Q _) + Q _ := (measure_union_le _ _).trans (by gcongr; exact measure_union_le _ _)
    _ ≤ (ENNReal.ofReal (ε / 3) + ENNReal.ofReal (ε / 3)) + ENNReal.ofReal (ε / 3) := by gcongr
    _ = ENNReal.ofReal ε := by
      rw [← ENNReal.ofReal_add hδ.le hδ.le, ← ENNReal.ofReal_add (by positivity) hδ.le]; congr 1; ring

end CriticalFK.P484
