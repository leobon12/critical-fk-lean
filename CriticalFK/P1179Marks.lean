import CriticalFK.P1179Observations
import CriticalFK.P661Times

/-! P1179: neutral marks avoid any fixed countable set. This is proved on the
mark sample space, so it does not require measurability of a path-valued readout. -/
noncomputable section
open Set Filter Topology MeasureTheory
open scoped Classical ENNReal NNReal
namespace CriticalFK.P1179
open S48 I01

/-- The neutral seed coordinates lie strictly inside the unit interval. -/
theorem neutral_interior : ∀ᵐ m ∂mosaicMarkLaw,
    ∀ k, m.1 (4, [], k) ∈ Ioo (0 : ℝ) 1 := by
  have hu : ∀ᵐ u ∂seedLaw, u ∈ Ioo (0 : ℝ) 1 := by
    rw [seedLaw, ← restrict_Ioo_eq_restrict_Ico]
    exact ae_restrict_mem measurableSet_Ioo
  apply ae_all_iff.mpr
  intro k
  have hs : ∀ᵐ u ∂seedsLaw, u (4, [], k) ∈ Ioo (0 : ℝ) 1 :=
    (measurePreserving_eval_infinitePi (fun _ : SeedKey => seedLaw)
      (4, [], k)).quasiMeasurePreserving.ae hu
  exact Measure.quasiMeasurePreserving_fst.ae hs

/-- A nondegenerate rational band sends the uniform seed to a diffuse mark. -/
theorem mark_avoids {S : Set ℝ} (hS : S.Countable) (lo hi : ℚ) (k : ℕ)
    (hlt : lo < hi) :
    ∀ᵐ m ∂mosaicMarkLaw, mosaicTime m (.mark lo hi k) ∉ S := by
  have hne : (hi : ℝ) - lo ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast hlt.ne')
  have hc : ((fun u : ℝ => lo + ((hi : ℝ) - lo) * u) ⁻¹' S).Countable :=
    hS.preimage fun x y h => mul_left_cancel₀ hne (add_left_cancel h)
  have hu : ∀ᵐ u ∂seedLaw, (lo : ℝ) + ((hi : ℝ) - lo) * u ∉ S :=
    ae_restrict_of_ae (hc.ae_notMem volume)
  have hs : ∀ᵐ u ∂seedsLaw,
      (lo : ℝ) + ((hi : ℝ) - lo) * u (4, [], k) ∉ S :=
    (measurePreserving_eval_infinitePi (fun _ : SeedKey => seedLaw)
      (4, [], k)).quasiMeasurePreserving.ae hu
  exact Measure.quasiMeasurePreserving_fst.ae hs

/-- Simultaneously for every rational band and neutral coordinate. The set
`S` is fixed before the mark is sampled; it may depend on the fixed limit fan. -/
theorem marks_avoid_countable {S : Set ℝ} (hS : S.Countable) :
    ∀ᵐ m ∂mosaicMarkLaw, ∀ (lo hi : ℚ) (k : ℕ), lo < hi →
      (lo : ℝ) < mosaicTime m (.mark lo hi k) ∧
      mosaicTime m (.mark lo hi k) < (hi : ℝ) ∧
      mosaicTime m (.mark lo hi k) ∉ S := by
  have ha : ∀ (lo hi : ℚ) (k : ℕ), ∀ᵐ m ∂mosaicMarkLaw,
      lo < hi → mosaicTime m (.mark lo hi k) ∉ S := by
    intro lo hi k
    by_cases hh : lo < hi
    · exact (mark_avoids hS lo hi k hh).mono fun _ h _ => h
    · exact Eventually.of_forall fun _ h => (hh h).elim
  filter_upwards [neutral_interior,
    ae_all_iff.mpr fun lo => ae_all_iff.mpr fun hi => ae_all_iff.mpr (ha lo hi)]
    with m hm ha lo hi k hh
  have hh' : (lo : ℝ) < hi := by exact_mod_cast hh
  have hm' := hm k
  refine ⟨?_, ?_, ha lo hi k hh⟩
  · exact lt_add_of_pos_right _ (mul_pos (sub_pos.mpr hh') hm'.1)
  · have hmul := mul_lt_mul_of_pos_left hm'.2 (sub_pos.mpr hh')
    dsimp [mosaicTime]
    linarith

/-- The rescaled jump times and lifetimes of all nodes on both sides form a
countable exceptional set, for any fixed fan and common perimeter. -/
def exceptionalTimes {Ω Z : Type} [MeasurableSpace Ω] [MeasurableSpace Z]
    {T : TreeSpace Ω} (Φ : FanSpace T Z) (q : ℝ × (Bool → Z)) : Set ℝ :=
  {0} ∪
    (⋃ (side : Bool) (a : List ℕ),
      {q.1 * Φ.size (q.2 side) a * (Φ.path (q.2 side) a).1.toReal} ∪
        range (fun n => q.1 * Φ.size (q.2 side) a *
          P661.jumpTime (Φ.path (q.2 side) a) n))

theorem exceptionalTimes_countable {Ω Z : Type} [MeasurableSpace Ω]
    [MeasurableSpace Z] {T : TreeSpace Ω} (Φ : FanSpace T Z)
    (q : ℝ × (Bool → Z)) : (exceptionalTimes Φ q).Countable := by
  exact (countable_singleton _).union (countable_iUnion fun side =>
    countable_iUnion fun a => (countable_singleton _).union (countable_range _))

theorem marks_avoid_nodes {Ω Z : Type} [MeasurableSpace Ω] [MeasurableSpace Z]
    {T : TreeSpace Ω} (Φ : FanSpace T Z) (q : ℝ × (Bool → Z)) :
    ∀ᵐ m ∂mosaicMarkLaw, ∀ (lo hi : ℚ) (k : ℕ), lo < hi →
      (lo : ℝ) < mosaicTime m (.mark lo hi k) ∧
      mosaicTime m (.mark lo hi k) < (hi : ℝ) ∧
      mosaicTime m (.mark lo hi k) ∉ exceptionalTimes Φ q :=
  marks_avoid_countable (exceptionalTimes_countable Φ q)

end CriticalFK.P1179
#print axioms CriticalFK.P1179.marks_avoid_nodes
