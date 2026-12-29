import CriticalFK.P31SimpleTimes
import CriticalFK.P31HalfAtoms
import CriticalFK.P31TailGood

noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal

namespace CriticalFK.P31

lemma positiveAtoms_singleton (ν : Measure JumpSpace) (t : ℝ≥0) {ε : ℝ} (hε : 0 ≤ ε) :
    positiveAtoms ν ({t} ×ˢ Ioi ε) = ν ({t} ×ˢ Ioi ε) := by
  rw [positiveAtoms, Measure.restrict_apply ((measurableSet_singleton t).prod measurableSet_Ioi)]
  congr 1
  ext z
  simp only [mem_inter_iff, mem_prod, mem_singleton_iff, mem_Ioi, mem_univ, true_and]
  exact ⟨fun h => h.1, fun h => ⟨h, lt_of_le_of_lt hε h.2⟩⟩

lemma negativeAtoms_singleton (ν : Measure JumpSpace) (t : ℝ≥0) {ε : ℝ} (hε : 0 ≤ ε) :
    negativeAtoms ν ({t} ×ˢ Ioi ε) = ν ({t} ×ˢ Iio (-ε)) := by
  rw [negativeAtoms, Measure.map_apply (by fun_prop)
    ((measurableSet_singleton t).prod measurableSet_Ioi),
    Measure.restrict_apply ((by fun_prop : Measurable fun z : JumpSpace => (z.1, -z.2))
      ((measurableSet_singleton t).prod measurableSet_Ioi))]
  congr 1
  ext z
  simp only [mem_inter_iff, mem_preimage, mem_prod, mem_singleton_iff, mem_Ioi, mem_Iio,
    mem_univ, true_and]
  constructor
  · rintro ⟨⟨ht, hx⟩, -⟩
    exact ⟨ht, by linarith⟩
  · rintro ⟨ht, hx⟩
    exact ⟨⟨ht, by linarith⟩, by linarith⟩

lemma disjoint_half_jumps_of_simple {ν : Measure JumpSpace} {f g : ℝ≥0 → ℝ}
    (hp : positiveAtoms ν = MoT.Lev.markMeasure (MoT.Lev.jumps f) (MoT.Lev.jump f))
    (hn : negativeAtoms ν = MoT.Lev.markMeasure (MoT.Lev.jumps g) (MoT.Lev.jump g))
    (hs : ∀ n : ℕ, ∀ t : ℝ≥0, ν ({t} ×ˢ {x : ℝ | cutoff n < |x|}) ≤ 1) :
    Disjoint (MoT.Lev.jumps f) (MoT.Lev.jumps g) := by
  apply disjoint_left.mpr
  intro t ht hg
  have ht' : 0 < MoT.Lev.jump f t := ht
  have hg' : 0 < MoT.Lev.jump g t := hg
  obtain ⟨n, hncut⟩ := (cutoff_tendsto.eventually
    (eventually_lt_nhds (lt_min ht' hg'))).exists
  have hpos : ν ({t} ×ˢ Ioi (cutoff n)) = 1 := by
    rw [← positiveAtoms_singleton ν t (cutoff_pos n).le, hp,
      MoT.POIA.markMeasure_singleton ht measurableSet_Ioi,
      indicator_of_mem (show MoT.Lev.jump f t ∈ Ioi (cutoff n) from hncut.trans_le (min_le_left _ _))]
    rfl
  have hneg : ν ({t} ×ˢ Iio (-cutoff n)) = 1 := by
    rw [← negativeAtoms_singleton ν t (cutoff_pos n).le, hn,
      MoT.POIA.markMeasure_singleton hg measurableSet_Ioi,
      indicator_of_mem (show MoT.Lev.jump g t ∈ Ioi (cutoff n) from hncut.trans_le (min_le_right _ _))]
    rfl
  have he : ({t} ×ˢ {x : ℝ | cutoff n < |x|}) =
      ({t} ×ˢ Ioi (cutoff n)) ∪ ({t} ×ˢ Iio (-cutoff n)) := by
    ext z
    simp only [mem_prod, mem_setOf_eq, mem_union, mem_Ioi, mem_Iio, lt_abs, lt_neg]
    tauto
  have hd : Disjoint (Ioi (cutoff n)) (Iio (-cutoff n)) := by
    apply disjoint_left.mpr
    intro x hx hy
    have hc := cutoff_pos n
    simp only [mem_Ioi, mem_Iio] at hx hy
    linarith
  have hb := hs n t
  rw [he, measure_union (hd.set_prod_right _ _)
    ((measurableSet_singleton t).prod measurableSet_Iio), hpos, hneg] at hb
  norm_num at hb

theorem signed_half_atoms {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {N : Ω → Measure JumpSpace} {c : ℝ} (hc : 0 < c) (r : Index) (skew : Bool)
    (hN : MoT.Lev.IsPoisson N (intensity c r skew) P) (hm : Measurable N) :
    ∀ᵐ ω ∂P,
      let f := halfLimit (halfMeasure (c * positiveWeight skew r) r) (positiveAtoms (N ω))
      let g := halfLimit (halfMeasure c r) (negativeAtoms (N ω))
      (∀ t, 0 ≤ MoT.Lev.jump f t) ∧ (∀ t, 0 ≤ MoT.Lev.jump g t) ∧
      positiveAtoms (N ω) = MoT.Lev.markMeasure (MoT.Lev.jumps f) (MoT.Lev.jump f) ∧
      negativeAtoms (N ω) = MoT.Lev.markMeasure (MoT.Lev.jumps g) (MoT.Lev.jump g) ∧
      Disjoint (MoT.Lev.jumps f) (MoT.Lev.jumps g) := by
  have hr : 0 < (r : ℝ) := lt_of_lt_of_le zero_lt_one r.property.1
  have hr2 : (r : ℝ) < 2 := lt_of_le_of_lt r.property.2 (by norm_num)
  have hp := half_atoms (positiveAtoms_poisson hN) (measurable_positiveAtoms.comp hm)
    (mul_pos hc (positiveWeight_pos skew r)) hr hr2
  have hn := half_atoms (negativeAtoms_poisson hN) (measurable_negativeAtoms.comp hm) hc hr hr2
  filter_upwards [hp, hn, signed_tail_simple hc r skew hN] with ω hp hn hs
  exact ⟨hp.1, hn.1, hp.2, hn.2, disjoint_half_jumps_of_simple hp.2 hn.2 hs⟩

end CriticalFK.P31
