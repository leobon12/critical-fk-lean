import CriticalFK.P127Length
import CriticalFK.S06DefsGeometry
import Mathlib.MeasureTheory.Constructions.BorelSpace.Order

/-! P127: for an interior metric the infimum over the macroscopic paths is an infimum over a fixed countable
set of pairs, so it is a Borel function of the metric. -/
noncomputable section
open MeasureTheory Set Filter Topology
open scoped ENNReal Classical
namespace CriticalFK.P127
open CriticalFK.S06

def far (U : Set ℂ) (ε : ℝ) : Set (ℂ × ℂ) := {a | a.1 ∈ U ∧ a.2 ∈ U ∧ ε ≤ dist a.1 a.2}

theorem exists_dense (U : Set ℂ) (ε : ℝ) : ∃ s ⊆ far U ε, s.Countable ∧ far U ε ⊆ closure s :=
  (TopologicalSpace.IsSeparable.of_separableSpace (far U ε)).exists_countable_dense_subset

def farQ (U : Set ℂ) (ε : ℝ) : Set (ℂ × ℂ) := (exists_dense U ε).choose
theorem farQ_sub (U : Set ℂ) (ε : ℝ) : farQ U ε ⊆ far U ε := (exists_dense U ε).choose_spec.1
theorem farQ_count (U : Set ℂ) (ε : ℝ) : (farQ U ε).Countable := (exists_dense U ε).choose_spec.2.1
theorem farQ_dense (U : Set ℂ) (ε : ℝ) : far U ε ⊆ closure (farQ U ε) := (exists_dense U ε).choose_spec.2.2

/-- The infimum over the countable set. -/
def lowQ (U : Set ℂ) (ε : ℝ) (D : ℂ → ℂ → ℝ≥0∞) : ℝ≥0∞ := ⨅ a ∈ farQ U ε, D a.1 a.2

theorem measurable_lowQ (U : Set ℂ) (ε : ℝ) : Measurable (lowQ U ε) :=
  Measurable.biInf _ (farQ_count U ε) fun a _ => (measurable_pi_apply a.2).comp (measurable_pi_apply a.1)

theorem lowerCost_eq_lowQ {U : Set ℂ} {D : ℂ → ℂ → ℝ≥0∞} (hD : InteriorMetric U D) {ε : ℝ} (hε : 0 < ε) :
    lowerCost U D ε = lowQ U ε D := by
  refine le_antisymm (le_iInf₂ fun a ha => ?_) (le_iInf₂ fun p hp => ?_)
  · obtain ⟨h1, h2, h3⟩ := farQ_sub U ε ha
    rw [hD.2.2.2.2.2.2 _ h1 _ h2]
    refine le_iInf fun p => le_iInf₂ fun hp0 hp1 => iInf₂_le p ?_
    refine le_trans ?_ (Metric.edist_le_ediam_of_mem (mem_image_of_mem _ (left_mem_Icc.2 zero_le_one))
      (mem_image_of_mem _ (right_mem_Icc.2 zero_le_one)))
    rw [hp0, hp1, edist_dist]; exact ENNReal.ofReal_le_ofReal h3
  · obtain ⟨a, ⟨ha1, ha2⟩, hmax⟩ := (isCompact_Icc.prod isCompact_Icc).exists_isMaxOn
      (⟨(0, 0), ⟨left_mem_Icc.2 zero_le_one, left_mem_Icc.2 zero_le_one⟩⟩ : (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1).Nonempty)
      (f := fun a : ℝ × ℝ => dist (p.1 a.1) (p.1 a.2)) (by fun_prop)
    have hfar : ε ≤ dist (p.1 a.1) (p.1 a.2) := by
      refine (ENNReal.ofReal_le_ofReal_iff dist_nonneg).1 (hp.trans (Metric.ediam_le ?_))
      rintro _ ⟨s, hs, rfl⟩ _ ⟨t, ht, rfl⟩
      rw [edist_dist]; exact ENNReal.ofReal_le_ofReal (hmax (show (s, t) ∈ _ from ⟨hs, ht⟩))
    have key : ∀ b ∈ far U ε, lowQ U ε D ≤ D b.1 b.2 := fun b hb => by
      have hc : ContinuousWithinAt (fun q : ℂ × ℂ => D q.1 q.2) (farQ U ε) b :=
        (hD.2.2.2.2.1 b ⟨hb.1, hb.2.1⟩).mono fun q hq => ⟨(farQ_sub U ε hq).1, (farQ_sub U ε hq).2.1⟩
      have : (𝓝[farQ U ε] b).NeBot := mem_closure_iff_nhdsWithin_neBot.1 (farQ_dense U ε hb)
      exact ge_of_tendsto hc (eventually_mem_nhdsWithin.mono fun q hq => iInf₂_le q hq)
    rcases le_total a.1 a.2 with h | h
    · exact (key (p.1 a.1, p.1 a.2) ⟨p.2 _ ha1, p.2 _ ha2, hfar⟩).trans (two_le_length D p.1 ha1.1 h ha2.2)
    · exact (key (p.1 a.2, p.1 a.1) ⟨p.2 _ ha2, p.2 _ ha1, by rw [dist_comm]; exact hfar⟩).trans
        (two_le_length D p.1 ha2.1 h ha1.2)

end CriticalFK.P127
