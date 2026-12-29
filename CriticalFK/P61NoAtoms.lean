import CriticalFK.P61AtomBounds
import CriticalFK.P56Events
import Mathlib.Topology.MetricSpace.Thickening

noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint Metric
open scoped ENNReal NNReal Classical
namespace CriticalFK.P61
open S31

lemma ae_exists_ceiling {z : ℂ} {r : ℝ} {K : Set ℂ} {t₀ : ℝ}
    (hA : Admissible z r K t₀)
    (hc : Tendsto (fun b => S01.diskLaw z r (ceiling K t₀ b)) atTop (𝓝 1)) :
    ∀ᵐ h ∂S01.diskLaw z r, ∃ k : ℕ, h ∈ ceiling K t₀ ((k : ℝ)+1) := by
  let P := S01.diskLaw z r
  letI := diskLaw_probability z r
  let A := ⋃ k : ℕ, ceiling (U := S01.diskWindow z r) K t₀ ((k : ℝ)+1)
  have hm : NullMeasurableSet A P :=
    NullMeasurableSet.iUnion (fun k => P56.null_ceiling hA _)
  have hlim := hc.comp (tendsto_atTop_add_const_right atTop (1 : ℝ) tendsto_natCast_atTop_atTop)
  have he : P A = 1 := le_antisymm prob_le_one (le_of_tendsto hlim
    (Eventually.of_forall fun k => measure_mono (show ceiling (U := S01.diskWindow z r) K t₀ ((k:ℝ)+1) ⊆ A from
      subset_iUnion (fun k : ℕ => ceiling K t₀ ((k:ℝ)+1)) k)))
  have ha : ∀ᵐ h ∂P, h ∈ A := by
    rw [ae_iff, show {h | ¬h ∈ A} = Aᶜ from rfl, measure_compl₀ hm (by simp [he]), he]
    simp
  simpa only [A, mem_iUnion] using ha

lemma compact_no_atoms (hF : F0_CellControl) (hD : D1_Ceilings)
    {z : ℂ} {r : ℝ} (hr : 0 < r) {L : Set ℂ} (hL : IsCompact L)
    (hLD : L ⊆ ball z r) :
    ∀ᵐ h ∂S01.diskLaw z r, ∀ x ∈ L, diskChaos z r h {x} = 0 := by
  obtain ⟨e, he, hKD⟩ := hL.exists_cthickening_subset_open isOpen_ball hLD
  let K := cthickening e L
  have hK : IsCompact K := hL.cthickening
  obtain ⟨t₀, hA, hc⟩ := hD z r hr K hK hKD
  obtain ⟨N, τ, hτ, hN⟩ := HasBesicovitchCovering.no_satelliteConfig (α := ℂ)
  have hzero : ∀ b k : ℕ, ∀ᵐ h ∂S01.diskLaw z r,
      h ∈ ceiling K t₀ ((b : ℝ)+1) →
      ∀ x ∈ L, (diskChaos z r h).real {x} ≤ 1 / ((k : ℝ)+1) := by
    intro b k
    have hz := atom_ceiling_bound hF hτ hN hA hL he
      (fun x hx => closedBall_subset_cthickening hx e)
      (by positivity : 0 < (b : ℝ)+1) (by positivity : 0 < 1/((k:ℝ)+1))
    filter_upwards [measure_eq_zero_iff_ae_notMem.mp hz] with h hh hb x hx
    exact le_of_not_gt (fun hlt => hh ⟨hb, x, hx, hlt⟩)
  filter_upwards [ae_exists_ceiling hA hc,
    ae_all_iff.mpr (fun b => ae_all_iff.mpr (hzero b)), diskChaos_local z r] with h hh hz hl
  obtain ⟨b, hb⟩ := hh
  intro x hx
  have hreal : (diskChaos z r h).real {x} = 0 := le_antisymm
    (ge_of_tendsto (tendsto_one_div_add_atTop_nhds_zero_nat :
      Tendsto (fun k : ℕ => 1/((k:ℝ)+1)) atTop (𝓝 (0:ℝ)))
        (Eventually.of_forall fun k => hz b k hb x hx)) ENNReal.toReal_nonneg
  have hfin := hl.2 {x} (isCompact_singleton) (singleton_subset_iff.mpr (hLD hx))
  exact (ENNReal.toReal_eq_zero_iff _).mp hreal |>.resolve_right hfin.ne

/-- The null set is common to all spatial points, including random points. -/
theorem F1_NoAtoms_from_inputs (hF : CriticalFK.S31.F0_CellControl)
    (hD : CriticalFK.S31.D1_Ceilings) : CriticalFK.S31.F1_NoAtoms := by
  intro z r hr
  let U := ball z r
  letI : LocallyCompactSpace U := isOpen_ball.locallyCompactSpace
  let L : ℕ → Set ℂ := fun n => Subtype.val '' compactCovering U n
  have hL n : IsCompact (L n) := (isCompact_compactCovering U n).image continuous_subtype_val
  have hLU n : L n ⊆ ball z r := by rintro x ⟨y, _, rfl⟩; exact y.2
  filter_upwards [ae_all_iff.mpr (fun n => compact_no_atoms hF hD hr (hL n) (hLU n)),
    diskChaos_local z r] with h hh hl x
  by_cases hx : x ∈ ball z r
  · obtain ⟨n, hn⟩ := exists_mem_compactCovering (⟨x, hx⟩ : U)
    exact hh n x ⟨⟨x, hx⟩, hn, rfl⟩
  · exact measure_mono_null (singleton_subset_iff.mpr hx) hl.1

end CriticalFK.P61
