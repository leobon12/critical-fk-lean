import CriticalFK.P300Exh
import CriticalFK.P300Evo
import CriticalFK.P300Meas
import IGBlueprint.Lib.N4_7Dim
import IGBlueprint.Lib.N6_3
import IGBlueprint.Lib.N7_4RootMarks

/-!
# P300, part 2: the chords have box dimension at most `15/8`

`boxChord : S45.BoxChord`, no hypotheses. The box count `exists_dyadicCount_trace_le` holds for the trace on `[0,T]` of every
evolution at 4; the path of a run with a legal word has infinite lifetime and tends to `∞`, so it visits a compact set
of the half-plane only before some time `T`. The count is a Borel function of the curve, so the bound passes to the law
on curves; countably many compact sets are enough.
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory Set Metric Filter Topology IGBlueprint
open scoped ENNReal NNReal

namespace CriticalFK.P300

open InteractingSLE InteractingSLE.Dimension

/-! ### From the run to the law -/

/-- A run with infinite lifetime visits a compact set of the half-plane before some finite time. -/
theorem exists_time {a : Stage} (hg : a.generated) (hl : a.life = ⊤) {K : Set ℂ} (hK : IsCompact K)
    (hKH : K ⊆ IGBlueprint.H) : ∃ T : ℝ≥0, a.path.finiteTrace ∩ K ⊆ a.η '' Icc 0 T ∩ K := by
  have hA : IsClosed (pt '' K) := (hK.image OnePoint.continuous_coe).isClosed
  have hp : pole ∈ (pt '' K)ᶜ := by
    rintro ⟨z, -, hz⟩
    exact OnePoint.coe_ne_infty z hz
  obtain ⟨T, hT⟩ := eventually_atTop.1 ((hg.2.2.2 hl).eventually (hA.isOpen_compl.mem_nhds hp))
  refine ⟨T, fun z hz => ⟨?_, hz.2⟩⟩
  obtain ⟨⟨t, -, rfl⟩, -⟩ := Lib.N4_7Dim.finiteTrace_subset hg ⟨hKH hz.2, hz.1⟩
  refine ⟨t, ⟨bot_le, ?_⟩, rfl⟩
  by_contra h
  exact hT t (not_le.1 h).le ⟨_, hz.2, rfl⟩

theorem ae_few {w : Word} (hw : w.legal) {K : Set ℂ} (hK : IsCompact K) (hKH : K ⊆ IGBlueprint.H) :
    ∀ᵐ c ∂chordal 4 w, Few K c := by
  obtain ⟨e, X, hR, hX, hmap⟩ : IsStageLaw 4 w (stageLaw 4 w) :=
    Classical.epsilon_spec (Lib.StageLaw.exists_isStageLaw four_pos hw.1)
  have hlife : ∀ᵐ ω ∂e.law, (X ω).life = ⊤ := by
    have h1 := Lib.N6_3.ae_life_legal (k := 4) four_pos hw
    rw [← hmap] at h1
    exact ae_of_ae_map hX h1
  obtain ⟨-, ⟨F, B, hEv⟩, hae⟩ := hR
  haveI := hEv.1
  have hpath : AEMeasurable Stage.path (e.law.map X) := by
    rw [hmap]; exact Lib.PathMeasurable.aemeasurable_path four_pos hw.1
  have e2 : chordal 4 w = e.law.map (Stage.path ∘ X) := by
    show (stageLaw 4 w).map Stage.path = _
    rw [← hmap, AEMeasurable.map_map_of_aemeasurable hpath hX]
  rw [e2, ae_map_iff (hpath.comp_aemeasurable hX) (measurableSet_few hK)]
  filter_upwards [ae_exists_dyadicCount_trace_le hEv.2, hae, hlife] with ω hd hfg hl
  obtain ⟨T, hT⟩ := exists_time hfg.2 hl hK hKH
  obtain ⟨C, hC⟩ := hd (X ω).η hfg.2.1 T (lt_of_lt_of_eq ENNReal.coe_lt_top hl.symm) K hK hKH
  obtain ⟨n₀, hn₀⟩ := eventually_atTop.1 hC
  obtain ⟨m, hm⟩ := exists_nat_ge C
  refine ⟨m, n₀, fun n hn => ?_⟩
  have h1 : (dyadicCount n ((X ω).path.finiteTrace ∩ K) : ℝ) ≤ dyadicCount n ((X ω).η '' Icc 0 T ∩ K) := by
    exact_mod_cast Set.ncard_le_ncard (dyadicHits_mono hT) (dyadicHits_finite (hK.isBounded.subset inter_subset_right))
  exact h1.trans ((hn₀ n hn).trans (mul_le_mul_of_nonneg_right hm (by positivity)))

/-- The bound for every legal word at 4. -/
theorem ae_boxDim {w : Word} (hw : w.legal) : ∀ᵐ c ∂chordal 4 w, S45.BoxDim IGBlueprint.H c.finiteTrace := by
  filter_upwards [ae_all_iff.2 fun j => ae_few hw (isCompact_exh j) (exh_subset j)] with c hc K hKH hK
  obtain ⟨j, hj⟩ := exists_exh hK hKH
  obtain ⟨m, n₀, h⟩ := hc j
  refine ⟨15 / 8, by norm_num, m, eventually_atTop.2 ⟨n₀, fun n hn => le_trans ?_ (h n hn)⟩⟩
  exact_mod_cast Set.ncard_le_ncard (dyadicHits_mono (inter_subset_inter_right _ hj))
    (dyadicHits_finite ((isCompact_exh j).isBounded.subset inter_subset_right))

theorem weight_legal {l r : ℝ} (hl : S47.Weight l) (hr : S47.Weight r) : (Word.adjacent l r).legal :=
  Lib.N7_1.legal_adj (by rcases hl with rfl | rfl <;> norm_num) (by rcases hr with rfl | rfl <;> norm_num)

/-- **Box count below dimension 2** for the four chords. -/
theorem boxChord : CriticalFK.S45.BoxChord := fun _ _ hl hr => ae_boxDim (weight_legal hl hr)

end CriticalFK.P300
