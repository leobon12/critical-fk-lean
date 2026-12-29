import CriticalFK.P1640Draw
import CriticalFK.P1640Weight
import CriticalFK.P538NeutralContract
import CriticalFK.P969Restrict
import CriticalFK.P1513

/-! P1640: the redrawn data are an extraction over the same input, with all its subsequences. -/
noncomputable section
open Set Filter Topology MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal unitInterval
namespace CriticalFK.P1640
open I01 P1599 P539

/-- The blue perimeter of the central loop, from the class of the map and the flag. -/
def flagBlue (k : ℕ) (q : ST1.F (ST4.size k) × ST1.Flag (ST4.size k)) : ℕ :=
  S03.bluePerimeter (ST1.representative q.1)
    ((ST1.interfaceGraph (ST1.representative q.1).1.val (ST1.representative q.1).2).connectedComponentMk q.2)

/-- The blue perimeter, read from the map without the area marks. -/
def bareBlue (u : UnmarkedSample) : ℕ := flagBlue u.1 (u.2.1.1, u.2.2)

theorem bareBlue_forget (z : PalmSample) : bareBlue (forgetMarks z) = palmBlue z := rfl

theorem bareBlue_measurable : Measurable bareBlue := by
  refine P191.measurable_sigma_out _ fun k => ?_
  have h : Measurable (flagBlue k) := by
    generalize flagBlue k = g
    exact Measurable.of_discrete
  exact h.comp (measurable_fst.fst.prodMk measurable_snd)

def bareDensity (P n : ℝ) (u : UnmarkedSample) : ℝ≥0∞ :=
  (mass P)⁻¹ * mass n * ENNReal.ofReal (quot (n / P) ((bareBlue u : ℝ) / n))

theorem bareDensity_forget (P n : ℝ) (z : PalmSample) : bareDensity P n (forgetMarks z) = density P n z := rfl

theorem bareDensity_measurable (P n : ℝ) : Measurable (bareDensity P n) := by
  refine Measurable.const_mul (ENNReal.measurable_ofReal.comp ((quot_measurable _).comp ?_)) _
  exact (measurable_from_nat.comp bareBlue_measurable).div_const n

theorem density_mean {P n : ℝ} (hP : 0 < P) (hn : 0 < n) : ∫⁻ z, density P n z ∂pairLaw n = 1 := by
  have := CriticalFK.P1640.prob hP
  have h : pairLaw P univ = 1 := measure_univ
  rwa [law_density hP hn, withDensity_apply _ .univ, Measure.restrict_univ] at h

variable {Ω : Type} [m : MeasurableSpace Ω] {Λ : Measure SurfaceInput} {y : RawSurfaceData Ω}

/-- The new data of size P. -/
def renew (y : RawSurfaceData Ω) (P : ℕ → ℝ) : RawSurfaceData (Ω × Room Ω) :=
  drawn y P (onSample y fun j => density (P j) (y.primary.scale j))

/-- The unmarked past of the new data from the unmarked past of the old data and the room. -/
def pastMap (y : RawSurfaceData Ω) (P : ℕ → ℝ) (v : (S12.PrimaryInput × (ℕ → UnmarkedSample)) × Room Ω) :
    S12.PrimaryInput × (ℕ → UnmarkedSample) :=
  open Classical in (v.1.1, fun j => if ENNReal.ofReal (v.2 j).2 < bareDensity (P j) (y.primary.scale j) (v.1.2 j) then v.1.2 j
    else forgetMarks (y.primary.finite j (v.2 j).1))

theorem pastMap_measurable (hy : IsRawChartExtraction y) (P : ℕ → ℝ) : Measurable (pastMap y P) := by
  classical
  refine measurable_fst.fst.prodMk (measurable_pi_iff.2 fun j => ?_)
  have a1 : Measurable fun v : (S12.PrimaryInput × (ℕ → UnmarkedSample)) × Room Ω => v.1.2 j := (measurable_pi_apply j).comp measurable_fst.snd
  have a2 : Measurable fun v : (S12.PrimaryInput × (ℕ → UnmarkedSample)) × Room Ω => v.2 j := (measurable_pi_apply j).comp measurable_snd
  refine Measurable.ite ?_ a1 (P538.forgetMarks_measurable.comp ((finite_law hy j).2.1.comp a2.fst))
  exact measurableSet_lt (ENNReal.measurable_ofReal.comp (measurable_subtype_coe.comp a2.snd)) ((bareDensity_measurable _ _).comp a1)

theorem past_renew (P : ℕ → ℝ) (t : Ω × Room Ω) : neutralPast (renew y P) t = pastMap y P (neutralPast y t.1, t.2) := by
  refine Prod.ext rfl (funext fun j => ?_)
  change forgetMarks (y.primary.finite j (spot (onSample y fun j => density (P j) (y.primary.scale j)) j t)) = _
  by_cases h : ENNReal.ofReal (t.2 j).2 < density (P j) (y.primary.scale j) (y.primary.finite j t.1)
  · have h2 : spot (onSample y fun j => density (P j) (y.primary.scale j)) j t = t.1 := by
      simp only [spot, pick, onSample, h, ite_true]
    have h3 : ENNReal.ofReal (t.2 j).2 < bareDensity (P j) (y.primary.scale j) ((neutralPast y t.1).2 j) := h
    rw [h2]; simp only [pastMap, h3, ite_true]; rfl
  · have h2 : spot (onSample y fun j => density (P j) (y.primary.scale j)) j t = (t.2 j).1 := by
      simp only [spot, pick, onSample, h, ite_false]
    have h3 : ¬ ENNReal.ofReal (t.2 j).2 < bareDensity (P j) (y.primary.scale j) ((neutralPast y t.1).2 j) := h
    rw [h2]; simp only [pastMap, h3, ite_false]

section
variable (hy : IsRawChartExtraction y) {P : ℕ → ℝ} (hP : ∀ j, 0 < P j)
include hy hP

theorem mean_one (j : ℕ) : ∫⁻ z, density (P j) (y.primary.scale j) z ∂pairLaw (y.primary.scale j) = 1 :=
  density_mean (hP j) (finite_law hy j).1

theorem renew_room : IsProbabilityMeasure (roomLaw y.primary.law (onSample y fun j => density (P j) (y.primary.scale j))) :=
  have := P1599.prob hy
  room_prob (onSample_mean hy (fun _ => density_measurable _ _) (mean_one hy hP))

theorem renew_neutral : IsNeutralEmbedding (renew y P) := by
  have ip := P1599.prob hy
  have ir := renew_room hy hP
  obtain ⟨q, hq, h⟩ := hy.2.2.1
  refine ⟨q, hq, ?_⟩
  have he : AEMeasurable (embeddedPart y) y.primary.law := measurable_snd.comp_aemeasurable (input_aemeasurable hy)
  have := neutral_extra (ρ := roomLaw y.primary.law (onSample y fun j => density (P j) (y.primary.scale j)))
    (P538.neutralPast_measurable y hy.1.1.1) he h (pastMap_measurable hy P) fun _ => rfl
  have e : neutralPast (renew y P) = fun t => pastMap y P (neutralPast y t.1, t.2) := funext (past_renew P)
  rw [e]
  exact this

/-- **The redrawn data are an extraction.** -/
theorem renew_raw (h1 : CriticalFK.S48.TreeExists) (h3 : CriticalFK.S48.FanTheorem) (hm : I01.MosaicLimitsExist) (hg : Good Λ y)
    (hr : Ratio atTop P y.primary.scale) (hs : ∑' j, (1 - keep (P j) (y.primary.scale j)) ≠ ⊤) :
    IsRawChartExtraction (renew y P) := by
  have ip := P1599.prob hy
  have ir := renew_room hy hP
  have hd := fun j => density_measurable (P j) (y.primary.scale j)
  have m1 := mean_one hy hP
  have hD := onSample_measurable hy hd
  have hD1 := onSample_mean hy hd m1
  have hf : MeasurePreserving (Prod.fst : Ω × Room Ω → Ω) (renew y P).primary.law y.primary.law := measurePreserving_fst
  have hx := P599.pull_extraction y hf hg.past hg.sources hy
  have hs' : ∑' j, (1 - ∫⁻ w, min 1 (onSample y (fun j => density (P j) (y.primary.scale j)) j w) ∂y.primary.law) ≠ ⊤ := by
    have e : ∀ j, ∫⁻ w, min 1 (onSample y (fun j => density (P j) (y.primary.scale j)) j w) ∂y.primary.law = keep (P j) (y.primary.scale j) := fun j => by
      rw [keep, ← (finite_law hy j).2.2, lintegral_map (measurable_const.min (hd j)) (finite_law hy j).2.1]; rfl
    simpa only [e] using hs
  refine change h1 h3 hm hx rfl (fun _ => rfl) rfl rfl hr
    (fun j => drawn_finite hy hd m1 (hP j) (law_density (hP j) (finite_law hy j).1)) ?_ ?_ (drawn_charts hy hd) (renew_neutral hy hP)
  · filter_upwards [spot_eventually hD hD1 hs'] with t ht
    filter_upwards [ht] with j hj
    exact congrArg (fun w => (⟨y.primary.finite j w, y.primary.placement w j⟩ : Stage)) hj
  · obtain ⟨⟨-, -, -, -, -, h9⟩, -⟩ := hy
    exact spot_ae hD hD1 (p := fun j w => FineStage ⟨y.primary.finite j w, y.primary.placement w j⟩)
      (h9.mono fun ω hω j => fine_of_spatial hω j)

theorem renew_good (h1 : CriticalFK.S48.TreeExists) (h3 : CriticalFK.S48.FanTheorem) (hm : I01.MosaicLimitsExist) (hg : Good Λ y)
    (hr : Ratio atTop P y.primary.scale) (hs : ∑' j, (1 - keep (P j) (y.primary.scale j)) ≠ ⊤) : Good Λ (renew y P) := by
  have ip := P1599.prob hy
  have ir := renew_room hy hP
  have hz := renew_raw hy hP h1 h3 hm hg hr hs
  have hf : MeasurePreserving (Prod.fst : Ω × Room Ω → Ω) (renew y P).primary.law y.primary.law := measurePreserving_fst
  refine ⟨fun a => ?_, hg.sources.comp measurable_fst, fun s h => ?_, ?_⟩
  · have e : primaryPast (renew y P).primary a = (primaryPast y.primary a).comap Prod.fst := by
      unfold primaryPast; rw [MeasurableSpace.comap_comp]; rfl
    rw [e]
    exact (MeasurableSpace.comap_mono (hg.past a)).trans measurable_fst.comap_le
  · exact P969.raw_restrict hm (P1513.Gap1_of h1 h3 _ _ (Or.inl hz.1.1.1) hz.1.1.2) hz h
  · exact (P599.map_pull hf (input_aemeasurable hy)).trans hg.law

end

end CriticalFK.P1640
