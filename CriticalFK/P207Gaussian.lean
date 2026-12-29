import CriticalFK.P207Geometry
import CriticalFK.P224Gaussian

/-! Gaussian comparison on a common buffered window. The cutoff energy
estimate used here is the closed theorem proved by P224; its proof has no
L6.4 input. No Gaussian equivalence or energy estimate is a premise below.
These results do not yet identify the outer-collar density or a curve law. -/

noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open LQGMetric InteractingSLE.GFF IGBlueprint.Lib.N25_2

namespace CriticalFK.P207
open S10

/-- Local Gaussian equivalence, allowing both domains to be unbounded and
the observation to meet a shared rough boundary. -/
theorem restricted_gff_equivalent_of_agreement
    {D T V O : Window} (hD : ZBAdmissible D) (hT : ZBAdmissible T)
    (hVD : V ≤ D) (hVT : V ≤ T)
    (hc : IsCompact (closure (points V)))
    (hVO : closure (points V) ⊆ points O)
    (hDT : points D ∩ points O = points T ∩ points O)
    {m n : ℂ → ℝ} (hm : Harmonic (points D) m) (hn : Harmonic (points T) n)
    (hb : ∀ z ∈ frontier (points D) ∩ points O,
      Tendsto (fun w => m w - n w) (𝓝[points D] z) (𝓝 0)) :
    Equivalent ((gffLaw D m).map (restrictField V))
      ((gffLaw T n).map (restrictField V)) := by
  have hCD : V ⊔ ⊥ ≤ D := by simpa using hVD
  have hCT : V ⊔ ⊥ ≤ T := by simpa using hVT
  have hc' : IsCompact (closure (points (V ⊔ ⊥))) := by simpa using hc
  have hVO' : closure (points (V ⊔ ⊥)) ⊆ points O := by simpa using hVO
  have hW : D ⊓ O = T ⊓ O := TopologicalSpace.Opens.ext hDT
  have h₁ := equivalent_map (P224.measurable_readPair V ⊥ m)
    (P224.zero_local_equiv hD hCD hc' hVO')
  have h₃ := equivalent_map (P224.measurable_readPair V ⊥ n)
    (P224.zero_local_equiv hT hCT hc' hVO')
  rw [← P224.collarLaw_eq hD hCD hm] at h₁
  rw [← P224.collarLaw_eq hT hCT hn, ← hW] at h₃
  have hsub : D ⊓ O ≤ T := fun z hz => (hDT.subset hz).1
  have h₂ := P224.mean_equiv (W := D ⊓ O) (A := V) (B := ⊥) (O := O)
    (zbAdmissible_mono inf_le_left hD)
    (fun z hz => ⟨hCD hz, hVO' (subset_closure hz)⟩) hc' hVO'
    (fun z hz => hm z hz.1) (fun z hz => hn z (hsub hz)) (by
      rintro z ⟨hzf, hzO⟩
      have hzD : z ∈ frontier (points D) := by
        refine ⟨closure_mono (fun _ h => h.1) hzf.1, fun hi => hzf.2 ?_⟩
        exact (D ⊓ O).isOpen.interior_eq.symm.subset ⟨interior_subset hi, hzO⟩
      exact (hb z ⟨hzD, hzO⟩).mono_left
        (nhdsWithin_mono z (show points (D ⊓ O) ⊆ points D from fun _ h => h.1)))
  have hp : Equivalent (S11.collarLaw D V ⊥ m) (S11.collarLaw T V ⊥ n) :=
    ⟨h₁.1.trans (h₂.1.trans h₃.2), h₃.1.trans (h₂.2.trans h₁.2)⟩
  have he := equivalent_map measurable_fst hp
  unfold S11.collarLaw at he
  rw [Measure.map_map measurable_fst
    ((IGBlueprint.Lib.N2_3R.measurable_restrictField hVD).prodMk
      (IGBlueprint.Lib.N2_3R.measurable_restrictField (bot_le : (⊥ : Window) ≤ D))),
    Measure.map_map measurable_fst
    ((IGBlueprint.Lib.N2_3R.measurable_restrictField hVT).prodMk
      (IGBlueprint.Lib.N2_3R.measurable_restrictField (bot_le : (⊥ : Window) ≤ T)))] at he
  exact he

theorem comparison_le_oldDomain (r : PairRecord) (d : ProtectedChange) :
    comparisonWindow r d ≤ oldDomain r d := by
  intro z hz
  change z ∈ (points (oldDomain r d) ∩ points (d.buffer 0)) ∪
    points (innerCollar r d) ∪ points (outerCollar r d) at hz
  rcases hz with (hz | hz) | hz
  · exact hz.1
  · exact (interior_subset hz).1
  · exact (interior_subset hz).1

/-- The added outer margin suffices for equivalence of the actual
zero-boundary comparison fields; it is not an equivalence hypothesis. -/
theorem buffered_zero_equivalent {r : PairRecord} {d : ProtectedChange}
    (hd : BufferedChange r d)
    (hD : ZBAdmissible (oldDomain r d)) (hT : ZBAdmissible d.targetDomain) :
    Equivalent
      ((gffLaw (oldDomain r d) (fun _ => 0)).map
        (restrictField (comparisonWindow r d)))
      ((gffLaw d.targetDomain (fun _ => 0)).map
        (restrictField (comparisonWindow r d))) := by
  obtain ⟨O, hO, hcl, -⟩ := buffered_comparison_geometry hd
  have hVD := comparison_le_oldDomain r d
  have hVT : comparisonWindow r d ≤ d.targetDomain := fun z hz =>
    (hO.2.2.2.1.symm.subset ⟨hVD hz, hcl (subset_closure hz)⟩).1
  have hc : IsCompact (closure (points (comparisonWindow r d))) :=
    (hd.1.2.2.2.1 4).of_isClosed_subset isClosed_closure
      (closure_mono (comparison_subset_last_buffer hd.1))
  exact restricted_gff_equivalent_of_agreement hD hT hVD hVT hc hcl hO.2.2.2.1.symm
    (fun _ _ => InnerProductSpace.harmonicAt_const _)
    (fun _ _ => InnerProductSpace.harmonicAt_const _) (by simpa using
      (fun (z : ℂ) (_ : z ∈ frontier (points (oldDomain r d)) ∩ points O) =>
        (tendsto_const_nhds : Tendsto (fun _ : ℂ => (0 : ℝ))
          (𝓝[points (oldDomain r d)] z) (𝓝 0))))

end CriticalFK.P207
