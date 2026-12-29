import CriticalFK.P62BoundaryRandomWeights

noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped ENNReal NNReal Classical
namespace CriticalFK.P62.Boundary
open MoT MoT.Anc MoT.S03A2

theorem localWeak_of_subseq_ae {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}
    [IsFiniteMeasure P] {I : Set ℝ} {m : ℝ → Ω → Measure ℝ} {M : Ω → Measure ℝ}
    (hm : ∀ γ ∈ Ioo (0 : ℝ) 2, AEMeasurable (m γ) P)
    (H : ∀ a : ℕ → ℝ, (∀ n, a n ∈ Ioo (0 : ℝ) 2) →
      Tendsto a atTop (𝓝[<] 2) → ∃ b : ℕ → ℕ, StrictMono b ∧
        ∀ᵐ ω ∂P, Vg I (fun n => m (a (b n)) ω) (M ω)) :
    S04.LocalMeasureProbability P I (𝓝[<] 2) m M := by
  let m' : ℝ → Ω → Measure ℝ := fun γ => if hγ : γ ∈ Ioo (0 : ℝ) 2 then
    (hm γ hγ).mk (m γ) else fun _ => 0
  have hme γ : Measurable (m' γ) := by
    dsimp [m']; split_ifs with hγ
    · exact (hm γ hγ).measurable_mk
    · exact measurable_const
  have he γ (hγ : γ ∈ Ioo (0 : ℝ) 2) : m γ =ᵐ[P] m' γ := by
    simpa only [m', dif_pos hγ] using (hm γ hγ).ae_eq_mk
  have hprob : S04.LocalMeasureProbability P I (𝓝[<] 2) m' M := by
    apply localWeak_of_subseq hme
    intro a ha ht
    obtain ⟨b, hb, hl⟩ := H a ha ht
    refine ⟨b, hb, ?_⟩
    filter_upwards [hl, ae_all_iff.2 (fun n => he (a (b n)) (ha (b n)))] with ω hω he
    simpa only [he] using hω
  intro f hf hs ht
  apply inProb_iff.mpr
  apply (inProb_iff.mp (hprob f hf hs ht)).congr' _ (EventuallyEq.refl _ _)
  filter_upwards [nearTwo_eventually] with γ hγ
  exact (he γ hγ).symm.mono fun ω hω => congrArg (fun μ : Measure ℝ => ∫ x, f x ∂μ) hω

theorem uniform_subsequence {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsFiniteMeasure P]
    {I : Set ℝ} (hI : IsOpen I) {a : ℕ → ℝ} (ha : ∀ n, a n ∈ Ioo (0 : ℝ) 2)
    {u : ℝ → Ω → ℂ → ℝ} {v : Ω → ℂ → ℝ}
    (hc : ∀ᵐ ω ∂P, ContinuousOn (v ω) (Complex.ofReal '' I) ∧
      ∀ γ ∈ Ioo (0 : ℝ) 2, ContinuousOn (u γ ω) (Complex.ofReal '' I))
    (H : ∀ K : Set ℝ, IsCompact K → K ⊆ I → TendstoInMeasure P
      (fun n ω => S04.compactSup (Complex.ofReal '' K) (fun z => u (a n) ω z - v ω z)) atTop (fun _ => 0)) :
    ∃ b : ℕ → ℕ, StrictMono b ∧ ∀ᵐ ω ∂P, ∀ K : Set ℝ, IsCompact K → K ⊆ I →
      ∀ ε > 0, ∀ᶠ n in atTop, ∀ x ∈ K, |u (a (b n)) ω x - v ω x| < ε := by
  obtain ⟨K, hK, hKI, -, -, -, hcover⟩ := Lib.N76_1VagueCertificate.exists_compact_cover hI
  obtain ⟨b, hb, hl⟩ := LQGMetric.DFGPS.T12.exists_subseq_ae_tendsto_all
    (fun i => H (K i) (hK i) (hKI i))
  refine ⟨b, hb, ?_⟩
  filter_upwards [hc, hl] with ω hc hl L hL hLI ε hε
  obtain ⟨i, hi⟩ := hcover L hLI hL
  have he := (hl i).eventually (eventually_lt_nhds hε)
  filter_upwards [he] with n hn x hx
  apply lt_of_le_of_lt _ hn
  exact le_compactSup ((hK i).image Complex.continuous_ofReal)
    (((hc.2 (a (b n)) (ha (b n))).sub hc.1).mono (image_mono (hKI i)))
    (mem_image_of_mem Complex.ofReal (hi hx))

end CriticalFK.P62.Boundary
