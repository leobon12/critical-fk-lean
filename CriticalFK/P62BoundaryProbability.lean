import CriticalFK.P62BoundaryWeights

noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped ENNReal NNReal Classical
namespace CriticalFK.P62.Boundary
open MoT.S03A2

theorem inMeasure_map_iff {Ω A ι : Type} [MeasurableSpace Ω] [MeasurableSpace A]
    {P : Measure Ω} {X : Ω → A} (hX : AEMeasurable X P)
    {l : Filter ι} {f : ι → A → ℝ} {g : A → ℝ}
    (hf : ∀ i, Measurable (f i)) (hg : Measurable g) :
    TendstoInMeasure (P.map X) f l g ↔
      TendstoInMeasure P (fun i ω => f i (X ω)) l (fun ω => g (X ω)) := by
  simp only [tendstoInMeasure_iff_norm]
  have he (ε : ℝ) (i : ι) : (P.map X) {x | ε ≤ ‖f i x - g x‖} =
      P {ω | ε ≤ ‖f i (X ω) - g (X ω)‖} :=
    Measure.map_apply_of_aemeasurable hX
      (measurableSet_le measurable_const ((hf i).sub hg).norm)
  simp only [he]

theorem exists_vague_subseq {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}
    [IsFiniteMeasure P] {U : Set ℝ} {m : ℕ → Ω → Measure ℝ} {M : Ω → Measure ℝ}
    (hU : IsOpen U) (hm : ∀ n ω, S04.LocalFiniteOn U (m n ω)) (hM : ∀ᵐ ω ∂P, S04.LocalFiniteOn U (M ω))
    (H : S04.LocalMeasureProbability P U atTop m M) :
    ∃ ns : ℕ → ℕ, StrictMono ns ∧ ∀ᵐ ω ∂P,
      Vg U (fun n => m (ns n) ω) (M ω) := by
  obtain ⟨F, hFc, hFt, hF⟩ := exists_family hU
  haveI : Countable F := hFc.to_subtype
  obtain ⟨ns, hns, hae⟩ := LQGMetric.DFGPS.T12.exists_subseq_ae_tendsto_all
    (μ := P) (ι := F) (E := fun _ => ℝ)
    (f := fun f j ω => ∫ z, f.1 z ∂m j ω)
    (g := fun f ω => ∫ z, f.1 z ∂M ω)
    (fun f => inProb_iff.mp (H f.1 (hFt _ f.2).1 (hFt _ f.2).2.1 (hFt _ f.2).2.2))
  refine ⟨ns, hns, ?_⟩
  filter_upwards [hae, hM] with ω hω hMω
  exact hF _ _ (fun K hK hKU => Eventually.of_forall fun n => (hm (ns n) ω).2 K hK hKU)
    hMω.1 (fun K hKU hK => hMω.2 K hK hKU) (fun f hf => hω ⟨f, hf⟩)

theorem nearTwo_eventually : ∀ᶠ γ : ℝ in 𝓝[<] 2, γ ∈ Ioo (0 : ℝ) 2 := by
  exact (eventually_nhdsWithin_of_forall fun γ hγ => hγ).and
    (eventually_nhdsWithin_of_eventually_nhds (eventually_gt_nhds (by norm_num : (0 : ℝ) < 2)))
    |>.mono fun γ hγ => ⟨hγ.2, hγ.1⟩

theorem localWeak_of_subseq {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}
    [IsFiniteMeasure P] {U : Set ℝ} {m : ℝ → Ω → Measure ℝ} {M : Ω → Measure ℝ}
    (hm : ∀ γ, Measurable (m γ))
    (H : ∀ a : ℕ → ℝ, (∀ n, a n ∈ Ioo (0 : ℝ) 2) →
      Tendsto a atTop (𝓝[<] 2) → ∃ ns : ℕ → ℕ, StrictMono ns ∧
        ∀ᵐ ω ∂P, Vg U (fun n => m (a (ns n)) ω) (M ω)) :
    S04.LocalMeasureProbability P U (𝓝[<] 2) m M := by
  intro φ hc hs hU
  have hmf γ := measurable_integral (hm γ) hc.measurable
  apply inProb_iff.mpr
  intro ε hε
  apply Filter.tendsto_iff_seq_tendsto.2
  intro a ha
  have hc : TendstoInMeasure P (fun n ω => ∫ z, φ z ∂m (a n) ω) atTop
      (fun ω => ∫ z, φ z ∂M ω) := by
    apply (exists_seq_tendstoInMeasure_atTop_iff
      (fun n => (hmf (a n)).aestronglyMeasurable)).2
    intro ns hns
    have hvalid := (ha.comp hns.tendsto_atTop).eventually nearTwo_eventually
    obtain ⟨N, hN⟩ := eventually_atTop.1 hvalid
    let b : ℕ → ℝ := fun n => a (ns (n + N))
    have htail : StrictMono (fun n : ℕ => n + N) := fun i j hij => Nat.add_lt_add_right hij N
    have hb : Tendsto b atTop (𝓝[<] 2) := ha.comp (hns.comp htail).tendsto_atTop
    obtain ⟨ks, hks, hk⟩ := H b (fun n => hN _ (Nat.le_add_left N n)) hb
    refine ⟨fun n => ks n + N, htail.comp hks, hk.mono fun ω hω => ?_⟩
    exact hω.2.2 φ hc hs hU
  exact hc ε hε

end CriticalFK.P62.Boundary
