import CriticalFK.P658Near
import CriticalFK.P492Probability
import CriticalFK.P192Push

/-! Probability reductions. The only event-coding obligation is explicitly
isolated in NearEventProperty; no sectionwise-to-joint inference is used.
All events below use the installed FanNear, hence its lifetime, common
late-path cutoff and entry-position clauses are retained under every push. -/
noncomputable section
open Set Filter Topology MeasureTheory
open scoped ENNReal NNReal Classical
namespace CriticalFK.P658
open S48

variable {Ω Z : Type} [MeasurableSpace Ω] [MeasurableSpace Z]
variable {T : TreeSpace Ω} {Φ : FanSpace T Z}

theorem fanLaw_perimeter (k : ℕ) : ∀ᵐ x ∂fanLaw k, x.1.1 = k := by
  haveI : IsProbabilityMeasure I01.seedLaw := ⟨by simp [I01.seedLaw]⟩
  haveI : IsProbabilityMeasure I01.seedsLaw := by unfold I01.seedsLaw; infer_instance
  have hmk : Measurable (Sigma.mk k : S03.Disk k → S08.Filling) := measurable_of_countable _
  have hf : Measurable (fun D : S08.Filling => D.1) := measurable_of_countable _
  apply ae_iff.2
  change (((S03.criticalDisk k).map (Sigma.mk k : S03.Disk k → S08.Filling)).prod I01.seedsLaw)
    {x | x.1.1 ≠ k} = 0
  have he : {x : FanInput | x.1.1 ≠ k} = {D : S08.Filling | D.1 ≠ k} ×ˢ univ := by
    ext x
    simp
  have hs : MeasurableSet {D : S08.Filling | D.1 ≠ k} :=
    (measurableSet_eq_fun hf (measurable_const (a := k))).compl
  rw [he, Measure.prod_prod, Measure.map_apply hmk hs]
  simp

theorem coupledUpTo_of_sequence (hevent : NearEventProperty Φ)
    {k : ℕ → ℕ} {Q : Measure ((ℕ → FanInput) × Z)} (hQ : SequenceLaw Φ k Q)
    (w : ℕ → Window) (d : ℕ) {ε : ℝ} (hε : 0 < ε)
    (h : ∀ᵐ z ∂Q, ∀ᶠ n in atTop, FanNear Φ (w n) d ε (z.1 n) z.2) :
    ∀ᶠ n in atTop, P191.CoupledUpTo ε (fanLaw (k n)) Φ.law (FanNear Φ (w n) d ε) := by
  haveI := hQ.1
  have hm (n : ℕ) : Measurable (fun z : (ℕ → FanInput) × Z => (z.1 n, z.2)) := by fun_prop
  have hE (n : ℕ) := hevent _ Q (fun z => z.1 n) Prod.snd
    (by fun_prop) measurable_snd hQ.2.2 (w n) d ε hε
  have hbad := (P492.measure_bad_tendsto hE h).eventually_lt_const (ENNReal.ofReal_pos.2 hε)
  filter_upwards [hbad] with n hn
  let R := Q.map (fun z => (z.1 n, z.2))
  have hR1 : R.map Prod.fst = fanLaw (k n) := by
    rw [Measure.map_map measurable_fst (hm n)]
    exact hQ.2.1 n
  have hR2 : R.map Prod.snd = Φ.law := by
    rw [Measure.map_map measurable_snd (hm n)]
    exact hQ.2.2
  refine ⟨R, (Measure.isProbabilityMeasure_map_iff (hm n).aemeasurable).2 inferInstance,
    hR1, hR2, ?_⟩
  change (Q.map (fun z => (z.1 n, z.2))) {z | FanNear Φ (w n) d ε z.1 z.2}ᶜ ≤ _
  rw [Measure.map_apply₀ (hm n).aemeasurable
    (hevent _ R Prod.fst Prod.snd measurable_fst measurable_snd hR2 (w n) d ε hε).compl]
  exact hn.le

/-- Sequential criterion with both a growing perimeter and shrinking error
in the start window. No compactness of the realization space is assumed. -/
theorem fanCoupled_of_subsequences (d : ℕ)
    (hseq : ∀ ε > 0, ∀ (k : ℕ → ℕ) (w : ℕ → Window), Approaches Φ k w →
      ∃ r : ℕ → ℕ, StrictMono r ∧ ∀ᶠ n in atTop,
        P191.CoupledUpTo ε (fanLaw (k (r n))) Φ.law (FanNear Φ (w (r n)) d ε)) :
    FanCoupled Φ d := by
  intro ε hε
  by_contra hnot
  have fail (δ : ℝ) (hδ : 0 < δ) (N : ℕ) :
      ∃ k ≥ N, ∃ w, Fits Φ δ k w ∧
        ¬ P191.CoupledUpTo ε (fanLaw k) Φ.law (FanNear Φ w d ε) := by
    by_contra! h
    apply hnot
    exact ⟨δ, hδ, eventually_atTop.2 ⟨N, h⟩⟩
  choose k hk w hfit hbad using
    fun n : ℕ => fail (1 / ((n : ℝ) + 1)) (by positivity) n
  have hk' : Tendsto k atTop atTop := tendsto_atTop_mono hk tendsto_id
  obtain ⟨r, _, hr⟩ := hseq ε hε k w ⟨hk', hfit⟩
  obtain ⟨n, hn⟩ := hr.exists
  exact hbad (r n) hn

def reindex (s : ℕ → ℕ) (z : (ℕ → FanInput) × Z) : (ℕ → FanInput) × Z :=
  (z.1 ∘ s, z.2)

theorem measurable_reindex (s : ℕ → ℕ) : Measurable (reindex (Z := Z) s) := by
  unfold reindex
  fun_prop

theorem sequenceLaw_sub {k : ℕ → ℕ} {Q : Measure ((ℕ → FanInput) × Z)}
    (hQ : SequenceLaw Φ k Q) (s : ℕ → ℕ) :
    SequenceLaw Φ (k ∘ s) (Q.map (reindex s)) := by
  haveI := hQ.1
  refine ⟨(Measure.isProbabilityMeasure_map_iff (measurable_reindex s).aemeasurable).2
    inferInstance, ?_, ?_⟩
  · intro n
    rw [Measure.map_map (by fun_prop) (measurable_reindex s)]
    exact hQ.2.1 (s n)
  · rw [Measure.map_map measurable_snd (measurable_reindex s)]
    exact hQ.2.2

theorem fan_sequence [StandardBorelSpace Ω] [StandardBorelSpace Z]
    (hraw : RawCoupling) (hrefine : RefineCoupling) (hglue : GlueFrames)
    (hΦ : IsFan Φ) (d : ℕ) (hd : AllCoupled T d)
    (k : ℕ → ℕ) (w : ℕ → Window) (hkw : Approaches Φ k w) :
    ∃ r : ℕ → ℕ, StrictMono r ∧ ∃ Q : Measure ((ℕ → FanInput) × Z),
      SequenceLaw Φ (k ∘ r) Q ∧
        ∀ᵐ z ∂Q, ∀ ε > 0, ∀ᶠ n in atTop, FanNear Φ (w (r n)) (d + 1) ε (z.1 n) z.2 := by
  obtain ⟨r, hr, Q, hQ, hR⟩ := hraw Ω T d hd Z Φ hΦ k w hkw
  obtain ⟨s, hs, hS⟩ := hrefine Ω Z T Φ hΦ d (k ∘ r) (w ∘ r) Q
    (approaches_subseq hkw hr) hQ hR
  haveI := hQ.1
  refine ⟨r ∘ s, hr.comp hs, Q.map (reindex s), sequenceLaw_sub hQ s, ?_⟩
  apply P192.ae_map_push (measurable_reindex s)
  filter_upwards [hS] with z hz
  exact hglue Ω Z T Φ (z.1 ∘ s) ((w ∘ r) ∘ s) z.2 d hz

/-- Union-bound a finite-sample coupling with a measurable resolution set.
The coupling itself and the frame witnessing the good event are retained. -/
theorem coupled_full_of_good {D d N : ℕ} {δ ε η : ℝ} {k : ℕ}
    (hk : N ≤ k) (hδ : 0 ≤ δ) (hη : 0 ≤ η) (herr : δ + η ≤ ε)
    {G : Set Z} (hG : MeasurableSet G) (hsmall : Φ.law Gᶜ ≤ ENNReal.ofReal η)
    (hresolve : ∀ z ∈ G, ∀ x : FanInput, N ≤ x.1.1 →
      FanNear Φ none D δ x z → FanFull Φ d ε x z)
    (hper : ∀ᵐ x ∂fanLaw k, x.1.1 = k)
    (h : P191.CoupledUpTo δ (fanLaw k) Φ.law (FanNear Φ none D δ)) :
    P191.CoupledUpTo ε (fanLaw k) Φ.law (FanFull Φ d ε) := by
  obtain ⟨Q, hprob, hfst, hsnd, hbad⟩ := h
  have hperQ : ∀ᵐ v ∂Q, v.1.1.1 = k :=
    ae_of_ae_map measurable_fst.aemeasurable (hfst.symm ▸ hper)
  refine ⟨Q, hprob, hfst, hsnd, ?_⟩
  have hsub : {v | ¬ FanFull Φ d ε v.1 v.2} ≤ᵐ[Q]
      {v | ¬ FanNear Φ none D δ v.1 v.2} ∪ (Prod.snd ⁻¹' Gᶜ) := by
    filter_upwards [hperQ] with v hv
    intro hfull
    by_cases hn : FanNear Φ none D δ v.1 v.2
    · right
      intro hg
      exact hfull (hresolve v.2 hg v.1 (hv.symm ▸ hk) hn)
    · exact Or.inl hn
  have hsecond : Q (Prod.snd ⁻¹' Gᶜ) = Φ.law Gᶜ := by
    rw [← hsnd, Measure.map_apply measurable_snd hG.compl]
  calc
    Q {v | ¬ FanFull Φ d ε v.1 v.2} ≤
        Q ({v | ¬ FanNear Φ none D δ v.1 v.2} ∪ (Prod.snd ⁻¹' Gᶜ)) :=
      measure_mono_ae hsub
    _ ≤ Q {v | ¬ FanNear Φ none D δ v.1 v.2} + Q (Prod.snd ⁻¹' Gᶜ) := measure_union_le _ _
    _ ≤ ENNReal.ofReal δ + ENNReal.ofReal η := add_le_add hbad (hsecond ▸ hsmall)
    _ = ENNReal.ofReal (δ + η) := (ENNReal.ofReal_add hδ hη).symm
    _ ≤ ENNReal.ofReal ε := ENNReal.ofReal_le_ofReal herr

#print axioms fanCoupled_of_subsequences
#print axioms fan_sequence
#print axioms coupled_full_of_good
end CriticalFK.P658
