import CriticalFK.P1397Average
import CriticalFK.P1397Reader
import CriticalFK.P1261
import CriticalFK.P1263
import CriticalFK.P509Laws
import CriticalFK.P572

/-! P1397: `P577.Gap1`. The lifted law is at most `exp (C (N+1))` times the raw word with
independent uniform candidates; this one bound pays for every residue class of levels. -/
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped ENNReal BigOperators Classical
namespace CriticalFK.P1397
open I01 S08 P577

/-! ### The padded laws, coded -/

theorem pad_map (k : ℕ) (μ : Measure LocatedRecord) :
    (pad μ).map (stageRead k) = padded (μ.map fun z => (z.1, stageCode k z.2)) := by
  have hm : Measurable (stageRead k) := measurable_of_countable _
  have h0 : (Measure.dirac (none : PaddedRecord)).map (stageRead k) = Measure.dirac none :=
    Measure.map_dirac' hm _
  rw [pad, padded, Measure.map_add _ _ hm, Measure.map_smul _ hm.aemeasurable, h0,
    Measure.map_map hm (measurable_of_countable _),
    Measure.map_map (measurable_of_countable _) (measurable_of_countable _),
    Measure.map_apply (measurable_of_countable _) .univ]
  rfl

theorem averageLaw_map (k : ℕ) (L : Finset ℤ) (μ : ℤ → Measure PassageRecord) :
    (averageLaw L μ).map (fun z => (z.1, stageCode k z.2)) =
      avg L fun i => (μ i).map (stageCode k) := by
  have hm : Measurable fun z : LocatedRecord => (z.1, stageCode k z.2) := measurable_of_countable _
  have hsum : ∀ ν : ℤ → Measure LocatedRecord,
      (∑ i ∈ L, ν i).map (fun z => (z.1, stageCode k z.2)) =
        ∑ i ∈ L, (ν i).map (fun z => (z.1, stageCode k z.2)) := fun ν => by
    refine Measure.ext fun A hA => ?_
    rw [Measure.map_apply hm hA, Measure.finsetSum_apply, Measure.finsetSum_apply]
    exact Finset.sum_congr rfl fun i _ => (Measure.map_apply hm hA).symm
  rw [averageLaw, avg, Measure.map_smul _ hm.aemeasurable, hsum]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Measure.map_map hm (measurable_of_countable _),
    Measure.map_map (measurable_of_countable _) (measurable_of_countable _)]
  rfl

/-! ### One density bound for the whole word -/

/-- The raw letters of the main segment and the addresses. -/
def reading {d : ℕ} (p : ℕ) (x : HelperSample × (Fin d → ℤ)) :
    (Fin (F14.segmentBudget p) → RawMove) × (Fin d → ℤ) :=
  (fun i => x.1.main.increment i, x.2)

variable {c : S20.ScaleParameters} {buffers : S19.Buffers} {s : ℕ → S20.LargeParameters}
  {interval : ℕ → ℕ}

theorem event_pos (hf : PersistentFailure c buffers s interval) (n : ℕ) :
    ENNReal.ofReal (Real.exp (-c.failureExponent * (s n).N)) ≤ helperLaw c.moment (s n).p
      (S20.liftEvent c (helperExperiment c buffers s interval) n) := by
  have h := hf n
  rwa [← P574.helper_marginal c.moment (s n).p,
    Measure.map_apply (measurable_of_countable _) .of_discrete] at h

theorem candidates_nonempty (hf : PersistentFailure c buffers s interval) (n : ℕ) :
    (mainCandidates c (s n) (interval n)).Nonempty := by
  obtain ⟨x, hx⟩ := nonempty_of_measure_ne_zero
    ((ENNReal.ofReal_pos.2 (Real.exp_pos _)).trans_le (event_pos hf n)).ne'
  have h1 : (0 : ℝ) < (mainBad c buffers (s n) (interval n) x.main).card :=
    (Real.exp_pos _).trans hx
  exact (Finset.card_pos.1 (by exact_mod_cast h1)).mono (mainBad_candidates _ _ _ _ _)

theorem density_bound (hs : S20.AdmissibleSequence c s)
    (hf : PersistentFailure c buffers s interval) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ n in atTop,
      (S20.liftedLaw c (helperExperiment c buffers s interval) n).map (reading (s n).p) ≤
        ENNReal.ofReal (Real.exp (C * ((s n).N + 1))) •
          (rawWord (F14.segmentBudget (s n).p)).prod
            (S20.tupleUniform (mainCandidates c (s n) (interval n)) c.moment) := by
  obtain ⟨p₀, C₀, hC₀, hdom⟩ := P509.MainRawDomination_of
  obtain ⟨C, hC, hb⟩ := P1261.constants_le (f := c.failureExponent) (b := c.exponents.b - 1)
    (C₁ := 3) (by norm_num) hC₀ c.moment
  have hb1 : 1 ≤ c.exponents.b := (P398.valid_facts hs.1).2.1.le
  refine ⟨C, hC, ?_⟩
  filter_upwards [hs.2.2.1.eventually_ge_atTop p₀] with n hn
  have hprob : IsProbabilityMeasure (helperLaw c.moment (s n).p) :=
    P572.helper_prob _ _
  have hlift := P1261.lift_le (P := helperLaw c.moment (s n).p)
    (E := S20.liftEvent c (helperExperiment c buffers s interval) n) .of_discrete
    (bad := fun z => mainBad c buffers (s n) (interval n) z.main) (fun _ => .of_discrete)
    (fun z => mainBad_candidates _ _ _ _ z.main) (fun x hx => Finset.card_pos.mp (by
      exact_mod_cast (Real.exp_pos _).trans hx)) c.moment
  have hc := hb (s n).N _ _ (P509.candidate_card c (s n) (interval n) hb1) (event_pos hf n)
  set q := (helperLaw c.moment (s n).p
    (S20.liftEvent c (helperExperiment c buffers s interval) n))⁻¹ *
      ((mainCandidates c (s n) (interval n)).card : ℝ≥0∞) ^ c.moment
  set τ := S20.tupleUniform (mainCandidates c (s n) (interval n)) c.moment
  let g : HelperSample → (Fin (F14.segmentBudget (s n).p) → RawMove) :=
    fun z i => z.main.increment i
  have hg : Measurable g := measurable_of_countable _
  have hraw : (helperLaw c.moment (s n).p).map g ≤ C₀ • rawWord (F14.segmentBudget (s n).p) := by
    have h := hdom (s n).p hn
    rwa [← P574.helper_marginal c.moment (s n).p,
      Measure.map_map (measurable_of_countable _) (measurable_of_countable _)] at h
  have hG : Measurable (Prod.map g (id : (Fin c.moment → ℤ) → _)) := hg.prodMap measurable_id
  calc _ ≤ (q • (helperLaw c.moment (s n).p).prod τ).map (Prod.map g id) :=
        Measure.map_mono hlift hG
    _ = q • ((helperLaw c.moment (s n).p).map g).prod τ := by
        rw [Measure.map_smul _ hG.aemeasurable, ← Measure.map_prod_map _ _ hg measurable_id,
          Measure.map_id]
    _ ≤ q • (C₀ • rawWord (F14.segmentBudget (s n).p)).prod τ := by gcongr
    _ = (q * C₀) • (rawWord (F14.segmentBudget (s n).p)).prod τ := by
        rw [Measure.prod_smul_left, smul_smul]
    _ ≤ _ := by gcongr

/-! ### Independence of the levels in one residue class -/

theorem class_product {d b m : ℕ} (hm : 0 < m) (e : PassageCase) (a : Fin d) (r P : ℤ → ℝ)
    (hr : ∀ i, 0 ≤ r i) (cand : Finset ℤ) (hc : cand.Nonempty) (S : Finset ℤ)
    (hS : ∀ i ∈ S, ∀ j ∈ S, i % (m : ℤ) = j % (m : ℤ))
    (hin : ∀ i, innerCut e (r i) ≤ outerCut e (r i) true)
    (hroom : ∀ i ∈ S, ∀ t ∈ cand, outerCut e (r i) false ≤ t.toNat ∧
      t.toNat + outerCut e (r i) true ≤ b)
    (hsep : ∀ i j : ℤ, i + m ≤ j → reach e * r j ≤ e.regime.eta * r i) (φ : ℤ → ℕ → ℝ≥0∞) :
    ∫⁻ w, ∏ i ∈ S, φ i (countableCode (mainRead e (r i) (w.2 a) w.1))
        ∂(rawWord b).prod (S20.tupleUniform cand d) =
      ∏ i ∈ S, ∫⁻ y, φ i y ∂(referenceRecord e (r i) (P i)).map (stageCode 0) := by
  have := P395.tupleUniform_prob hc d
  rw [lintegral_prod_symm' _ (measurable_of_countable _)]
  have hpt : ∀ᵐ t ∂S20.tupleUniform cand d,
      ∫⁻ w, ∏ i ∈ S, φ i (countableCode (mainRead e (r i) (t a) w)) ∂rawWord b =
        ∏ i ∈ S, ∫⁻ y, φ i y ∂(referenceRecord e (r i) (P i)).map (stageCode 0) := by
    filter_upwards [P1263.tuple_mem cand d] with t ht
    have hdis : ∀ i ∈ S, ∀ j ∈ S, i ≠ j →
        Disjoint (mainIndices b e (r i) (t a)) (mainIndices b e (r j) (t a)) := by
      intro i hi j hj hne
      obtain ⟨k, hk⟩ := Int.ModEq.dvd (hS i hi j hj)
      have hm' : (0 : ℤ) < m := by exact_mod_cast hm
      rcases lt_trichotomy k 0 with h0 | h0 | h0
      · exact (indices_disjoint b e (hr i) (t a) (hsep j i (by nlinarith))
          (hroom j hj _ (ht a)).1).symm
      · subst h0; exact absurd (by linarith) hne
      · exact indices_disjoint b e (hr j) (t a) (hsep i j (by nlinarith)) (hroom i hi _ (ht a)).1
    have h := lintegral_prod_disjoint
      (fun _ : Fin b => rawMoveLaw S03.cStar S03.f S03.gTilde) S
      (fun i w => φ i (countableCode (mainRead e (r i) (t a) w)))
      (fun i => mainIndices b e (r i) (t a))
      (fun i hi v w hvw => by
        simp only [mainRead_depends e (r i) (t a) (hroom i hi _ (ht a)).1 v w hvw]) hdis
    refine h.trans (Finset.prod_congr rfl fun i hi => ?_)
    have hl := mainRead_law (b := b) e (r i) (P i) (t a) (hroom i hi _ (ht a)).1
      (hroom i hi _ (ht a)).2 (hin i)
    have e1 : (referenceRecord e (r i) (P i)).map (stageCode 0) =
        (rawWord b).map (fun w => countableCode (mainRead e (r i) (t a) w)) := by
      have : (stageCode 0) = countableCode ∘ mainWords := rfl
      rw [this, ← Measure.map_map (measurable_of_countable _) (measurable_of_countable _), ← hl,
        Measure.map_map (measurable_of_countable _) (measurable_of_countable _)]
      rfl
    rw [e1, lintegral_map (measurable_of_countable _) (measurable_of_countable _)]
    rfl
  rw [lintegral_congr_ae hpt, lintegral_const, measure_univ, mul_one]

end CriticalFK.P1397
