import CriticalFK.P1863Mix
import CriticalFK.P1863Size

/-! P1863, part 5: all callers of almost every exploration are good. -/
noncomputable section
open Set MeasureTheory ProbabilityTheory Filter Topology IGBlueprint
open scoped ENNReal NNReal Classical
namespace CriticalFK.P1863
open I01 P704 K13 P1832
open S07 (CutSample cutReadout branchPath freshMarked signedSample)
open S44 (cutLaw cutMix SplitLaw critLaw levelLaw)
open P475 (un mkd)

/-- The critical cut of the caller n towards its target k. -/
def seen (σ : Slice) (n k : ℕ) : CutSample :=
  cutAt k (metaOf n (alone σ).1) (quantum σ n) (S11.unitScalar depth (alone σ).1 0 n) (σ.2 n)

theorem branch_seen (σ : Slice) (n k : ℕ) : branchOf σ n k = cutReadout 2 (seen σ n k) := rfl

variable {Λ : Measure Input} [IsProbabilityMeasure Λ] {q : Kernel Input Data}

theorem base_measurable : Measurable fun d : Base => (alone (withBase d)).1 :=
  alone_measurable.comp (f := fun d : Base => ((withBase d,default) : Data)) (by unfold withBase; fun_prop)

theorem ends_prob' (Q : S11.QuantumChart) : IsProbabilityMeasure (P227.endpointLaw (0 : ℂ) (Q.disk.2.2 : Measure ℂ)) := P227.endpointLaw_prob _ _

/-- **The cut of a caller has a measurable version**, and it has all the properties of almost every critical cut. -/
theorem exists_version (hq : IsExploration q Λ) (n k : ℕ) {p : CutSample → Prop}
    (hp : ∀ ρ : Measure ℝ, IsFiniteMeasure ρ → (∀ᵐ l ∂ρ, 0 < l) → ∀ᵐ c ∂cutsOf ρ, p c) :
    ∃ Y : Base × S11.CallerEndpoints → CutSample, Measurable Y ∧
      ∀ᵐ r ∂(Λ ⊗ₘ q), Met r.2.1 n → seen r.2.1 n k = Y (r.2.1.1,r.2.1.2 n) ∧ p (seen r.2.1 n k) := by
  have := hq.markov
  set P : Measure S11.ComparisonBase := (Λ.bind q).map fun D => (alone D.1).1 with hPdef
  have hs : (Λ ⊗ₘ q).map Prod.snd = Λ.bind q := Measure.snd_compProd Λ q
  have : IsFiniteMeasure (Λ.bind q) := by rw [← hs]; infer_instance
  have hB : BirthMarginal P n := hq.charts n
  let N : Set CutSample := toMeasurable (cutsOf (lenLaw P n)) {c | ¬ p c}
  have hN : MeasurableSet N := measurableSet_toMeasurable _ _
  have hN0 : cutsOf (lenLaw P n) N = 0 := by
    rw [measure_toMeasurable]; exact ae_iff.1 (hp _ inferInstance (lenLaw_pos hB))
  have h1 := ae_cut hB k hN hN0
  have hm := hB.1
  have hu := hB.2.1
  let Y : Base × S11.CallerEndpoints → CutSample := fun x =>
    cutAt k (hm.mk _ (alone (withBase x.1)).1) (quantum (withBase x.1) n) (hu.mk _ (alone (withBase x.1)).1) x.2
  have mb : Measurable fun x : Base × S11.CallerEndpoints => (alone (withBase x.1)).1 := base_measurable.comp measurable_fst
  have mx : Measurable fun d : Base => ((((hm.mk _ (alone (withBase d)).1),quantum (withBase d) n),hu.mk _ (alone (withBase d)).1) :
      (S11.CallerMetadata × S11.QuantumChart) × Fld dWin) :=
    ((hm.measurable_mk.comp base_measurable).prodMk (quantum_measurable n)).prodMk (hu.measurable_mk.comp base_measurable)
  have hY : Measurable Y := (measurable_cutAt k).comp ((mx.comp measurable_fst).prodMk measurable_snd)
  refine ⟨Y, hY, ?_⟩
  let N' : Set Data := {D | badMass k N ((hm.mk _ (alone (withBase D.1.1)).1,quantum (withBase D.1.1) n),hu.mk _ (alone (withBase D.1.1)).1) = 0 ∧
    Y (D.1.1,D.1.2 n) ∈ N}
  have hN' : MeasurableSet N' := (((measurable_badMass k hN).comp (mx.comp measurable_fst.fst)) (measurableSet_singleton 0)).inter
    ((hY.comp (measurable_fst.fst.prodMk ((measurable_pi_apply n).comp measurable_fst.snd))) hN)
  have h2 := ae_avoid hq n hN' fun d e ρ => by
    by_cases hb : badMass k N ((hm.mk _ (alone (withBase d)).1,quantum (withBase d) n),hu.mk _ (alone (withBase d)).1) = 0
    · refine measure_mono_null (fun x hx => ?_) hb
      have h3 : Y (d,Function.update e n x n) ∈ N := hx.2
      rw [Function.update_self] at h3; exact h3
    · exact measure_mono_null (fun x hx => absurd hx.1 hb) measure_empty
  have h3 : ∀ᵐ b ∂P, b ∈ metSet n → metaOf n b = hm.mk _ b ∧ S11.unitScalar depth b 0 n = hu.mk _ b ∧
      badMass k N ((metaOf n b,b.quantum 0 n),S11.unitScalar depth b 0 n) = 0 :=
    ae_imp_of_ae_restrict (hm.ae_eq_mk.and (hu.ae_eq_mk.and h1))
  have h4 : ∀ᵐ r ∂(Λ ⊗ₘ q), (alone r.2.1).1 ∈ metSet n → metaOf n (alone r.2.1).1 = hm.mk _ (alone r.2.1).1 ∧
      S11.unitScalar depth (alone r.2.1).1 0 n = hu.mk _ (alone r.2.1).1 ∧
      badMass k N ((metaOf n (alone r.2.1).1,(alone r.2.1).1.quantum 0 n),S11.unitScalar depth (alone r.2.1).1 0 n) = 0 := by
    have h5 := ae_of_ae_map alone_measurable.aemeasurable h3
    rw [← hs] at h5
    exact ae_of_ae_map measurable_snd.aemeasurable h5
  filter_upwards [h2, h4] with r a b hr
  obtain ⟨b1, b2, b3⟩ := b hr
  have e : seen r.2.1 n k = Y (r.2.1.1,r.2.1.2 n) := by
    show cutAt k (metaOf n (alone r.2.1).1) (quantum r.2.1 n) (S11.unitScalar depth (alone r.2.1).1 0 n) (r.2.1.2 n) = _
    rw [b1, b2]; rfl
  refine ⟨e, ?_⟩
  by_contra hn
  refine a ⟨?_, ?_⟩
  · rw [b1, b2] at b3; exact b3
  · rw [← e]; exact subset_toMeasurable _ _ hn

/-- Good cuts with regular disks. -/
structure Fair (c : CutSample) : Prop where
  cut : GoodCut c
  disk : P475.OA c.1.1
  marks : P112.Marks c.1
  gen : P106.Gen c.2

theorem ae_fair (h5 : S44.P5_3) (hl : S44.Q13_loops) (hm : S44.Q13_meet) (hd : S44.Q13_dense) (hc : S44.Q17_clock)
    (ρ : Measure ℝ) (_ : IsFiniteMeasure ρ) (hρ : ∀ᵐ l ∂ρ, 0 < l) : ∀ᵐ c ∂cutsOf ρ, Fair c := by
  have := S44.critLaw_prob
  have h1 : ∀ᵐ c ∂cutsOf ρ, GoodCut c := P475.ae_mixed hρ fun σ hσ => ae_goodCut h5 hl hm hd hc hσ
  have h2 : ∀ᵐ d ∂mkd (ρ.bind (S05.K 2)), P475.OA d.1 := by
    have e : (mkd (ρ.bind (S05.K 2))).map Prod.fst = ρ.bind (S05.K 2) := by
      unfold P475.mkd
      rw [Measure.map_map measurable_fst P229.measurable_fresh]
      show ((ρ.bind (S05.K 2)).prod un).map Prod.fst = _
      rw [Measure.map_fst_prod, measure_univ, one_smul]
    have h := P475.ae_OA_bind hρ
    rw [← e] at h
    exact ae_of_ae_map measurable_fst.aemeasurable h
  have h3 := P475.mkd_marks (P475.ae_OK_bind hρ)
  filter_upwards [h1, Measure.quasiMeasurePreserving_fst.ae (h2.and h3),
    Measure.quasiMeasurePreserving_snd.ae (S44.critLaw_gen (P474.critMap_exists_of h5))] with c a b g using ⟨a, b.1, b.2, g⟩

end CriticalFK.P1863
