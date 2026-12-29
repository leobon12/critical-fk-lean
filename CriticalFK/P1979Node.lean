import CriticalFK.P1945Node

/-! P1979: **the clause `nodes` for any law of a scene with the clause `birth`** (`nodes_law`): the proof of `P1945.nodes_law`, which uses of the scene only what stands in
`NodeIn`. -/
set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped ENNReal NNReal Classical
namespace CriticalFK.P1979
open P1854
open K13 (depth)
open P1945 (prod_avoid mean_int FieldOK)
open P231 (TreeSp treeMix LengthLaw goodEnd goodLen badEnds lenGate slotLen massOf frac TreeFine GoodNode)
open S07 (Node freshTreeUniforms)
open S11 (ComparisonBase CallerEndpoints CallerBirthMarginal)

/-- What the proof uses of the law of the scene. -/
structure NodeIn (Λ : Measure Scene) : Prop where
  prob : IsProbabilityMeasure Λ
  picks : ∀ n, AEMeasurable (fun p : Scene × Tapes => pick p.1 p.2 n) (Λ.prod tapesLaw)
  pair : AEMeasurable (fun p : Scene × Tapes => pairBase p.1 p.2) (Λ.prod tapesLaw)
  birth : ∀ n, K13.BirthMarginal ((Λ.prod tapesLaw).map fun p => pairBase p.1 p.2) n
  field : ∀ᵐ p ∂Λ.prod tapesLaw, FieldOK p.1.field

section
variable {Λ : Measure Scene} (H : NodeIn Λ)
include H

/-- The ends of the caller n. -/
def endAt (n : ℕ) (q : (Scene × Tapes) × Numbers) : CallerEndpoints := endsOf (pick q.1.1 q.1.2 n).disk.2.2 (q.2 n)

theorem endAt_meas (n : ℕ) : AEMeasurable (endAt n) ((Λ.prod tapesLaw).prod numbersLaw) := by
  have := H.prob
  have h3 : AEMeasurable (fun q : (Scene × Tapes) × Numbers => (pick q.1.1 q.1.2 n).disk.2.2) ((Λ.prod tapesLaw).prod numbersLaw) :=
    (P231.measurable_disk.snd.snd.comp_aemeasurable (H.picks n)).comp_quasiMeasurePreserving Measure.quasiMeasurePreserving_fst
  exact ends_meas.comp_aemeasurable (h3.prodMk ((measurable_pi_apply n).comp measurable_snd).aemeasurable)

/-- **The ends avoid what is null for their law.** -/
theorem ends_avoid (hr : ∀ᵐ p ∂Λ.prod tapesLaw, ∀ n, P1853.GoodRim (pick p.1 p.2 n).disk.2.2 ∨ ((pick p.1 p.2 n).disk.2.2 : Measure ℂ) = 0) (n : ℕ)
    {N : Set (ComparisonBase × CallerEndpoints)} (mN : MeasurableSet N) (h : ∀ b, S11.callerEndpointLaw b 0 n {x | (b,x) ∈ N} = 0) :
    ∀ᵐ q ∂(Λ.prod tapesLaw).prod numbersLaw, (pairBase q.1.1 q.1.2,endAt n q) ∉ N := by
  have := H.prob
  refine prod_avoid (F := fun q : (Scene × Tapes) × Numbers => (pairBase q.1.1 q.1.2,endAt n q))
    (((H.pair).comp_quasiMeasurePreserving Measure.quasiMeasurePreserving_fst).prodMk (endAt_meas H n)) mN ?_
  filter_upwards [hr] with p hp
  have e1 : numbersLaw.map (fun x : Numbers => x n) = markLaw := (measurePreserving_eval_infinitePi (fun _ : ℕ => markLaw) n).map_eq
  have e2 : numbersLaw.map (fun x : Numbers => endsOf (pick p.1 p.2 n).disk.2.2 (x n)) = S11.callerEndpointLaw (pairBase p.1 p.2) 0 n := by
    refine Eq.trans ?_ (endsOf_law (hp n))
    rw [← e1, Measure.map_map (endsOf_meas _) (measurable_pi_apply n)]
    rfl
  have h2 := measure_eq_zero_iff_ae_notMem.1 (h (pairBase p.1 p.2))
  rw [← e2] at h2
  exact ae_of_ae_map ((endsOf_meas _).comp (measurable_pi_apply n)).aemeasurable h2

theorem slot_good {c : ℝ} (hL : S04.L4_4_limit) (T : TreeSp → Prop) (hT : ∀ ρ, LengthLaw ρ → ∀ᵐ w ∂treeMix ρ c, T w)
    (hr : ∀ᵐ p ∂Λ.prod tapesLaw, ∀ n, P1853.GoodRim (pick p.1 p.2 n).disk.2.2 ∨ ((pick p.1 p.2 n).disk.2.2 : Measure ℂ) = 0) (n : ℕ)
    (hP : CallerBirthMarginal depth ((Λ.prod tapesLaw).map fun p => pairBase p.1 p.2) 0 n) (j : ℕ) :
    ∀ᵐ q ∂(Λ.prod tapesLaw).prod numbersLaw, K13.present q.1.1.bare n → (K13.caller q.1.1.bare n).node.mean * S10.heightGap = c →
      ∀ᵐ u ∂freshTreeUniforms, T ((((pick q.1.1 q.1.2 n).disk, (endAt n q).1), S11.unitScalar depth (pairBase q.1.1 q.1.2) 0 n),
        Function.update u ([] : Node) (frac (((pick q.1.1 q.1.2 n).disk, (endAt n q).1), (endAt n q).2 j))) := by
  have := H.prob
  have mb := H.pair
  have : IsProbabilityMeasure ((Λ.prod tapesLaw).map fun p => pairBase p.1 p.2) := (Measure.isProbabilityMeasure_map_iff mb).2 inferInstance
  set P := (Λ.prod tapesLaw).map fun p => pairBase p.1 p.2 with hPdef
  obtain ⟨hρ, hmem⟩ := P231.slotLen_law (P := P) 0 n
  let S : Set TreeSp := toMeasurable (treeMix (slotLen P 0 n) c) {w | ¬ T w}
  have hS : MeasurableSet S := measurableSet_toMeasurable _ _
  have hS0 : treeMix (slotLen P 0 n) c S = 0 := by rw [measure_toMeasurable]; exact hT _ hρ
  have hST : ∀ w, w ∉ S → T w := fun w hw => by_contra fun h => hw (subset_toMeasurable _ _ h)
  have hG := P231.measurable_goodEnd hS
  obtain ⟨hm, hu, -, -⟩ := id hP
  have hQ : Measurable fun b : ComparisonBase => b.quantum 0 n := P227.measurable_quantum 0 n
  let u' := hu.mk
  let bad : ComparisonBase → ℝ≥0∞ := fun b => badEnds j (goodEnd S) ((b.quantum 0 n).disk, u' b)
  have hbad : Measurable bad := (P231.measurable_badEnds j hG).comp ((P231.measurable_disk.comp hQ).prodMk hu.measurable_mk)
  let N : Set (ComparisonBase × CallerEndpoints) :=
    {p | bad p.1 = 0 ∧ ((((p.1.quantum 0 n).disk, p.2.1), p.2.2 j), u' p.1) ∈ (goodEnd S)ᶜ}
  have hmap : Measurable fun p : ComparisonBase × CallerEndpoints =>
      (((((p.1.quantum 0 n).disk, p.2.1), p.2.2 j), u' p.1) : S05.MarkedD × Fld dWin) :=
    (((P231.measurable_disk.comp (hQ.comp measurable_fst)).prodMk measurable_snd.fst).prodMk
      ((measurable_pi_apply j).comp measurable_snd.snd)).prodMk (hu.measurable_mk.comp measurable_fst)
  have hN : MeasurableSet N := ((hbad.comp measurable_fst) (measurableSet_singleton 0)).inter (hmap hG.compl)
  have h1 := ends_avoid H hr n hN fun b => by
    by_cases hb : bad b = 0
    · exact measure_mono_null (fun e he => he.2) hb
    · exact measure_mono_null (fun e he => absurd he.1 hb) measure_empty
  have h0 := P231.slot_null (c := c) hL (P231.measurable_lenGate hS j) (fun z hz => P231.lenGate_full hL hS j hz) hP j
  have h2 : ∀ᵐ b ∂P, b ∈ {b | S11.Present depth b 0 n} → S11.unitScalar depth b 0 n = u' b ∧ ((S11.callerMetadata depth b 0 n).2 = c →
      badEnds j (lenGate c j S) ((b.quantum 0 n).disk, S11.unitScalar depth b 0 n) = 0) := ae_imp_of_ae_restrict (hu.ae_eq_mk.and h0)
  have h3 := hmem _ (P231.ae_goodLen hL hS hρ hS0)
  have h4 := Measure.quasiMeasurePreserving_fst (μ := Λ.prod tapesLaw) (ν := numbersLaw) |>.ae (ae_of_ae_map mb (h2.and h3))
  filter_upwards [h1, h4] with q a1 a2 hs hc
  obtain ⟨b1, b2⟩ := a2.1 hs
  have b4 : 0 < massOf ((pairBase q.1.1 q.1.2).quantum 0 n).disk ∧ (massOf ((pairBase q.1.1 q.1.2).quantum 0 n).disk ∈ goodLen c S →
      badEnds j (goodEnd S) (((pairBase q.1.1 q.1.2).quantum 0 n).disk, S11.unitScalar depth (pairBase q.1.1 q.1.2) 0 n) = 0) := by
    have hp : IsProbabilityMeasure (P227.endpointLaw (0 : ℂ) (((pairBase q.1.1 q.1.2).quantum 0 n).disk.2.2 : Measure ℂ)) := P227.endpointLaw_prob _ _
    have h5 := measure_eq_zero_iff_ae_notMem.1 (b2 hc)
    obtain ⟨e, he⟩ := h5.exists
    exact not_not.1 he
  have b5 := b4.2 (a2.2 b4.1)
  have h6 : (((((pairBase q.1.1 q.1.2).quantum 0 n).disk, (endAt n q).1), (endAt n q).2 j), S11.unitScalar depth (pairBase q.1.1 q.1.2) 0 n) ∈ goodEnd S := by
    by_contra hn
    refine a1 ⟨?_, ?_⟩
    · show badEnds j (goodEnd S) _ = 0
      rw [← b1]; exact b5
    · show _ ∈ (goodEnd S)ᶜ
      rw [← b1]; exact hn
  exact (measure_eq_zero_iff_ae_notMem.1 h6).mono fun u hu => hST _ hu

/-- **The clause `nodes`.** -/
theorem nodes_law (hJ : S44.R_jumpNodes) :
    ∀ᵐ q ∂(Λ.prod tapesLaw).prod numbersLaw, let D := dataOf q.1.1 q.1.2 q.2 pole
      ∀ n k, K13.Met D.1 n → GoodNode ((K13.caller D.1 n).node.mean * S10.heightGap)
        (((K13.quantum D.1 n).disk,K13.source D.1 n),K13.target D.1 n k) (S11.unitScalar K13.depth (K13.alone D.1).1 0 n) := by
  have := H.prob
  have ht := P460.Q13_trunk_of
  have hl := P460.Q13_loops_of P201.U6_1a_new
  have hm := P460.Q13_meet_of P201.U6_1a_new
  have hu := P462.TourUnique_of ht hl (P461.Q13_slow_of ht hl hm)
  have hF : ∀ c ρ, LengthLaw ρ → ∀ᵐ w ∂treeMix ρ c, TreeFine c w := fun c _ hρ =>
    P231.ae_nodes hJ P158.l44 P192.intrinsic_version_closed P201.U6_1a_new ht P1721.crit_map hu P463.Q13_transport_of hρ c
  have hg : ∀ᵐ p ∂Λ.prod tapesLaw, ∀ n, K13.Met p.1.bare n → P1863.GoodDisk (pick p.1 p.2 n).disk :=
    ae_all_iff.2 fun n => (ae_of_ae_map (H.pair) (P1853.disks_good (H.birth n))).mono fun _ hp h => hp h
  have hr : ∀ᵐ p ∂Λ.prod tapesLaw, ∀ n, P1853.GoodRim (pick p.1 p.2 n).disk.2.2 ∨ ((pick p.1 p.2 n).disk.2.2 : Measure ℂ) = 0 :=
    hg.mono fun p hp n => pick_rim hp n
  have h1 : ∀ᵐ q ∂(Λ.prod tapesLaw).prod numbersLaw, ∀ n k, ∀ z : ℤ, K13.Met q.1.1.bare n → (K13.caller q.1.1.bare n).node.mean * S10.heightGap = z * S10.heightGap →
      ∀ᵐ u ∂freshTreeUniforms, TreeFine (z * S10.heightGap) ((((pick q.1.1 q.1.2 n).disk, (endAt n q).1), S11.unitScalar depth (pairBase q.1.1 q.1.2) 0 n),
        Function.update u ([] : Node) (frac (((pick q.1.1 q.1.2 n).disk, (endAt n q).1), (endAt n q).2 k))) := by
    refine ae_all_iff.2 fun n => ae_all_iff.2 fun k => ae_all_iff.2 fun z => ?_
    by_cases hk : ∀ b, (S11.slotCaller depth b 0 n).kind ≠ 1
    · exact (slot_good H P158.l44 _ (hF _) hr n (P1853.birth_of (H.birth n) hk) k).mono fun q hq hn => hq hn.1
    · push Not at hk
      obtain ⟨b,hb⟩ := hk
      exact ae_of_all _ fun q hn => absurd ((P1853.kind_const n _ b).trans hb) hn.2
  have p1 : Measure.QuasiMeasurePreserving Prod.fst ((Λ.prod tapesLaw).prod numbersLaw) (Λ.prod tapesLaw) := Measure.quasiMeasurePreserving_fst
  filter_upwards [h1, p1.ae H.field, p1.ae hg] with q a g d
  intro D n k hn
  have hn' : K13.Met q.1.1.bare n := hn
  obtain ⟨z, hz⟩ := mean_int g hn'
  have hc : (K13.caller q.1.1.bare n).node.mean * S10.heightGap = z * S10.heightGap := by rw [hz]
  have hy : (endAt n q).2 k ∈ S04.boundaryCircle := by
    have g1 : P1853.GoodRim (pick q.1.1 q.1.2 n).disk.2.2 := good_rim (d n hn')
    have e : endAt n q = (S04.boundaryLabel (pick q.1.1 q.1.2 n).disk.2.2 1 (q.2 n 0),fun j => S04.boundaryLabel (pick q.1.1 q.1.2 n).disk.2.2 1 (q.2 n (j+1))) := ite_eq_left g1
    rw [e]
    exact P184.label_mem _ P1853.one_mem _
  have r := P231.end_node hy (a n k z hn' hc)
  rw [← hc] at r
  exact r
end

end CriticalFK.P1979
