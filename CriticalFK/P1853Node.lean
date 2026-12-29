import CriticalFK.P1853Rim
import CriticalFK.P1863Size
import CriticalFK.P1863Law
import CriticalFK.P231Future
import CriticalFK.P231CallersOf
import CriticalFK.P475Area
import CriticalFK.P192Length
import CriticalFK.P1721Chart

/-! P1853. **What holds for almost every exploration, caller by caller**: the disk has its own area and length (`disks_good`), the scalar field is
the reading of the signed field in the chart (`reads_good`), and the branch from the source to each target is a good node of P231 (`nodes_good`). -/
set_option autoImplicit false
noncomputable section
open Set MeasureTheory ProbabilityTheory Filter Topology IGBlueprint
open scoped ENNReal NNReal Classical
namespace CriticalFK.P1853
open K13 P1832
open P231 (TreeSp treeMix LengthLaw goodEnd goodLen badEnds lenGate slotLen massOf frac TreeFine GoodNode)
open S07 (Node freshTreeUniforms)
open S11 (ComparisonBase CallerEndpoints CallerBirthMarginal)

/-- The base of an exploration, as a sample of S11. -/
def baseOf (D : Data) : ComparisonBase := (alone D.1).1

/-- The kind depends on the number only. -/
theorem kind_const (n : ℕ) (b b' : ComparisonBase) : (S11.slotCaller depth b 0 n).kind = (S11.slotCaller depth b' 0 n).kind := rfl

/-- For a number of kind 0 or 2 the clause is that of S11. -/
theorem birth_of {P : Measure ComparisonBase} {n : ℕ} (h : BirthMarginal P n) (hk : ∀ b, (S11.slotCaller depth b 0 n).kind ≠ 1) :
    CallerBirthMarginal depth P 0 n := by
  have e : {b | S11.Present depth b 0 n ∧ (S11.slotCaller depth b 0 n).kind ≠ 1} = {b | S11.Present depth b 0 n} :=
    Set.ext fun b => and_iff_left (hk b)
  unfold BirthMarginal at h
  rw [e] at h
  exact h

/-- **Transfer for one caller** (`P231.slots_good` for one number, with the ends of K13). -/
theorem slot_good {c : ℝ} (hL : S04.L4_4_limit) (T : TreeSp → Prop) (hT : ∀ ρ, LengthLaw ρ → ∀ᵐ w ∂treeMix ρ c, T w)
    {Λ : Measure Input} [IsProbabilityMeasure Λ] {q : Kernel Input Data} (hq : IsExploration q Λ) (n : ℕ)
    (hP : CallerBirthMarginal depth ((Λ ⊗ₘ q).map fun r => baseOf r.2) 0 n) (j : ℕ) :
    ∀ᵐ r ∂(Λ ⊗ₘ q), present r.2.1 n → (caller r.2.1 n).node.mean * S10.heightGap = c →
      ∀ᵐ u ∂freshTreeUniforms, T ((((quantum r.2.1 n).disk, source r.2.1 n), S11.unitScalar depth (baseOf r.2) 0 n),
        Function.update u ([] : Node) (frac (((quantum r.2.1 n).disk, source r.2.1 n), target r.2.1 n j))) := by
  have := hq.markov
  have mb : Measurable fun r : Input × Data => baseOf r.2 := alone_measurable.comp measurable_snd
  have : IsProbabilityMeasure ((Λ ⊗ₘ q).map fun r => baseOf r.2) := (Measure.isProbabilityMeasure_map_iff mb.aemeasurable).2 inferInstance
  set P := (Λ ⊗ₘ q).map fun r => baseOf r.2 with hPdef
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
  have mD : Measurable fun D : Data => (baseOf D, D.1.2 n) := alone_measurable.prodMk ((measurable_pi_apply n).comp measurable_fst.snd)
  have h1 := P1863.ae_avoid hq n (N := (fun D : Data => (baseOf D, D.1.2 n)) ⁻¹' N) (mD hN) fun d e ρ => by
    have key : S11.callerEndpointLaw (alone (withBase d)).1 0 n {x | (baseOf (withBase d,ρ),x) ∈ N} = 0 := by
      by_cases hb : bad (baseOf (withBase d,ρ)) = 0
      · exact measure_mono_null (fun e he => he.2) hb
      · exact measure_mono_null (fun e he => absurd he.1 hb) measure_empty
    refine Eq.trans (congrArg _ (Set.ext fun x => ?_)) key
    show (baseOf ((d,Function.update e n x),ρ), Function.update e n x n) ∈ N ↔ _
    rw [Function.update_self]
    rfl
  have h0 := P231.slot_null (c := c) hL (P231.measurable_lenGate hS j) (fun z hz => P231.lenGate_full hL hS j hz) hP j
  have h2 : ∀ᵐ b ∂P, b ∈ {b | S11.Present depth b 0 n} → S11.unitScalar depth b 0 n = u' b ∧ ((S11.callerMetadata depth b 0 n).2 = c →
      badEnds j (lenGate c j S) ((b.quantum 0 n).disk, S11.unitScalar depth b 0 n) = 0) := ae_imp_of_ae_restrict (hu.ae_eq_mk.and h0)
  have h3 := hmem _ (P231.ae_goodLen hL hS hρ hS0)
  filter_upwards [h1, ae_of_ae_map mb.aemeasurable (h2.and h3)] with r a1 a2 hs hc
  obtain ⟨b1, b2⟩ := a2.1 hs
  have b4 : 0 < massOf ((baseOf r.2).quantum 0 n).disk ∧ (massOf ((baseOf r.2).quantum 0 n).disk ∈ goodLen c S →
      badEnds j (goodEnd S) (((baseOf r.2).quantum 0 n).disk, S11.unitScalar depth (baseOf r.2) 0 n) = 0) := by
    have hp : IsProbabilityMeasure (P227.endpointLaw (0 : ℂ) (((baseOf r.2).quantum 0 n).disk.2.2 : Measure ℂ)) := P227.endpointLaw_prob _ _
    have h5 := measure_eq_zero_iff_ae_notMem.1 (b2 hc)
    obtain ⟨e, he⟩ := h5.exists
    exact not_not.1 he
  have b5 := b4.2 (a2.2 b4.1)
  have h6 : (((((baseOf r.2).quantum 0 n).disk, (r.2.1.2 n).1), (r.2.1.2 n).2 j), S11.unitScalar depth (baseOf r.2) 0 n) ∈ goodEnd S := by
    by_contra hn
    refine a1 ⟨?_, ?_⟩
    · show badEnds j (goodEnd S) _ = 0
      rw [← b1]; exact b5
    · show _ ∈ (goodEnd S)ᶜ
      rw [← b1]; exact hn
  exact (measure_eq_zero_iff_ae_notMem.1 h6).mono fun u hu => hST _ hu

variable {Λ : Measure Input} [IsProbabilityMeasure Λ] {q : Kernel Input Data}

theorem birth_tour (hq : IsExploration q Λ) (n : ℕ) : BirthMarginal ((Λ ⊗ₘ q).map fun r => baseOf r.2) n := by
  have := hq.markov
  have h2 : (Λ ⊗ₘ q).map Prod.snd = Λ.bind q := Measure.snd_compProd Λ q
  have h1 := hq.charts n
  rwa [← h2, Measure.map_map alone_measurable measurable_snd] at h1

/-- **All branches are good nodes.** -/
theorem nodes_good (hJ : S44.R_jumpNodes) (hq : IsExploration q Λ) (hF : ∀ᵐ r ∂(Λ ⊗ₘ q), P231.Fair r.2.1.1.1) :
    ∀ᵐ r ∂(Λ ⊗ₘ q), ∀ n k, Met r.2.1 n → target r.2.1 n k ∈ S04.boundaryCircle →
      GoodNode ((caller r.2.1 n).node.mean * S10.heightGap) (((quantum r.2.1 n).disk, source r.2.1 n), target r.2.1 n k)
        (S11.unitScalar depth (baseOf r.2) 0 n) := by
  have ht := P460.Q13_trunk_of
  have hl := P460.Q13_loops_of P201.U6_1a_new
  have hm := P460.Q13_meet_of P201.U6_1a_new
  have hu := P462.TourUnique_of ht hl (P461.Q13_slow_of ht hl hm)
  have hN : ∀ c ρ, LengthLaw ρ → ∀ᵐ w ∂treeMix ρ c, TreeFine c w := fun c _ hρ =>
    P231.ae_nodes hJ P158.l44 P192.intrinsic_version_closed P201.U6_1a_new ht P1721.crit_map hu P463.Q13_transport_of hρ c
  have h1 : ∀ᵐ r ∂(Λ ⊗ₘ q), ∀ n k, ∀ z : ℤ, Met r.2.1 n → (caller r.2.1 n).node.mean * S10.heightGap = z * S10.heightGap →
      ∀ᵐ u ∂freshTreeUniforms, TreeFine (z * S10.heightGap) ((((quantum r.2.1 n).disk, source r.2.1 n), S11.unitScalar depth (baseOf r.2) 0 n),
        Function.update u ([] : Node) (frac (((quantum r.2.1 n).disk, source r.2.1 n), target r.2.1 n k))) := by
    refine ae_all_iff.2 fun n => ae_all_iff.2 fun k => ae_all_iff.2 fun z => ?_
    by_cases hk : ∀ b, (S11.slotCaller depth b 0 n).kind ≠ 1
    · exact (slot_good P158.l44 _ (hN _) hq n (birth_of (birth_tour hq n) hk) k).mono fun r hr hn => hr hn.1
    · push Not at hk
      obtain ⟨b,hb⟩ := hk
      exact ae_of_all _ fun r hn => absurd ((kind_const n _ b).trans hb) hn.2
  filter_upwards [h1, hF] with r a f n k hn hk
  obtain ⟨m, t, a', V, hC, e⟩ := P231.slot_at hn.1
  obtain ⟨z,hz⟩ : ∃ z : ℤ, (caller r.2.1 n).node.mean = z := by
    have hp := hC.present
    unfold caller
    rw [e]
    rw [P231.caller_node hC.wall] at hp ⊢
    exact P231.present_int f (P231.occurs_of f hC.wall hC.parity) t a' hp
  have hc : (caller r.2.1 n).node.mean * S10.heightGap = z * S10.heightGap := by rw [hz]
  rw [hc]
  exact P231.end_node hk (a n k z hn hc)

/-- **The scalar field is a reading.** -/
theorem reads_good (hq : IsExploration q Λ) : ∀ᵐ r ∂(Λ ⊗ₘ q), ∀ n, Met r.2.1 n →
    (quantum r.2.1 n).Pulls 0 (caller r.2.1 n).node.field (S11.unitScalar depth (baseOf r.2) 0 n) := by
  have mb : Measurable fun r : Input × Data => baseOf r.2 := alone_measurable.comp measurable_snd
  refine ae_all_iff.2 fun n => ?_
  by_cases hk : ∀ b, (S11.slotCaller depth b 0 n).kind ≠ 1
  · have h := ae_imp_of_ae_restrict (P231.ae_reading (birth_of (birth_tour hq n) hk))
    exact (ae_of_ae_map mb.aemeasurable h).mono fun r hr hn => (hr hn.1).1
  · push Not at hk
    obtain ⟨b,hb⟩ := hk
    exact ae_of_all _ fun r hn => absurd ((kind_const n _ b).trans hb) hn.2

end CriticalFK.P1853
#print axioms CriticalFK.P1853.nodes_good
#print axioms CriticalFK.P1853.reads_good
