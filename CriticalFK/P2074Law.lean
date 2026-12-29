import CriticalFK.P2074Window
import CriticalFK.P227PairAe
import CriticalFK.P1860Nice
import CriticalFK.P1853Seen
import CriticalFK.P1628

/-! P2074, the part about the law: two random explorations D and E on one probability space, each of which avoids the null sets of an exploration,
have P6.13 for all their paths (`pairs_ae`). Nothing is asked about the joint law of D and E. -/
set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped ENNReal NNReal Classical
namespace CriticalFK.P2074
open K13 S11

variable {Λ : Measure Input} [IsProbabilityMeasure Λ] {q : Kernel Input Data}

/-- Base and two ends of the path (n,j). -/
def ends (n j : ℕ) (D : Data) : ComparisonBase × (ℂ × ℂ) := ((alone D.1).1, source D.1 n, target D.1 n j)

theorem ends_measurable (n j : ℕ) : Measurable (ends n j) :=
  alone_measurable.prodMk ((((measurable_pi_apply n).comp measurable_fst.snd).fst).prodMk
    ((measurable_pi_apply j).comp ((measurable_pi_apply n).comp measurable_fst.snd).snd))

/-- The random exploration D avoids the null sets of the explorations of q. -/
def Avoids (q : Kernel Input Data) (Λ : Measure Input) {Z : Type} [MeasurableSpace Z] (R : Measure Z) (D : Z → Data) : Prop :=
  ∀ p : Data → Prop, (∀ᵐ r ∂(Λ ⊗ₘ q), p r.2) → ∀ᵐ z ∂ R, p (D z)

variable {Z : Type} [MeasurableSpace Z] {R : Measure Z} {D E : Z → Data}

/-- To be met is an event, up to a null set. -/
theorem met_null (hC : S02.CLE4SphereLaw) (h6 : S10.P6_1) (hΛ : OnSphere Λ) (hq : IsExploration q Λ) (hD : Measurable D) (aD : Avoids q Λ R D) (n : ℕ) :
    NullMeasurableSet {z | Met (D z).1 n} R := by
  have h1 := P201.U6_1a_new
  obtain ⟨L, hL, hLg⟩ := P223.exists_liftFamily h6.1 h6.2.1 (P1628.U6_1f_measurability_of h6.1)
  by_cases hk : ∃ b₀ : ComparisonBase, (slotCaller depth b₀ 0 n).kind ≠ 1
  swap
  · have e : {z | Met (D z).1 n} = ∅ := eq_empty_of_forall_notMem fun z hz => hk ⟨_, hz.2⟩
    rw [e]; exact nullMeasurableSet_empty
  obtain ⟨b₀, hk⟩ := hk
  have hm : MeasurableSet {z | P223.Prs depth L (alone (D z).1).1 (0, n)} :=
    (alone_measurable.comp hD) (P223.meas_prs (d := depth) h1.1.2 h6.2.1 hL (0, n))
  have hG := aD (fun D => P223.GoodB L (alone D.1).1)
    ((P1853.field_ae hC h6 ((P223.ae_goodJ h1 h6.1 h6.2.1).and hLg) hΛ hq).mono fun r hr => ⟨fun _ => hr.1, fun _ => hr.2⟩)
  refine hm.nullMeasurableSet.congr ?_
  filter_upwards [hG] with z hz
  refine propext ⟨fun h => ⟨(P223.present_iff hz (0, n)).2 h, fun h1 => hk ((P1860.kind_iff depth _ b₀ 0 n).1 h1)⟩, fun h => (P223.present_iff hz (0, n)).1 h.1⟩

/-- The paths avoid the null sets of the slot. -/
theorem ends_null (hq : IsExploration q Λ) (aD : Avoids q Λ R D) (n j : ℕ) {N : Set (ComparisonBase × (ℂ × ℂ))} (hN : MeasurableSet N)
    (h0 : P227.slotLaw depth ((Λ ⊗ₘ q).map fun r => (alone r.2.1).1) 0 n N = 0) : ∀ᵐ z ∂ R, Met (D z).1 n → ends n j (D z) ∉ N := by
  have := hq.markov
  have hP : IsProbabilityMeasure ((Λ ⊗ₘ q).map fun r => (alone r.2.1).1) :=
    (Measure.isProbabilityMeasure_map_iff (alone_measurable.comp measurable_snd).aemeasurable).2 inferInstance
  exact aD (fun D => Met D.1 n → ends n j D ∉ N)
    ((ae_of_ae_map P1860.sample_measurable.aemeasurable (P227.test_null (P1860.fresh_coupling hq) j hN h0)).mono fun r hr h => hr h.1)

/-- **P6.13 for all paths of two random explorations, in all windows.** -/
theorem pairs_ae [IsProbabilityMeasure R] (hC : S02.CLE4SphereLaw) (h6 : S10.P6_1) (hΛ : OnSphere Λ) (hq : IsExploration q Λ)
    (hD : Measurable D) (hE : Measurable E) (aD : Avoids q Λ R D) (aE : Avoids q Λ R E) :
    ∀ᵐ z ∂ R, ∀ n m j k, Met (D z).1 n → Met (E z).1 m → ∀ X : Window,
      SameInside X (P227.slotData depth 0 n (ends n j (D z))) (P227.slotData depth 0 m (ends m k (E z)))
        (unitScalar depth (alone (D z).1).1 0 n) (unitScalar depth (alone (E z).1).1 0 m) →
      P227.PMatch X (P227.slotData depth 0 n (ends n j (D z))) (P227.slotData depth 0 m (ends m k (E z)))
        (unitScalar depth (alone (D z).1).1 0 n) (unitScalar depth (alone (E z).1).1 0 m) := by
  have := hq.markov
  set P := (Λ ⊗ₘ q).map fun r => (alone r.2.1).1 with hPd
  have hP : IsProbabilityMeasure P := (Measure.isProbabilityMeasure_map_iff (alone_measurable.comp measurable_snd).aemeasurable).2 inferInstance
  have good : ∀ᵐ r ∂(Λ ⊗ₘ q), ∀ n, Met r.2.1 n → ValidQuantumChart depth (alone r.2.1).1 0 n ∧ P227.GoodList (source r.2.1 n, target r.2.1 n) := by
    filter_upwards [hq.shown, P1860.ends_ae hq] with r h1 h2 n hn using ⟨h1.charts n hn, h2 n hn⟩
  have gD := aD (fun D => ∀ n, Met D.1 n → ValidQuantumChart depth (alone D.1).1 0 n ∧ P227.GoodList (source D.1 n, target D.1 n)) good
  have gE := aE (fun D => ∀ n, Met D.1 n → ValidQuantumChart depth (alone D.1).1 0 n ∧ P227.GoodList (source D.1 n, target D.1 n)) good
  refine ae_all_iff.2 fun n => ae_all_iff.2 fun m => ae_all_iff.2 fun j => ae_all_iff.2 fun k => ?_
  have birth : ∀ n, (∃ b₀ : ComparisonBase, (slotCaller depth b₀ 0 n).kind ≠ 1) → CallerBirthMarginal depth P 0 n := fun n ⟨b₀, hn⟩ => by
    have := hq.charts n
    rw [← Measure.snd_compProd, Measure.snd, Measure.map_map alone_measurable measurable_snd] at this
    exact P1860.birth_slot this b₀ hn
  by_cases hn : ∃ b₀ : ComparisonBase, (slotCaller depth b₀ 0 n).kind ≠ 1
  swap
  · exact ae_of_all _ fun z h => absurd ⟨_, h.2⟩ hn
  by_cases hm : ∃ b₀ : ComparisonBase, (slotCaller depth b₀ 0 m).kind ≠ 1
  swap
  · exact ae_of_all _ fun z _ h => absurd ⟨_, h.2⟩ hm
  have key : ∀ l, ∀ᵐ z ∂ R, z ∈ {z | Met (D z).1 n} ∩ {z | Met (E z).1 m} → _ := fun l =>
    P227.pair_ae (birth n hn) (birth m hm) ((met_null hC h6 hΛ hq hD aD n).inter (met_null hC h6 hΛ hq hE aE m))
      ((ends_measurable n j).comp hD).aemeasurable ((ends_measurable m k).comp hE).aemeasurable
      (fun N hN h0 => (ends_null hq aD n j hN h0).mono fun z hz h => hz h.1) (fun N hN h0 => (ends_null hq aE m k hN h0).mono fun z hz h => hz h.2)
      (gD.mono fun z hz h => ⟨(hz n h.1).1, (hz n h.1).2.ends j⟩) (gE.mono fun z hz h => ⟨(hz m h.2).1, (hz m h.2).2.ends k⟩) (P223.rwin l)
  have : Countable P223.BallIx := by unfold P223.BallIx; infer_instance
  filter_upwards [ae_all_iff.2 key, gD, gE] with z hz g1 g2 a1 a2 X hX
  obtain ⟨v1, v2, -⟩ := (g1 n a1).1
  obtain ⟨v3, v4, -⟩ := (g2 m a2).1
  exact all_windows (a := P227.slotData depth 0 n (ends n j (D z))) (b := P227.slotData depth 0 m (ends m k (E z))) ⟨v1, v2⟩ ⟨v3, v4⟩ (fun l => hz l ⟨a1, a2⟩) X hX

end CriticalFK.P2074
#print axioms CriticalFK.P2074.pairs_ae
