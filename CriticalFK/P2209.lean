import CriticalFK.P2040Plan
import CriticalFK.P1863Law
import CriticalFK.P1853Disk
import CriticalFK.P1992
import CriticalFK.P1991Mate
import CriticalFK.P472Source
import CriticalFK.P223Random
import CriticalFK.P1860Cut

/-! P2209: **`P2040.Gap4`** (different callers have different sources). `fresh_off`: a Borel set of data which has probability 0 for the fresh ends over the base of r does not contain r. `apart_ae`: given the charts,
the source of n has a law without atoms on the rim and the chart is injective there, so it differs from the source of m. `starts_ae`: every route begins at the source of its caller. -/
set_option autoImplicit false
noncomputable section
open Set MeasureTheory ProbabilityTheory Filter Topology IGBlueprint
open scoped ENNReal NNReal Classical
namespace CriticalFK.P2209
open CriticalFK.I01
open K13 (Data Input Base IsExploration Sphered freshLaw freshPair withBase alone rootCaller)

section Law
variable {Λ : Measure Input} [IsProbabilityMeasure Λ] {q : Kernel Input Data}

/-- What has probability 0 for the fresh ends over the base of r does not happen at r. The exceptional bases need not be a Borel set. -/
theorem fresh_off (hq : IsExploration q Λ) {E : Set Data} (hE : MeasurableSet E) :
    ∀ᵐ r ∂(Λ ⊗ₘ q), freshLaw r.2.1.1 {s | ((r.2.1.1,s.1),s.2) ∈ E} = 0 → r.2 ∉ E := by
  have := hq.markov
  set ν : Measure (Sphered × Base) := (Λ ⊗ₘ q).map fun r => (r.1.2.1,r.2.1.1) with hν
  have hb : Measurable fun r : Input × Data => ((r.1.2.1,r.2.1.1) : Sphered × Base) := by fun_prop
  have hκ : AEMeasurable freshPair ν := by
    refine K13.freshPair_ae (AEMeasurable.comp_measurable (g := fun d : Base => rootCaller (withBase d) true) ?_ measurable_snd)
    have h3 := hq.root
    rw [← Measure.snd_compProd, Measure.snd, Measure.map_map measurable_fst.fst measurable_snd] at h3
    rwa [hν, Measure.map_map measurable_snd (measurable_fst.snd.fst.prodMk measurable_snd.fst.fst)]
  let E' : Set (Sphered × Data) := {c | c.2 ∈ E}
  have hE' : MeasurableSet E' := measurable_snd hE
  have hg : AEMeasurable (fun e => freshPair e E') ν := (Measure.measurable_coe hE').comp_aemeasurable hκ
  have val : ∀ e : Sphered × Base, ∀ S : Set (Sphered × Data), MeasurableSet S → freshPair e S = freshLaw e.2 {s | (e.1,((e.2,s.1),s.2)) ∈ S} := fun e S hS => by
    have hm : Measurable fun s : (ℕ → S11.CallerEndpoints) × Sph => ((e.1,((e.2,s.1),s.2)) : Sphered × Data) := by fun_prop
    exact Measure.map_apply hm hS
  let T : Set (Sphered × Base) := {e | hg.mk _ e = 0}
  have hT : MeasurableSet T := hg.measurable_mk (measurableSet_singleton 0)
  let N : Set (Sphered × Data) := E' ∩ {c | (c.1,c.2.1.1) ∈ T}
  have hN : MeasurableSet N := hE'.inter ((measurable_fst.prodMk measurable_snd.fst.fst) hT)
  have h1 : (ν.bind freshPair) N = 0 := by
    rw [Measure.bind_apply hN hκ]
    refine (lintegral_congr_ae ?_).trans lintegral_zero
    filter_upwards [hg.ae_eq_mk] with e he
    by_cases h : e ∈ T
    · exact measure_mono_null inter_subset_left (he.trans h)
    · rw [val e N hN]
      refine measure_mono_null (t := ∅) (fun s hs => (h hs.2).elim) measure_empty
  have h2 : ((Λ ⊗ₘ q).map fun r => (r.1.2.1,r.2)) = ν.bind freshPair := hq.fresh
  rw [← h2] at h1
  have h3 : ∀ᵐ r ∂(Λ ⊗ₘ q), ((r.1.2.1,r.2) : Sphered × Data) ∉ N :=
    ae_of_ae_map (f := fun r : Input × Data => (r.1.2.1,r.2)) (by fun_prop) (measure_eq_zero_iff_ae_notMem.1 h1)
  have h4 : ∀ᵐ r ∂(Λ ⊗ₘ q), freshPair (r.1.2.1,r.2.1.1) E' = hg.mk _ (r.1.2.1,r.2.1.1) := ae_of_ae_map (p := fun e => freshPair e E' = hg.mk _ e) hb.aemeasurable hg.ae_eq_mk
  filter_upwards [h3, h4] with r a b h hr
  refine a ⟨hr, ?_⟩
  change hg.mk _ (r.1.2.1,r.2.1.1) = 0
  rw [← b, val _ _ hE']; exact h

/-- A point drawn by length on a good circle avoids every point which has at most one preimage on the circle. -/
theorem seed_off {ν : Measure ℂ} [IsFiniteMeasure ν] (h : P228.CircleGood ν) (hp : 0 < ν univ) {F : ℂ → Sph} (hF : InjOn F S04.boundaryCircle) (y : Sph) :
    S11.seedLaw 0 ν {x | F x = y} = 0 := by
  have h0 : ν {x | F x = y} = 0 := by
    by_cases hy : ∃ a ∈ S04.boundaryCircle, F a = y
    · obtain ⟨a, ha, rfl⟩ := hy
      refine measure_mono_null (t := {a} ∪ S04.boundaryCircleᶜ) (fun x hx => ?_) (measure_union_null (h.2.1 a) h.1)
      by_cases hc : x ∈ S04.boundaryCircle
      · exact .inl (hF hc ha hx)
      · exact .inr hc
    · exact measure_mono_null (fun x hx hc => hy ⟨x, hc, hx⟩) h.1
  unfold S11.seedLaw S11.lengthSampling
  rw [ite_eq_left ⟨hp, measure_lt_top _ _⟩, Measure.smul_apply, h0, smul_zero]

/-- **Different callers have different sources.** -/
theorem apart_ae (hq : IsExploration q Λ) : ∀ᵐ r ∂(Λ ⊗ₘ q), ∀ n m, K13.Met r.2.1 n → n ≠ m →
    (K13.quantum r.2.1 n).embed (K13.source r.2.1 n) ≠ (K13.quantum r.2.1 m).embed (K13.source r.2.1 m) := by
  refine ae_all_iff.2 fun n => ae_all_iff.2 fun m => ?_
  let S : ℕ → Data → Sph := fun k D => S11.sourcePoint (alone D.1) 0 k
  have hA : Measurable fun D : Data => alone D.1 := K13.alone_measurable.prodMk (Measurable.of_eval fun _ => measurable_fst.snd)
  have hS : ∀ k, Measurable (S k) := fun k => (P227.measurable_sourcePoint 0 k).comp hA
  have hE : MeasurableSet {D : Data | S n D = S m D} := measurableSet_eq_fun (hS n) (hS m)
  filter_upwards [fresh_off hq hE, P1853.charts_good hq] with r a g hn hnm
  refine a (P1863.fresh_null _ n hE fun e ρ => ?_)
  have gd := g.disks n hn
  have hi : InjOn (K13.quantum r.2.1 n).embed S04.boundaryCircle := (P1863.embed_inj g hn).mono fun z hz => P1863.circle_closed hz
  have h1 := seed_off gd.rim gd.pos hi ((K13.quantum r.2.1 m).embed (e m).1)
  have e1 : {x : S11.CallerEndpoints | (((r.2.1.1,Function.update e n x),ρ) : Data) ∈ {D : Data | S n D = S m D}} =
      Prod.fst ⁻¹' {x | (K13.quantum r.2.1 n).embed x = (K13.quantum r.2.1 m).embed (e m).1} := by
    ext x
    change (K13.quantum r.2.1 n).embed (Function.update e n x n).1 = (K13.quantum r.2.1 m).embed (Function.update e n x m).1 ↔ _
    rw [Function.update_self, Function.update_of_ne hnm.symm]; rfl
  rw [e1]
  have := P223.seed_prob (0 : ℂ) ((K13.quantum r.2.1 n).disk.2.2 : Measure ℂ)
  have : IsProbabilityMeasure (S11.densePoolLaw (0 : ℂ) ((K13.quantum r.2.1 n).disk.2.2 : Measure ℂ)) := by unfold S11.densePoolLaw; infer_instance
  exact (Measure.quasiMeasurePreserving_fst (μ := S11.seedLaw 0 ((K13.quantum r.2.1 n).disk.2.2 : Measure ℂ))
    (ν := S11.densePoolLaw 0 ((K13.quantum r.2.1 n).disk.2.2 : Measure ℂ))).preimage_null h1

/-- **Every route begins at the source of its caller.** -/
theorem starts_ae (cut : S44.P5_3) (dense : S44.Q13_dense) (clock : S44.Q17_clock) (hq : IsExploration q Λ) :
    ∀ᵐ r ∂(Λ ⊗ₘ q), ∀ n g, K13.Met r.2.1 n → (K13.branchOf r.2.1 n g).exploration.geometry.trunk 0 = K13.source r.2.1 n :=
  ae_all_iff.2 fun n => ae_all_iff.2 fun g => by
    obtain ⟨Y, -, hY⟩ := P1863.exists_version hq n g (p := fun c => (S07.cutReadout 2 c).exploration.geometry.trunk 0 = c.1.1.2) fun ρ _ hρ =>
      P475.ae_mixed hρ fun σ hσ => P472.Q16_source_of (P474.critMap_exists_of cut) P460.Q13_trunk_of (P460.Q13_loops_of P201.U6_1a_new) (P460.Q13_meet_of P201.U6_1a_new) dense clock σ hσ
    exact hY.mono fun r h m => (h m).2

end Law

/-- **`P2040.Gap4`.** All hypotheses are named statements. -/
theorem Gap4_of (hC : CriticalFK.S02.CLE4SphereLaw) (h6 : CriticalFK.S10.P6_1) (cut : CriticalFK.S44.P5_3) (dense : CriticalFK.S44.Q13_dense)
    (clock : CriticalFK.S44.Q17_clock) : CriticalFK.P2040.Gap4 := by
  intro Ω _ x T F L hb q hq
  have := K13.surface_finite hb.1
  have hi : FieldInputMeasurable := P589.FieldInputMeasurable_of (P513.FieldCompanionExtension_of hC h6.1)
  filter_upwards [P1992.lower hi hb.1 hq ((apart_ae hq).and (starts_ae cut dense clock hq))] with w h V hV n m hn hm j k e
  obtain ⟨a, rfl⟩ := hn
  obtain ⟨b, rfl⟩ := hm
  have ha := P1991.tour_met (w := w) hV.1 a
  have hb' := P1991.tour_met (w := w) hV.1 b
  by_contra hne
  refine h.1 _ _ ha hne ?_
  rw [← h.2 _ j ha, ← h.2 _ k hb']; exact e

end CriticalFK.P2209
#print axioms CriticalFK.P2209.Gap4_of
#check (CriticalFK.P2209.Gap4_of : CriticalFK.S02.CLE4SphereLaw → CriticalFK.S10.P6_1 → CriticalFK.S44.P5_3 → CriticalFK.S44.Q13_dense → CriticalFK.S44.Q17_clock → CriticalFK.P2040.Gap4)
