import CriticalFK.S07RepairP156
import CriticalFK.P229Callers
import CriticalFK.P223GoodDisk
import CriticalFK.K13Law

/-! P1860, part 1: what holds for almost every critical cut of the disk of perimeter one holds for every caller of an exploration and every target.
The proofs of `P229.callers_event` and `P229.callers_run`, for the clauses `charts` and `fresh` of `K13.IsExploration`. -/
noncomputable section
open Set MeasureTheory ProbabilityTheory Filter Topology IGBlueprint
open scoped ENNReal NNReal Classical
namespace CriticalFK.P1860
open K13 S11
open P229 (nsample badEnds UnitGood GeometryLaw slotMarked rootSample)

variable {Λ : Measure Input} [IsFiniteMeasure Λ] {q : Kernel Input Data}

/-- The kind of a caller depends on its number only. -/
theorem kind_iff (d : DepthReader) (b b' : ComparisonBase) (s n : ℕ) : (slotCaller d b s n).kind = 1 ↔ (slotCaller d b' s n).kind = 1 := by
  unfold slotCaller callerFrom
  by_cases h : (callerIndex n).2.2 = []
  · simp [h]
  · by_cases h2 : Even (callerIndex n).2.2.length <;> simp [h, h2]

/-- `K13.BirthMarginal` is `S11.CallerBirthMarginal`, for the numbers which a tree can visit. -/
theorem birth_slot {P : Measure ComparisonBase} {n : ℕ} (h : BirthMarginal P n) (b₀ : ComparisonBase) (hn : (slotCaller depth b₀ 0 n).kind ≠ 1) :
    CallerBirthMarginal depth P 0 n := by
  have e : {b : ComparisonBase | Present depth b 0 n ∧ (slotCaller depth b 0 n).kind ≠ 1} = {b | Present depth b 0 n} := by
    ext b; exact ⟨fun h => h.1, fun h => ⟨h, fun h1 => hn ((kind_iff depth b b₀ 0 n).1 h1)⟩⟩
  unfold BirthMarginal at h
  rw [e] at h
  exact h

theorem sample_measurable : Measurable fun r : Input × Data => alone r.2.1 :=
  (alone_measurable.comp measurable_snd).prodMk (Measurable.of_eval fun _ => measurable_snd.fst.snd)

/-- Sources and targets are fresh, in the sense of S11. -/
theorem fresh_coupling (hq : IsExploration q Λ) :
    FreshEndpointCoupling ((Λ ⊗ₘ q).map fun r => (alone r.2.1).1) ((Λ ⊗ₘ q).map fun r => alone r.2.1) := by
  have := hq.markov
  refine ⟨by rw [Measure.map_map measurable_fst sample_measurable]; rfl, fun s => ?_⟩
  have hs : Measurable fun w : ComparisonSample => (w.1, w.2 s) := measurable_fst.prodMk ((measurable_pi_apply s).comp measurable_snd)
  rw [Measure.map_map hs sample_measurable]
  let φ : Sphered × Data → ComparisonBase × (ℕ → CallerEndpoints) := fun p => ((alone p.2.1).1, p.2.1.2)
  have hφ : Measurable φ := (alone_measurable.comp measurable_snd).prodMk measurable_snd.fst.snd
  have hp : Measurable fun r : Input × Data => (r.1.2.1, r.2) := measurable_fst.snd.fst.prodMk measurable_snd
  have hb : Measurable fun r : Input × Data => (r.1.2.1, r.2.1.1) := measurable_fst.snd.fst.prodMk measurable_snd.fst.fst
  have e0 : (Λ ⊗ₘ q).map ((fun w : ComparisonSample => (w.1, w.2 s)) ∘ fun r => alone r.2.1) = ((Λ ⊗ₘ q).map fun r => (r.1.2.1, r.2)).map φ := by
    rw [Measure.map_map hφ hp]; rfl
  have hκ : AEMeasurable freshPair ((Λ ⊗ₘ q).map fun r => (r.1.2.1, r.2.1.1)) := by
    refine freshPair_ae (AEMeasurable.comp_measurable (g := fun d : Base => rootCaller (withBase d) true) ?_ measurable_snd)
    have h3 := hq.root
    rw [← Measure.snd_compProd, Measure.snd, Measure.map_map measurable_fst.fst measurable_snd] at h3
    rwa [Measure.map_map measurable_snd hb]
  let β : Base → ComparisonBase := fun d => (alone (withBase d)).1
  have hβ : Measurable β := alone_measurable.comp (g := fun D : Data => (alone D.1).1) (f := fun d : Base => ((withBase d, OnePoint.infty) : Data))
    ((measurable_id.prodMk measurable_const).prodMk measurable_const)
  let k : ComparisonBase → Measure (ComparisonBase × (ℕ → CallerEndpoints)) := fun b =>
    (Measure.infinitePi (callerEndpointLaw b s)).map fun e => (b, e)
  have hk : Measurable k := by
    have hp : ∀ b : ComparisonBase, ∀ k, IsProbabilityMeasure (callerEndpointLaw b s k) := fun b k => P227.endpointLaw_prob 0 _
    have h1 : Measurable fun b : ComparisonBase => Measure.infinitePi (callerEndpointLaw b s) :=
      P227.measurable_infinitePi (ν := fun k b => callerEndpointLaw b s k)
        (fun k => P227.measurable_endpointLaw 0 (measurable_subtype_coe.comp
          (P231.measurable_disk.comp (P227.measurable_quantum s k)).snd.snd)) fun k b => hp b k
    exact P231.measurable_pair h1 fun b => inferInstance
  have e1 : (Λ ⊗ₘ q).map (fun r => (alone r.2.1).1) = ((Λ ⊗ₘ q).map fun r => (r.1.2.1, r.2.1.1)).map fun e : Sphered × Base => β e.2 := by
    rw [Measure.map_map (show Measurable fun e : Sphered × Base => β e.2 from hβ.comp measurable_snd) hb]; rfl
  have hf := hq.fresh
  change (Λ ⊗ₘ q).map (fun r => (r.1.2.1, r.2)) = ((Λ ⊗ₘ q).map fun r => (r.1.2.1, r.2.1.1)).bind freshPair at hf
  rw [e0, hf, e1]
  have hm : ∀ e : Sphered × Base, (freshPair e).map φ = k (β e.2) := fun e => by
    have h1 : Measurable fun t : (ℕ → CallerEndpoints) × Sph => ((e.1, ((e.2, t.1), t.2)) : Sphered × Data) := by fun_prop
    have := point_prob e.2 (rootCaller (withBase e.2) true)
    have := ends_prob e.2
    unfold freshPair
    rw [Measure.map_map hφ h1, fresh_eq]
    have h2 : (φ ∘ fun t : (ℕ → CallerEndpoints) × Sph => ((e.1, ((e.2, t.1), t.2)) : Sphered × Data)) =
        (fun x => (β e.2, x)) ∘ Prod.fst := rfl
    rw [h2, ← Measure.map_map measurable_prodMk_left measurable_fst]
    unfold freshAt
    rw [Measure.map_fst_prod, measure_univ, one_smul]
    rfl
  ext S hS
  rw [Measure.map_apply hφ hS, Measure.bind_apply (hφ hS) hκ, Measure.bind_apply hS hk.aemeasurable,
    lintegral_map (show Measurable fun b => k b S from (Measure.measurable_coe hS).comp hk) (show Measurable fun e : Sphered × Base => β e.2 from hβ.comp measurable_snd)]
  refine lintegral_congr fun e => ?_
  show _ = k (β e.2) S
  rw [← hm e, Measure.map_apply hφ hS]

variable {G : Set S07.CutSample}

/-- **One event for every caller which a tree can visit, and every target.** -/
theorem callers_event (h : S04.L4_4_limit) (hE : GeometryLaw) (hG : MeasurableSet G) (hf : UnitGood G) (hq : IsExploration q Λ) :
    ∀ᵐ r ∂(Λ ⊗ₘ q), ∀ n j, Met r.2.1 n →
      nsample (callerMetadata depth (alone r.2.1).1 0 n, (slotMarked (alone r.2.1) 0 n j, unitScalar depth (alone r.2.1).1 0 n)) ∈ G := by
  have := hq.markov
  set P := (Λ ⊗ₘ q).map fun r => (alone r.2.1).1 with hPd
  have hPQ := fresh_coupling hq
  refine ae_all_iff.2 fun n => ae_all_iff.2 fun j => ?_
  by_cases hn : ∃ b₀ : ComparisonBase, (slotCaller depth b₀ 0 n).kind ≠ 1
  swap
  · refine ae_of_all _ fun r hr => absurd ⟨_, hr.2⟩ hn
  obtain ⟨b₀, hn⟩ := hn
  have hch : BirthMarginal P n := by
    have := hq.charts n
    rwa [← Measure.snd_compProd, Measure.snd, Measure.map_map alone_measurable measurable_snd] at this
  have hP := birth_slot hch b₀ hn
  obtain ⟨hm, hu, -, -⟩ := id hP
  have hQ : Measurable fun b : ComparisonBase => b.quantum 0 n := P227.measurable_quantum 0 n
  let m' := hm.mk
  let u' := hu.mk
  let bad : ComparisonBase → ℝ≥0∞ := fun b => badEnds j G ((m' b, (b.quantum 0 n).disk), u' b)
  have hbad : Measurable bad :=
    (P229.measurable_badEnds j hG).comp ((hm.measurable_mk.prodMk (P231.measurable_disk.comp hQ)).prodMk hu.measurable_mk)
  have hmap : Measurable fun p : ComparisonBase × CallerEndpoints =>
      nsample (m' p.1, ((((p.1.quantum 0 n).disk, p.2.1), p.2.2 j), u' p.1)) :=
    P229.measurable_nsample.comp ((hm.measurable_mk.comp measurable_fst).prodMk
      ((((P231.measurable_disk.comp (hQ.comp measurable_fst)).prodMk measurable_snd.fst).prodMk
        ((measurable_pi_apply j).comp measurable_snd.snd)).prodMk (hu.measurable_mk.comp measurable_fst)))
  let N : Set (ComparisonBase × CallerEndpoints) :=
    {p | bad p.1 = 0 ∧ nsample (m' p.1, ((((p.1.quantum 0 n).disk, p.2.1), p.2.2 j), u' p.1)) ∈ Gᶜ}
  have hN : MeasurableSet N := ((hbad.comp measurable_fst) (measurableSet_singleton 0)).inter (hmap hG.compl)
  have h1 := P231.ae_slot hPQ 0 n hN fun b => by
    by_cases hb : bad b = 0
    · exact measure_mono_null (fun e he => he.2) hb
    · exact measure_mono_null (fun e he => absurd he.1 hb) measure_empty
  have h2 : ∀ᵐ b ∂P, b ∈ {b | Present depth b 0 n} → (callerMetadata depth b 0 n = m' b ∧ unitScalar depth b 0 n = u' b) ∧
      badEnds j G ((callerMetadata depth b 0 n, (b.quantum 0 n).disk), unitScalar depth b 0 n) = 0 :=
    ae_imp_of_ae_restrict ((hm.ae_eq_mk.and hu.ae_eq_mk).and (P229.slot_bad h hE hG hf hP j))
  filter_upwards [ae_of_ae_map sample_measurable.aemeasurable h1,
    ae_of_ae_map (alone_measurable.comp measurable_snd).aemeasurable h2] with r a1 a2 hs
  change Present depth (alone r.2.1).1 0 n → (callerMetadata depth (alone r.2.1).1 0 n = m' (alone r.2.1).1 ∧
    unitScalar depth (alone r.2.1).1 0 n = u' (alone r.2.1).1) ∧ _ at a2
  obtain ⟨⟨b0, b1⟩, b2⟩ := a2 hs.1
  by_contra hn
  refine a1 ⟨?_, ?_⟩
  · show badEnds j G ((m' _, _), u' _) = 0
    rw [← b1, ← b0]; exact b2
  · show nsample (m' _, (_, u' _)) ∈ Gᶜ
    rw [← b1, ← b0]; exact hn

/-- Perimeter of a caller. -/
def peri (σ : Slice) (n : ℕ) : ℝ := (rim σ n univ).toReal

/-- The marked disk of the branch to the target j. -/
def markedAt (σ : Slice) (n j : ℕ) : S05.MarkedD := (((quantum σ n).disk, source σ n), target σ n j)

/-- The same disk with perimeter one. -/
def unitAt (σ : Slice) (n j : ℕ) : S05.MarkedD := ((P229.norm (peri σ n) (quantum σ n).disk, source σ n), target σ n j)

/-- **Every branch is a good cut of the unit disk, rescaled.** -/
theorem branches_run (h53 : S07.P5_3) (h57 : S07.P5_7_repaired) (h56 : S44.CritMap_exists) {R : S07.CutSample → Prop}
    (hR : ∀ᵐ p ∂P229.splitParent.prod S44.critLaw, R p) (hq : IsExploration q Λ) :
    ∀ᵐ r ∂(Λ ⊗ₘ q), ∀ n j, Met r.2.1 n → ∃ g, R (unitAt r.2.1 n j, g) ∧ P230.Good (unitAt r.2.1 n j) g ∧
      P230.Shifted (Real.log (peri r.2.1 n)) (unitAt r.2.1 n j) (markedAt r.2.1 n j) ∧
      branchOf r.2.1 n j = S07.cutReadout 2 (markedAt r.2.1 n j, g) := by
  have h44 := P99.L4_4_limit_of P149.local_chaos P149.untilted_limit P149.vanishing_tilt
  have hE : GeometryLaw := fun c x y hx hy hxy => (h57.2.2.1 c x y hx hy hxy).2.1
  obtain ⟨⟨hQ, hQ1, -⟩, -⟩ := h57.2.1 1 0 one_pos
  have hR' : ∀ᵐ w ∂S07.recursiveCoupling 1 0, R (rootSample w) := by
    rw [← P229.root_law h44 hE hQ1] at hR
    exact ae_of_ae_map P229.measurable_rootSample.aemeasurable hR
  obtain ⟨G, hG, hf, hr⟩ := P229.exists_unit h53 h57 h44 h56 P149.L5_1_of (Φ := fun _ => True) (ae_of_all _ fun _ => trivial) hR'
  filter_upwards [callers_event h44 hE hG hf hq] with r hw n j hs
  obtain ⟨g', ⟨h1, h2⟩, h3⟩ := hr _ (hw n j hs)
  refine ⟨g', h2, h1.good, ⟨?_, rfl, rfl⟩, h3 (markedAt r.2.1 n j)⟩
  show _ = IGBlueprint.shift (IGBlueprint.shift _ _) _
  rw [P130.shift_shift]
  have : -Real.log (((alone r.2.1).1.quantum 0 n).disk.2.2 univ).toReal + Real.log (peri r.2.1 n) = 0 := neg_add_cancel _
  exact ((congrArg _ this).trans (P130.shift_zero _)).symm

end CriticalFK.P1860
