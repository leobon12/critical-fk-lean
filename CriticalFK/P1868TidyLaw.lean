import CriticalFK.P1868Tidy
import CriticalFK.K13Unique

/-! P1868: the tidy data are an exploration of the same input (`exists_tidy`). A tour never looks at a caller of kind 1. -/
noncomputable section
open Set MeasureTheory ProbabilityTheory Filter Topology IGBlueprint
open scoped ENNReal NNReal Classical
namespace CriticalFK.P1868
open K13

/-! What a tour reads is not changed. -/

section Tour
variable (D : Data)

theorem met_half {σ : Slice} {n : ℕ} (h : Met σ n) : ¬Half n := fun hn => h.2 ((kind_half _ _ _ _).2 hn)

theorem quantum_tidy {n : ℕ} (h : ¬Half n) : quantum (tidy D).1 n = quantum D.1 n := ite_eq_right h

theorem ends_tidy {n : ℕ} (h : ¬Half n) : (tidy D).1.2 n = D.1.2 n := ite_eq_right h

variable {D} {V : Visit} (hV : ¬Half V.caller)
include hV

theorem branch_tidy : V.branch (tidy D).1 = V.branch D.1 := by
  have h1 : (alone (tidy D).1).1.quantum 0 V.caller = (alone D.1).1.quantum 0 V.caller := quantum_tidy D hV
  have h2 : (alone (tidy D).1).2 0 V.caller = (alone D.1).2 0 V.caller := ends_tidy D hV
  unfold Visit.branch branchOf S11.fullBranch S11.unitScalar
  rw [h1, h2]; rfl

theorem rim_tidy : rim (tidy D).1 V.caller = rim D.1 V.caller := by unfold rim; rw [quantum_tidy D hV]
theorem target_tidy : target (tidy D).1 V.caller = target D.1 V.caller := by
  funext i; exact congrFun (congrArg Prod.snd (ends_tidy D hV)) i
theorem source_tidy : source (tidy D).1 V.caller = source D.1 V.caller := congrArg Prod.fst (ends_tidy D hV)

theorem path_tidy : V.path (tidy D).1 = V.path D.1 := by unfold Visit.path; rw [branch_tidy hV]
theorem len_tidy : V.len (tidy D).1 = V.len D.1 := by unfold Visit.len; rw [path_tidy hV]
theorem height_tidy : V.height (tidy D).1 = V.height D.1 := by
  funext a i; unfold Visit.height; rw [rim_tidy hV, target_tidy hV]
theorem spot_tidy : V.spot (tidy D).1 = V.spot D.1 := by
  funext i; unfold Visit.spot; rw [len_tidy hV, height_tidy hV]
theorem number_tidy : V.sourceNumber (tidy D).1 = V.sourceNumber D.1 := by
  unfold Visit.sourceNumber; rw [rim_tidy hV, source_tidy hV]
theorem label_tidy : V.label (tidy D).1 = V.label D.1 := by
  funext i; unfold Visit.label; rw [spot_tidy hV, number_tidy hV, len_tidy hV]
theorem size_tidy : V.size (tidy D).1 = V.size D.1 := by funext j; unfold Visit.size; rw [path_tidy hV]
theorem later_tidy : V.Later (tidy D).1 = V.Later D.1 := by funext j; unfold Visit.Later; rw [path_tidy hV]
theorem cut_tidy : V.Cut (tidy D).1 = V.Cut D.1 := by funext i j; unfold Visit.Cut; rw [later_tidy hV, size_tidy hV]
theorem stays_tidy : V.Stays (tidy D).1 = V.Stays D.1 := by funext j i; unfold Visit.Stays; rw [len_tidy hV, height_tidy hV]

theorem shows_tidy {a : S12.Address} {p : S12.PrimaryNode} (h : V.Shows D.1 a p) : V.Shows (tidy D).1 a p := by
  obtain ⟨h1,h2,h3,h4,h5,h6,h7,h8⟩ := h
  refine ⟨h1,h2,?_,?_,?_,?_,?_,?_⟩
  · rwa [number_tidy hV]
  · rwa [path_tidy hV]
  · rwa [quantum_tidy D hV]
  · rwa [len_tidy hV]
  · rwa [label_tidy hV]
  · rwa [label_tidy hV]

omit hV in
theorem enters_tidy {n : ℕ} {p u : Bool} {z : Sph} (hn : ¬Half n) (h : V.Enters D.1 n p u z) : V.Enters (tidy D).1 n p u z := by
  obtain ⟨h1,h2,h3,h4,h5,h6,h7,h8,h9⟩ := h
  exact ⟨h1,h2,h3,h4,h5,h6,h7,h8,by rwa [quantum_tidy D hn]⟩

omit hV in
theorem names_tidy {R : Set Sph} {p : Bool} : Names (tidy D).1 R p = Names D.1 R p := by
  have h : ∀ m, (Met (tidy D).1 m ∧ ((caller (tidy D).1 m).kind = 0 ↔ p = true) ∧ S11.callerRegion (alone (tidy D).1) 0 m = R) ↔
      (Met D.1 m ∧ ((caller D.1 m).kind = 0 ↔ p = true) ∧ S11.callerRegion (alone D.1) 0 m = R) := fun m => by
    have e : Met (tidy D).1 m ↔ Met D.1 m := Iff.rfl
    rw [e]
    refine and_congr_right fun hm => ?_
    have h1 : S11.callerRegion (alone (tidy D).1) 0 m = S11.callerRegion (alone D.1) 0 m :=
      congrArg (fun Q : S11.QuantumChart => Q.embed '' IGBlueprint.D) (quantum_tidy D (met_half hm))
    rw [h1]; rfl
  funext n
  unfold Names
  simp only [h]

theorem child_tidy {W : Visit} {j : ℝ≥0 × S07.Side} (h : Child D.1 V j W) : Child (tidy D).1 V j W ∧ ¬Half W.caller := by
  obtain ⟨c,hc,h⟩ := h
  have hq := quantum_tidy D hV
  dsimp only at h
  unfold Child
  rw [branch_tidy hV, path_tidy hV, stays_tidy hV, hq]
  simp only [names_tidy]
  split_ifs at h with h1 h2
  · obtain ⟨n,hn,he⟩ := h
    have hn' := met_half hn.1.1
    refine ⟨⟨c,hc,?_⟩,by rw [he.caller]; exact hn'⟩
    rw [ite_eq_left h1]
    exact ⟨n,hn,enters_tidy hn' he⟩
  · refine ⟨⟨c,hc,?_⟩,by rw [h]; exact hV⟩
    rw [ite_eq_right h1, ite_eq_left h2]; exact h
  · obtain ⟨n,hn,he⟩ := h
    have hn' := met_half hn.1.1
    refine ⟨⟨c,hc,?_⟩,by rw [he.caller]; exact hn'⟩
    rw [ite_eq_right h1, ite_eq_right h2]
    exact ⟨n,hn,enters_tidy hn' he⟩

end Tour

theorem tour_half {D : Data} {V : S12.Address → Visit} (h : IsTour D V) : ∀ a, ¬Half (V a).caller := by
  refine address_cases _ ?_ ?_ fun a i ha => ?_
  · rw [h.blue.caller]; exact met_half (h.roots true).1
  · rw [h.red.caller]; exact met_half (h.roots false).1
  · obtain ⟨j,-,hj⟩ := h.children a i
    exact (child_tidy ha hj).2

theorem tour_tidy {D : Data} {V : S12.Address → Visit} (h : IsTour D V) : IsTour (tidy D) V := by
  refine ⟨h.roots,enters_tidy (met_half (h.roots true).1) h.blue,enters_tidy (met_half (h.roots false).1) h.red,fun a i => ?_⟩
  obtain ⟨j,h1,h2⟩ := h.children a i
  exact ⟨j,by rwa [cut_tidy (tour_half h a)],(child_tidy (tour_half h a) h2).1⟩

theorem valid_tidy {D : Data} {n : ℕ} (hn : ¬Half n) (h : S11.ValidQuantumChart depth (alone D.1).1 0 n) :
    S11.ValidQuantumChart depth (alone (tidy D).1).1 0 n := by
  have h1 : (alone (tidy D).1).1.quantum 0 n = (alone D.1).1.quantum 0 n := quantum_tidy D hn
  unfold S11.ValidQuantumChart at h ⊢
  rw [h1]; exact h

/-- **The input shows the tidy data too.** -/
theorem realizes_tidy {v : Input} {D : Data} (h : Realizes v D) : Realizes v (tidy D) := by
  obtain ⟨h1,h2,h3,V,hV,h4⟩ := h
  refine ⟨h1,h2,fun n hn => valid_tidy (met_half hn) (h3 n hn),V,tour_tidy hV,fun a => ?_⟩
  obtain ⟨⟨p,hp,hs⟩,h5,h6⟩ := h4 a
  rw [quantum_tidy D (tour_half hV a)]
  exact ⟨⟨p,hp,shows_tidy (tour_half hV a) hs⟩,h5,h6⟩

/-! The laws. -/

theorem half_zero : ¬Half 0 := by
  have h : S11.callerIndex 0 = (0,false,[]) := by
    have h1 : Encodable.encode ((0,false,[]) : S11.CallerIndex) = 0 := by decide
    unfold S11.callerIndex
    rw [← h1, Encodable.encodek]; rfl
  unfold Half; rw [h]; simp

theorem root_half (d : Base) : ¬Half (rootCaller (withBase d) true) := by
  unfold rootCaller
  by_cases h : {n | IsRoot (withBase d) true n}.Nonempty
  · exact met_half (Nat.sInf_mem h).1
  · rw [not_nonempty_iff_eq_empty.1 h, Nat.sInf_empty]; exact half_zero

/-- The fresh ends of the tidy base are the tidy fresh ends. -/
theorem fresh_tidy (d : Base) : freshLaw (tidyBase d) = (freshLaw d).map (Prod.map tidyEnds id) := by
  have hp : ∀ (e : Base) (k : ℕ), IsProbabilityMeasure (S11.callerEndpointLaw (alone (withBase e)).1 0 k) := fun e k => P227.endpointLaw_prob 0 _
  have hr := root_half d
  have e1 : rootCaller (withBase (tidyBase d)) true = rootCaller (withBase d) true := rfl
  have e2 : quantum (withBase (tidyBase d)) (rootCaller (withBase d) true) = quantum (withBase d) (rootCaller (withBase d) true) :=
    ite_eq_right hr
  have e3 : rim (withBase (tidyBase d)) (rootCaller (withBase d) true) = rim (withBase d) (rootCaller (withBase d) true) := by
    unfold rim; rw [e2]
  have e4 : Measure.infinitePi (fun n => S11.callerEndpointLaw (alone (withBase (tidyBase d))).1 0 n) =
      (Measure.infinitePi fun n => S11.callerEndpointLaw (alone (withBase d)).1 0 n).map tidyEnds := by
    have hf : ∀ n, Measurable fun e : S11.CallerEndpoints => if Half n then ((0,fun _ => 0) : S11.CallerEndpoints) else e := fun n => by
      split_ifs
      · exact measurable_const
      · exact measurable_id
    have h := Measure.infinitePi_map_pi (μ := fun n => S11.callerEndpointLaw (alone (withBase d)).1 0 n) hf
    change _ = Measure.map (fun (e : ℕ → S11.CallerEndpoints) n => if Half n then ((0,fun _ => 0) : S11.CallerEndpoints) else e n) _
    rw [h]
    congr 1
    funext n
    by_cases hn : Half n
    · simp only [hn, ite_true]
      rw [Measure.map_const, measure_univ, one_smul]
      have h1 : ((alone (withBase (tidyBase d))).1.quantum 0 n).disk.2.2 = 0 := (tidyBase_tidy d n hn).2
      unfold S11.callerEndpointLaw S11.densePoolLaw
      simp only [h1]
      have h2 : S11.seedLaw (0 : ℂ) ((0 : FiniteMeasure ℂ) : Measure ℂ) = Measure.dirac 0 := by simp [S11.seedLaw]
      rw [h2, Measure.infinitePi_dirac, Measure.dirac_prod_dirac]
    · simp only [hn, ite_false]
      rw [Measure.map_id']
      have h1 : (alone (withBase (tidyBase d))).1.quantum 0 n = (alone (withBase d)).1.quantum 0 n := ite_eq_right hn
      unfold S11.callerEndpointLaw; rw [h1]
  have hs : IsProbabilityMeasure (S11.seedLaw 0 (rim (withBase d) (rootCaller (withBase d) true))) := by
    have := point_prob d (rootCaller (withBase d) true)
    unfold pointLaw at this
    exact (Measure.isProbabilityMeasure_map_iff (P227.measurable_chart_embed.comp measurable_prodMk_left).aemeasurable).1 this
  have hs' := point_prob d (rootCaller (withBase d) true)
  unfold pointLaw at hs'
  unfold freshLaw
  rw [e1, e2, e3, e4, ← Measure.map_prod_map _ _ tidyEnds_measurable measurable_id, Measure.map_id]

theorem freshPair_tidy (e : Sphered × Base) : freshPair (e.1,tidyBase e.2) = (freshPair e).map (Prod.map id tidy) := by
  unfold freshPair
  have m1 : Measurable fun s : (ℕ → S11.CallerEndpoints) × Sph => ((e.1,((e.2,s.1),s.2)) : Sphered × Data) := by fun_prop
  have m2 : Measurable fun s : (ℕ → S11.CallerEndpoints) × Sph => ((e.1,((tidyBase e.2,s.1),s.2)) : Sphered × Data) := by fun_prop
  rw [Measure.map_map (measurable_id.prodMap tidy_measurable) m1]
  change (freshLaw (tidyBase e.2)).map _ = _
  rw [fresh_tidy, Measure.map_map m2 (tidyEnds_measurable.prodMap measurable_id)]
  rfl

/-- q draws tidy data. -/
def IsTidy (q : Kernel Input Data) (Λ : Measure Input) : Prop := ∀ᵐ r ∂(Λ ⊗ₘ q), TidyBase r.2.1.1

/-- **The tidy kernel is an exploration.** -/
theorem exploration_tidy {Λ : Measure Input} [IsFiniteMeasure Λ] {q : Kernel Input Data} (h : IsExploration q Λ) :
    IsExploration (q.map tidy) Λ := by
  have hq := h.markov
  have hT := tidy_measurable
  have hq' : IsMarkovKernel (q.map tidy) := Kernel.IsMarkovKernel.map q hT
  have hj : Λ ⊗ₘ q.map tidy = (Λ ⊗ₘ q).map (Prod.map id tidy) := Measure.compProd_map hT
  have mT : Measurable (Prod.map id tidy : Input × Data → Input × Data) := measurable_id.prodMap hT
  have hb : Λ.bind (q.map tidy) = (Λ.bind q).map tidy := by
    rw [← Measure.snd_compProd, ← Measure.snd_compProd, hj, Measure.snd, Measure.snd, Measure.map_map measurable_snd mT,
      Measure.map_map hT measurable_snd]; rfl
  have ha : Measurable fun D : Data => (alone D.1).1 := alone_measurable
  refine ⟨hq',?_,fun n => ?_,?_,?_,?_⟩
  · rw [hj, Measure.map_map (measurable_fst.snd.fst.prodMk measurable_snd.fst.fst.fst) mT]
    exact h.field
  · rw [hb, Measure.map_map ha hT]
    have h1 := birth_tidy (h.charts n)
    rw [Measure.map_map tidyAll_emb.measurable ha] at h1
    exact h1
  · rw [hb, Measure.map_map measurable_fst.fst hT]
    have h1 := h.root
    have h2 : (Λ.bind q).map ((fun D : Data => D.1.1) ∘ tidy) = ((Λ.bind q).map fun D : Data => D.1.1).map tidyBase := by
      rw [Measure.map_map tidyBase_measurable measurable_fst.fst]; rfl
    rw [h2]
    exact tidyBase_emb.aemeasurable_map_iff.2 h1
  · have m1 : Measurable fun r : Input × Data => (r.1.2.1,r.2) := measurable_fst.snd.fst.prodMk measurable_snd
    have m2 : Measurable fun r : Input × Data => (r.1.2.1,r.2.1.1) := measurable_fst.snd.fst.prodMk measurable_snd.fst.fst
    let m : Measure (Sphered × Base) := (Λ ⊗ₘ q).map fun r => (r.1.2.1,r.2.1.1)
    have hκ : AEMeasurable freshPair m := by
      refine freshPair_ae (AEMeasurable.comp_measurable (g := fun d : Base => rootCaller (withBase d) true) ?_ measurable_snd)
      have h3 := h.root
      rw [← Measure.snd_compProd, Measure.snd, Measure.map_map measurable_fst.fst measurable_snd] at h3
      rwa [Measure.map_map measurable_snd m2]
    have mB : MeasurableEmbedding (Prod.map id tidyBase : Sphered × Base → Sphered × Base) := MeasurableEmbedding.id.prodMap tidyBase_emb
    have mD : Measurable (Prod.map id tidy : Sphered × Data → Sphered × Data) := measurable_id.prodMap hT
    have e1 : (Λ ⊗ₘ q.map tidy).map (fun r => (r.1.2.1,r.2)) = (m.bind freshPair).map (Prod.map id tidy) := by
      rw [hj, Measure.map_map m1 mT, show m.bind freshPair = _ from h.fresh.symm, Measure.map_map mD m1]; rfl
    have e2 : (Λ ⊗ₘ q.map tidy).map (fun r => (r.1.2.1,r.2.1.1)) = m.map (Prod.map id tidyBase) := by
      rw [hj, Measure.map_map m2 mT, Measure.map_map mB.measurable m2]; rfl
    rw [e1, e2]
    change _ = (m.map (Prod.map id tidyBase)).bind freshPair
    have hκ' : AEMeasurable freshPair (m.map (Prod.map id tidyBase)) := by
      refine mB.aemeasurable_map_iff.2 ?_
      refine ((Measure.measurable_map _ mD).comp_aemeasurable hκ).congr (ae_of_all _ fun e => ?_)
      exact (freshPair_tidy e).symm
    ext A hA
    rw [Measure.map_apply mD hA, Measure.bind_apply (mD hA) hκ, Measure.bind_apply hA hκ',
      lintegral_map' (f := fun e => freshPair e A) ((Measure.measurable_coe hA).comp_aemeasurable hκ') mB.measurable.aemeasurable]
    refine lintegral_congr fun e => ?_
    rw [show freshPair (Prod.map id tidyBase e) = _ from freshPair_tidy e, Measure.map_apply mD hA]
  · rw [hj]
    exact P192.ae_map_push mT (h.shown.mono fun r hr => realizes_tidy hr)

theorem joint_tidy (Λ : Measure Input) [SFinite Λ] (q : Kernel Input Data) [IsMarkovKernel q] :
    Λ ⊗ₘ q.map tidy = (Λ ⊗ₘ q).map (Prod.map id tidy) := Measure.compProd_map tidy_measurable

/-- **Every law with an exploration has a tidy one.** -/
theorem exists_tidy {Λ : Measure Input} [IsFiniteMeasure Λ] (h : HasExploration Λ) : ∃ q, IsExploration q Λ ∧ IsTidy q Λ := by
  obtain ⟨q,hq⟩ := h
  have := hq.markov
  refine ⟨q.map tidy,exploration_tidy hq,?_⟩
  unfold IsTidy
  rw [joint_tidy]
  exact P192.ae_map_push (measurable_id.prodMap tidy_measurable) (ae_of_all _ fun r => tidyBase_tidy _)

end CriticalFK.P1868
#print axioms CriticalFK.P1868.exists_tidy
