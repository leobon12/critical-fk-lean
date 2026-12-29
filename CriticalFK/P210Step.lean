import CriticalFK.P210Turn
import CriticalFK.P210Prod
import IGBlueprint.Lib.N5_3MarkedCellRead
import IGBlueprint.Lib.N21_2FinPush
import IGBlueprint.Lib.N40_4FinLva
import IGBlueprint.Lib.N15_6

/-! P210 (Lemma 6.5): one step of the tree. The curve of a node and the turned fields in its
pockets (fresh noise at the marks without a new pocket) are independent, and the fields have
the laws of the types of the children. -/
set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical
namespace CriticalFK.P210
open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N3_2 IGBlueprint.Lib.N5_3

def codeAt (n : ℕ) : BankMap × HField → HField := (exists_pocket_field_code 4 (markedSide n)).choose

/-- The turned field in the pocket of a mark. -/
def kid (n : ℕ) (q : Curve × HField) : HField := turn (codeAt n (markChart n q.1, q.2))

theorem measurable_kid (n : ℕ) : Measurable (kid n) :=
  measurable_turn.comp ((exists_pocket_field_code 4 (markedSide n)).choose_spec.1.comp
    (((measurable_markChart n).comp measurable_fst).prodMk measurable_snd))

abbrev Good (c : Curve) : Prop := c.Simple ∧ halfChord c

/-- The pocket of a mark. -/
def poc (c : Curve) (n : ℕ) : Pocket := incident c (rationalMark n)

theorem poc_of {c : Curve} (hc : Good c) {n : ℕ} (h : markValid c n) : (poc c n).ofChord c := (marked_incident_spec hc h).1

theorem poc_side {c : Curve} (hc : Good c) {n : ℕ} (h : markValid c n) : (poc c n).side = markedSide n := marked_incident_side hc h

theorem kid_eq {c : Curve} (hc : Good c) {n : ℕ} (h : markValid c n) (H : HField) :
    kid n (c, H) = turn ((poc c n).inPocket 4 H) :=
  congrArg turn ((exists_pocket_field_code 4 (markedSide n)).choose_spec.2 _ _ _ (poc_of hc h) (poc_side hc h) (markChart_spec hc h) H)

/-- Two marks which are the first of their pockets have different pockets. -/
theorem first_inj {c : Curve} (hc : Good c) {n m : ℕ} (hn : markFirst n c) (hm : markFirst m c)
    (h : (poc c n).dom = (poc c m).dom) : n = m := by
  have key : ∀ {a b : ℕ}, markFirst a c → markFirst b c → (poc c a).dom = (poc c b).dom → ¬ a < b := fun ha hb hd hl => by
    obtain ⟨h1, h2⟩ := (marked_same_disk hc hb.1 ha.1).1 hd
    exact (hb.2 _ hl ha.1).elim (fun h => h h1) fun h => h h2
  exact le_antisymm (not_lt.1 (key hm hn h.symm)) (not_lt.1 (key hn hm h))

/-- The curve of a node, a function of its field. -/
def cur (τ : Ty) : HField → Curve := if τ.live then graphPath 4 τ.word else fun _ => default

theorem measurable_cur (τ : Ty) : Measurable (cur τ) := by
  unfold cur
  split_ifs
  · exact (N15_6.fieldGraph_graphPath (by norm_num) τ.word_ready.1).1
  · exact measurable_const

def clw (τ : Ty) : Measure Curve := τ.law.map (cur τ)

instance (τ : Ty) : IsProbabilityMeasure (clw τ) := (Measure.isProbabilityMeasure_map_iff (measurable_cur τ).aemeasurable).2 inferInstance

theorem clw_live {τ : Ty} (h : τ.live) : clw τ = chordal 4 τ.word := by
  have h1 := N15_6.hasLawOn_graphPath (k := 4) (by norm_num) τ.word_ready.1
  rw [clw, cur, ite_eq_left h, ← Ty.word_field h]; exact h1.2

theorem pair_live {τ : Ty} (h : τ.live) : τ.law.map (fun H => (cur τ H, H)) = paired 4 τ.word := by
  obtain ⟨h1, h2⟩ := N15_6.fieldGraph_graphPath (k := 4) (by norm_num) τ.word_ready.1
  have h3 := N37_3.paired_snd (k := 4) (by norm_num) τ.word_ready.1
  rw [cur, ite_eq_left h, ← Ty.word_field h, ← h3, Measure.map_map (by fun_prop) measurable_snd]
  refine (Measure.map_congr (g := id) ?_).trans Measure.map_id
  filter_upwards [h2] with p hp
  exact Prod.ext hp rfl

/-- The mark `n` gives a child of a node with the curve `c`. A cell has itself as only child. -/
def val (τ : Ty) (c : Curve) (n : ℕ) : Prop := if τ.live then markFirst n c else n = 0

/-- The field of a child: the turned pocket field, or the noise. -/
def chd (τ : Ty) (n : ℕ) (c : Curve) (H ν : HField) : HField :=
  if val τ c n then (if τ.live then kid n (c, H) else H) else ν

theorem measurable_chd (τ : Ty) (n : ℕ) : Measurable fun q : (Curve × HField) × HField => chd τ n q.1.1 q.1.2 q.2 := by
  unfold chd val
  by_cases h : τ.live
  · simp only [h, ite_true]
    exact Measurable.ite ((measurable_markFirst n).preimage (measurable_fst.comp measurable_fst))
      ((measurable_kid n).comp measurable_fst) measurable_snd
  · simp only [h, ite_false]
    by_cases hn : n = 0
    · simp only [hn, ite_true]; exact measurable_snd.comp measurable_fst
    · simp only [hn, ite_false]; exact measurable_snd

/-- The type at the mark `n`. -/
def cty (τ : Ty) (n : ℕ) : Ty := τ.ct (markedSide n)

/-- Given the curve, the fields of the children have independent laws of their types. -/
theorem kids_given {τ : Ty} (h : τ.live) {c : Curve} (hc : Good c) {P : Measure HField} [IsProbabilityMeasure P]
    (hP : PocketFields 4 τ.word c P) :
    (P.prod (Measure.infinitePi fun n => (cty τ n).law)).map (fun p n => chd τ n c p.1 (p.2 n)) =
      Measure.infinitePi fun n => (cty τ n).law := by
  have h1 := mix_law (P := P) (fun n => (cty τ n).law) {n | markFirst n c} (G := fun n H => kid n (c, H))
    (fun n _ => (measurable_kid n).comp (by fun_prop)) ?_ fun n hn => ?_
  · refine Eq.trans ?_ h1
    congr 1
    funext p n
    simp only [chd, val, h, ite_true, mem_ofPred_eq]
  · rw [iIndepFun_iff_finset]
    intro s
    let e := Fintype.equivFin s
    let p : Fin (Fintype.card s) → Pocket := fun j => poc c (e.symm j).val
    have hv : ∀ j, markFirst ((e.symm j).val : ℕ) c := fun j => (e.symm j).val.2
    have h2 := hP.2 _ p (fun j => ⟨poc_of hc (hv j).1, Or.inr (Or.inl τ.word_legal)⟩) fun i j hij => by
      apply e.symm.injective
      exact Subtype.ext (Subtype.ext (first_inj hc (hv i) (hv j) hij))
    have h3 := (h2.comp (fun _ => turn) fun _ => measurable_turn).precomp e.injective
    refine h3.congr fun i => ae_of_all _ fun H => ?_
    have h4 : (e.symm (e i)) = i := e.symm_apply_apply i
    show turn ((poc c (e.symm (e i)).val).inPocket 4 H) = kid i.val (c, H)
    rw [h4]; exact (kid_eq hc i.val.2.1 H).symm
  · have h2 := (Ty.child_law h (poc_of hc hn.1) hP).2
    rw [poc_side hc hn.1] at h2
    rw [cty, ← h2]
    congr 1
    funext H
    exact kid_eq hc hn.1 H

/-- The kernel of a `Given` over the first coordinate is the conditional kernel. -/
theorem given_condKernel {X Y : Type} [MeasurableSpace X] [MeasurableSpace Y] [StandardBorelSpace Y] [Nonempty Y]
    {P : Measure (X × Y)} [IsProbabilityMeasure P] {K : X → Measure Y} (h : Given P Prod.fst Prod.snd K) :
    ∀ᵐ x ∂P.fst, K x = P.condKernel x := by
  obtain ⟨-, -, h3, h4, h5⟩ := h
  have key : ∀ B, MeasurableSet B → ∀ᵐ x ∂P.fst, K x B = P.condKernel x B := fun B hB => by
    have a1 : AEMeasurable (fun x => K x B) P.fst := (Measure.measurable_coe hB).comp_aemeasurable h3
    have a2 : Measurable fun x => P.condKernel x B := Kernel.measurable_coe _ hB
    refine AEMeasurable.ae_eq_of_forall_setLIntegral_eq a1 a2.aemeasurable ?_ ?_ fun A hA _ => ?_
    · refine ne_of_lt (lt_of_le_of_lt (lintegral_mono_ae (g := fun _ => 1) ?_) (by simp))
      filter_upwards [h4] with x hx; exact prob_le_one
    · exact ne_of_lt (lt_of_le_of_lt (lintegral_mono (g := fun _ => 1) fun _ => prob_le_one) (by simp))
    · have e1 : ∫⁻ x in A, K x B ∂P.fst = ∫⁻ ω in Prod.fst ⁻¹' A, K ω.1 B ∂P := by
        rw [← lintegral_indicator hA, ← lintegral_indicator (measurable_fst hA), Measure.fst,
          lintegral_map' (a1.indicator hA) measurable_fst.aemeasurable]
        rfl
      have e2 : P (A ×ˢ B) = ∫⁻ x in A, P.condKernel x B ∂P.fst := by
        conv_lhs => rw [← P.disintegrate P.condKernel]
        exact Measure.compProd_apply_prod hA hB
      rw [e1, ← h5 A B hA hB, ← e2]; rfl
  obtain ⟨C, hcount, hπ, -, hCm, hgen⟩ := N21_2Fin.exists_countable_pi Y
  have hall : ∀ᵐ x ∂P.fst, ∀ B ∈ C, K x B = P.condKernel x B := (ae_ball_iff hcount).2 fun B hB => key _ (hCm B hB)
  filter_upwards [hall, h4] with x x1 x2
  exact ext_of_generate_finite _ hgen hπ x1 (by rw [measure_univ, measure_univ])

/-- The noise of the children of a node. -/
def nse (τ : Ty) : Measure (ℕ → HField) := Measure.infinitePi fun n => (cty τ n).law

instance (τ : Ty) : IsProbabilityMeasure (nse τ) := by unfold nse; infer_instance

/-- **One step.** -/
theorem one_step (τ : Ty) :
    (τ.law.prod (nse τ)).map (fun p => (cur τ p.1, fun n => chd τ n (cur τ p.1) p.1 (p.2 n))) = (clw τ).prod (nse τ) := by
  by_cases h : τ.live
  · have hSB : StandardBorelSpace HField := LQGMetric.standardBorelSpace_distOn hWin
    have hne : Nonempty HField := ⟨0⟩
    have h1 := pair_live h
    have hP : IsProbabilityMeasure (paired 4 τ.word) := by
      rw [← h1]; exact (Measure.isProbabilityMeasure_map_iff ((measurable_cur τ).prodMk measurable_id).aemeasurable).2 inferInstance
    obtain ⟨K, hK, hR⟩ := N4_5ConditionalAll.C2 Ty.ordinary_four τ.word_ready
    have h2 := given_condKernel hK
    have h3 : (paired 4 τ.word).fst = clw τ := by
      rw [clw_live h]; exact N15_6.paired_fst (by norm_num) τ.word_ready.1
    have hF : Measurable fun p : (Curve × HField) × (ℕ → HField) => (fun (q : HField × (ℕ → HField)) n => chd τ n p.1.1 q.1 (q.2 n)) (p.1.2, p.2) :=
      measurable_pi_iff.2 fun n => (measurable_chd τ n).comp (measurable_fst.prodMk ((measurable_pi_apply n).comp measurable_snd))
    have h4 := fresh_law (P := paired 4 τ.word) (ν := nse τ) (ρ := nse τ)
      (F := fun c (q : HField × (ℕ → HField)) n => chd τ n c q.1 (q.2 n)) hF ?_
    · rw [h3] at h4
      rw [← h4]
      have h5 : ((τ.law).prod (nse τ)).map (fun p => ((cur τ p.1, p.1), p.2)) = (paired 4 τ.word).prod (nse τ) := by
        rw [← h1]
        have := Measure.map_prod_map τ.law (nse τ) (f := fun H => (cur τ H, H)) (g := id) ((measurable_cur τ).prodMk measurable_id) measurable_id
        rw [Measure.map_id] at this
        rw [this]; rfl
      rw [← h5]
      exact (Measure.map_map ((measurable_fst.comp measurable_fst).prodMk hF)
        ((((measurable_cur τ).comp measurable_fst).prodMk measurable_fst).prodMk measurable_snd)).symm
    · have hg : ∀ᵐ c ∂(paired 4 τ.word).fst, Good c := by
        rw [h3, clw_live h]; exact ae_legal_chord Ty.ordinary_four τ.word_legal
      filter_upwards [h2, hR, hg] with c c1 c2 c3
      rw [c1] at c2
      exact kids_given h c3 c2
  · obtain ⟨s, rfl⟩ : ∃ s, τ = .cell s := by
      rcases τ with _ | s | s
      · exact absurd trivial h
      · exact absurd trivial h
      · exact ⟨s, rfl⟩
    have h1 := mix_law (P := (Ty.cell s).law) (fun n => (cty (.cell s) n).law) {n | n = 0} (G := fun _ H => H) (fun _ _ => measurable_id)
      ?_ fun _ _ => Measure.map_id
    · have e1 : (fun p : HField × (ℕ → HField) => (cur (.cell s) p.1, fun n => chd (.cell s) n (cur (.cell s) p.1) p.1 (p.2 n))) =
          fun p => ((default : Curve), fun n => if n ∈ {n : ℕ | n = 0} then p.1 else p.2 n) := by
        funext p
        refine Prod.ext ?_ (funext fun n => ?_)
        · simp only [cur, h, ite_false]
        · simp only [chd, val, h, ite_false, mem_ofPred_eq]
      have hm : Measurable fun (p : HField × (ℕ → HField)) n => if n ∈ {n : ℕ | n = 0} then p.1 else p.2 n :=
        measurable_pi_iff.2 fun n => by
          by_cases hn : n ∈ {n : ℕ | n = 0}
          · simp only [hn, ite_true]; exact measurable_fst
          · simp only [hn, ite_false]; fun_prop
      have h3 := (indepFun_iff_map_prod_eq_prod_map_map (μ := (Ty.cell s).law.prod (nse (.cell s))) (f := fun _ => (default : Curve))
        measurable_const.aemeasurable hm.aemeasurable).1 (indepFun_const_left _ _)
      have h4 : ((Ty.cell s).law.prod (nse (.cell s))).map (fun p n => if n ∈ {n : ℕ | n = 0} then p.1 else p.2 n) = nse (.cell s) := by convert! h1
      rw [e1, h3, h4]
      congr 1
      rw [clw, show cur (.cell s) = fun _ => default from by funext H; simp only [cur, h, ite_false], Measure.map_const, Measure.map_const,
        measure_univ, measure_univ]
    · have : Subsingleton {n : ℕ | n = 0} := ⟨fun a b => Subtype.ext (a.2.trans b.2.symm)⟩
      exact iIndepFun.of_subsingleton

end CriticalFK.P210
