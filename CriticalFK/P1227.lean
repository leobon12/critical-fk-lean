import CriticalFK.P1227Start
import CriticalFK.P1227Law
import CriticalFK.P1227Sub
import CriticalFK.P909Plan
import CriticalFK.P652

/-! P1227: `P909.Gap2`, branching of the limit fan. Every fan has the law of a recursion driven by independent noise (`law_eq`, `P652.fan`); there the
children are recursions with their own windows (`child_world`), and the record of the root is independent of their worlds (`read_law`). -/
noncomputable section
open Set Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Classical
namespace CriticalFK.P1227
open S48 P658 P908 P909 P652

/-- Equal laws on almost every fibre. -/
theorem fibre_eq {A X Y W : Type} [MeasurableSpace A] [MeasurableSpace X] [MeasurableSpace Y] [MeasurableSpace W] {ν : Measure A} {μ : Measure X}
    {μ' : Measure Y} [SFinite ν] [SFinite μ] [SFinite μ'] {g : A → X → W} {g' : A → Y → W} (hg : Measurable (Function.uncurry g))
    (hg' : Measurable (Function.uncurry g')) (h : ∀ᵐ a ∂ν, μ.map (g a) = μ'.map (g' a)) :
    (ν.prod μ).map (fun p => (p.1, g p.1 p.2)) = (ν.prod μ').map fun p => (p.1, g' p.1 p.2) := by
  have m1 : Measurable fun p : A × X => (p.1, g p.1 p.2) := measurable_fst.prodMk hg
  have m2 : Measurable fun p : A × Y => (p.1, g' p.1 p.2) := measurable_fst.prodMk hg'
  refine Measure.ext fun S hS => ?_
  rw [Measure.map_apply m1 hS, Measure.map_apply m2 hS, Measure.prod_apply (m1 hS), Measure.prod_apply (m2 hS)]
  refine lintegral_congr_ae ?_
  filter_upwards [h] with a ha
  have hs : MeasurableSet (Prod.mk a ⁻¹' S) := measurable_prodMk_left hS
  have e := congrArg (fun m => m (Prod.mk a ⁻¹' S)) ha
  beta_reduce at e
  have n1 : Measurable (g a) := hg.comp measurable_prodMk_left
  have n2 : Measurable (g' a) := hg'.comp measurable_prodMk_left
  rw [Measure.map_apply n1 hs, Measure.map_apply n2 hs] at e
  exact e

variable {Ω Z : Type} [MeasurableSpace Ω] [MeasurableSpace Z] {T : TreeSpace Ω}

/-- Record of the root and samples of the children, from nodes, numbers and spare lists. -/
def pack (T : TreeSpace Ω) (w : Option (ℝ × ℝ)) (q : ((List ℕ → Ω) × P660.Marks) × (ℕ → ℕ → ℝ)) : LimitRich × (ℕ → (List ℕ → Ω) × P660.Marks) :=
  ((T.path (q.1.1 []), q.1.2 [] 0, reveal (P909.kid w (T.path (q.1.1 []))) fun k => q.1.2 [] (k + 1)), childOf w q.1.1 T q.1.2 q.2)

theorem measurable_pack (hT : IsDiskTree T) (w : Option (ℝ × ℝ)) : Measurable (pack T w) := by
  have hv : Measurable fun q : ((List ℕ → Ω) × P660.Marks) × (ℕ → ℕ → ℝ) => T.path (q.1.1 []) := hT.2.2.1.comp (by fun_prop)
  have hx : Measurable fun q : ((List ℕ → Ω) × P660.Marks) × (ℕ → ℕ → ℝ) => fun k => q.1.2 [] (k + 1) := by fun_prop
  have hk : ∀ i, Measurable fun q : ((List ℕ → Ω) × P660.Marks) × (ℕ → ℕ → ℝ) => P909.kid w (T.path (q.1.1 [])) i := fun i => (measurable_kid w i).comp hv
  refine (hv.prodMk (Measurable.prodMk (by fun_prop) (measurable_reveal.comp ((Measurable.of_eval hk).prodMk hx)))).prodMk (Measurable.of_eval fun i => ?_)
  have hU : Measurable fun q : ((List ℕ → Ω) × P660.Marks) × (ℕ → ℕ → ℝ) => q.2 i := by fun_prop
  have hM : Measurable fun q : ((List ℕ → Ω) × P660.Marks) × (ℕ → ℕ → ℝ) => fun b => q.1.2 (i :: b) := by fun_prop
  exact Measurable.prodMk (by fun_prop) (measurable_g2.comp ((hk i).prodMk (hM.prodMk (measurable_keep.comp ((hk i).prodMk (hx.prodMk hU))))))

theorem board_ae {Φ : FanSpace T Z} (h : IsFan Φ) :
    ∀ᵐ z ∂Φ.law, Board (P909.kid Φ.start (Φ.path z [])) (startRim Φ.start).lo (startRim Φ.start).hi (S07.sidePath (Φ.path z []) .left 0) :=
  (ae_of_ae_map (h.2.2.2.2.1 []).aemeasurable ((P660.node_law h []).ae_le (fine_ae h.1))).mono fun _ hz => kid_board (fine_of hz) h.2.2.1

theorem marks_law {Φ : FanSpace T Z} (h : IsFan Φ) : Φ.law.map Φ.marks = P660.marksLaw := by
  have := P660.unit_prob h.1
  have e := congrArg (Measure.map Prod.snd) h.2.2.2.2.2.2.1
  have m : Measurable fun z => (T.disk (Φ.node z []), Φ.marks z) := (h.1.2.1.comp (h.2.2.2.2.1 [])).prodMk h.2.2.2.2.2.1
  rw [Measure.map_map measurable_snd m, Measure.map_snd_prod, measure_univ, one_smul] at e
  exact e

theorem list_ae {Φ : FanSpace T Z} (h : IsFan Φ) : ∀ᵐ z ∂Φ.law, Dense' fun k => Φ.marks z [] (k + 1) := by
  have h1 := P652.marks_dense
  rw [← marks_law h] at h1
  exact (ae_of_ae_map h.2.2.2.2.2.1.aemeasurable h1).mono fun z hz u v => hz [] u v

theorem spare_ae : ∀ᵐ U ∂many ℕ listLaw, ∀ i, Dense' (U i) :=
  ae_all_iff.2 fun i => (measurePreserving_eval_infinitePi (fun _ : ℕ => listLaw) i).quasiMeasurePreserving.ae dense_ae

/-- Samples of the children, from their worlds. -/
def grow (f : (LoopDisk × ℝ) → unitInterval → Ω ⊕ (LoopDisk × ℝ)) (ω0 : Ω) (w : Option (ℝ × ℝ)) (p : LimitRich) (ξ : ℕ → World) (i : ℕ) :
    (List ℕ → Ω) × P660.Marks := ((restrictFan (fan (more T) f (toStart (kidStart w p.1 i))) ω0).node (ξ i), (ξ i).1.2)

theorem LimitBranch_of : LimitBranch := by
  intro Ω Z _ _ _ _ T Φ hΦ M hM
  have hT := hΦ.1
  have hF := hΦ.2.1
  have hw := hΦ.2.2.1
  have pT := hT.1
  have pΦ := hΦ.2.2.2.1
  have pM := hM.1
  have pu := P660.unit_prob hT
  obtain ⟨ω0⟩ : Nonempty Ω := nonempty_of_isProbabilityMeasure T.law
  obtain ⟨f, hf, ha, hu, κ, hR, hκ⟩ := exists_draw hT
  have hT' := more_tree hT
  have mA := measurable_all hΦ
  have mP := measurable_pack hT Φ.start
  have mR : Measurable (limitRich Φ) := (mP.comp ((mA.comp measurable_fst).prodMk measurable_snd)).fst.comp
    (measurable_id.prodMk (measurable_const (a := fun _ _ => (0 : ℝ)) : Measurable fun _ : Z => (fun _ _ => (0 : ℝ) : ℕ → ℕ → ℝ)))
  have mPA : Measurable fun q : Z × (ℕ → ℕ → ℝ) => pack T Φ.start ((Φ.node q.1, Φ.marks q.1), q.2) :=
    mP.comp ((mA.comp measurable_fst).prodMk measurable_snd)
  have hB := board_ae hΦ
  have hV : ∀ᵐ z ∂Φ.law, ∀ i, Valid (kidStart Φ.start (Φ.path z []) i) := hB.mono fun z hz i => kidStart_valid hz i
  refine ⟨mR.aemeasurable, hV, ?_⟩
  -- the larger space
  have mC : Measurable fun q : Z × (ℕ → ℕ → ℝ) => (q.1, (pack T Φ.start ((Φ.node q.1, Φ.marks q.1), q.2)).2) :=
    measurable_fst.prodMk (mP.comp ((mA.comp measurable_fst).prodMk measurable_snd)).snd
  refine ⟨(Φ.law.prod (many ℕ listLaw)).map fun q => (q.1, (pack T Φ.start ((Φ.node q.1, Φ.marks q.1), q.2)).2),
    (Measure.isProbabilityMeasure_map_iff mC.aemeasurable).2 inferInstance, ?_, ?_, ?_⟩
  · rw [Measure.map_map measurable_fst mC]
    exact (measurePreserving_fst (μ := Φ.law) (ν := many ℕ listLaw)).map_eq
  · -- the fans on the noise world
    have hvalid : ∀ s : P909.Start, Valid s → ∀ p, toStart s = some p → 0 ≤ p.1 ∧ p.1 < p.2 ∧ p.2 ≤ 1 := by
      rintro ⟨b, q⟩ h p hp
      cases b
      · exact absurd hp (by simp [toStart])
      · have : q = p := by simpa [toStart] using hp
        exact this ▸ h rfl
    have hfan' : ∀ w : Option (ℝ × ℝ), (∀ p, w = some p → 0 ≤ p.1 ∧ p.1 < p.2 ∧ p.2 ≤ 1) → IsFan (fan (more T) f w) := fun w h =>
      fan_isFan w hT' (more_free hT hF) h hf ha hu hR hκ
    have hfan : ∀ w : Option (ℝ × ℝ), (∀ p, w = some p → 0 ≤ p.1 ∧ p.1 < p.2 ∧ p.2 ≤ 1) → IsFan (restrictFan (fan (more T) f w) ω0) := fun w h =>
      restrict_isFan (hfan' w h) hT hF ω0
    have eΦ : Φ.law.map (fun z => (Φ.node z, Φ.marks z)) =
        worldLaw.map fun z => ((restrictFan (fan (more T) f Φ.start) ω0).node z, z.1.2) := law_eq hΦ (hfan Φ.start hw) rfl
    have mW := measurable_all (hfan Φ.start hw)
    obtain ⟨ν, hν, hread⟩ := read_law Φ.start hT' (more_free hT hF) hw hf ha hR hκ
    have mG : Measurable (Function.uncurry (grow (T := T) f ω0 Φ.start)) := by
      refine Measurable.of_eval fun i => ?_
      have h1 : Measurable fun q : LimitRich × (ℕ → World) => (kidStart Φ.start q.1.1 i, q.2 i) :=
        ((measurable_kidStart Φ.start i).comp measurable_fst.fst).prodMk (by fun_prop)
      exact (Measurable.of_eval fun b => (measurable_back ω0).comp ((measurable_node_start hT' hf b).comp h1)).prodMk (by fun_prop)
    have mJ : Measurable fun p : LimitRich × (ℕ → World) => (p.1, grow (T := T) f ω0 Φ.start p.1 p.2) := measurable_fst.prodMk mG
    -- record and children, on the noise world
    have key : (Φ.law.prod (many ℕ listLaw)).map (fun q => pack T Φ.start ((Φ.node q.1, Φ.marks q.1), q.2)) =
        (ν.prod (many ℕ worldLaw)).map fun p => (p.1, grow (T := T) f ω0 Φ.start p.1 p.2) := by
      have e1 : (Φ.law.prod (many ℕ listLaw)).map (fun q => pack T Φ.start ((Φ.node q.1, Φ.marks q.1), q.2)) =
          ((Φ.law.map fun z => (Φ.node z, Φ.marks z)).prod (many ℕ listLaw)).map (pack T Φ.start) := by
        have := (mA.measurePreserving Φ.law).prod (MeasurePreserving.id (many ℕ listLaw))
        rw [← this.map_eq, Measure.map_map mP this.measurable]; rfl
      have e2 := (mW.measurePreserving worldLaw).prod (MeasurePreserving.id (many ℕ listLaw))
      rw [e1, eΦ]
      refine (congrArg (Measure.map (pack T Φ.start)) e2.map_eq.symm).trans ?_
      rw [Measure.map_map mP e2.measurable, ← hread.map_eq, Measure.map_map mJ hread.measurable]
      refine Measure.map_congr ?_
      have h0 : ∀ᵐ z ∂worldLaw, (fan (more T) f Φ.start).node z [] = Sum.inl (back ω0 ((fan (more T) f Φ.start).node z [])) := by
        have h1 : ∀ᵐ x ∂(more T).law, x = Sum.inl (back ω0 x) := (embed_inl.ae_map_iff).2 (Eventually.of_forall fun ω => rfl)
        exact ae_of_ae_map ((hfan' _ hw).2.2.2.2.1 []).aemeasurable ((P660.node_law (hfan' _ hw) []).ae_le h1)
      have h2 : ∀ᵐ z ∂worldLaw, _ := board_ae (hfan' _ hw)
      have h3 : ∀ᵐ z ∂worldLaw, _ := list_ae (hfan' _ hw)
      filter_upwards [Measure.quasiMeasurePreserving_fst.ae h0, Measure.quasiMeasurePreserving_fst.ae h2, Measure.quasiMeasurePreserving_fst.ae h3,
        Measure.quasiMeasurePreserving_snd.ae spare_ae] with q g0 g1 g2 g3
      have ep : T.path ((restrictFan (fan (more T) f Φ.start) ω0).node q.1 []) = (fan (more T) f Φ.start).path q.1 [] := by
        change T.path (back ω0 ((fan (more T) f Φ.start).node q.1 [])) = (more T).path ((fan (more T) f Φ.start).node q.1 [])
        conv_rhs => rw [g0]
        rfl
      refine Prod.ext ?_ (funext fun i => ?_)
      · change (T.path ((restrictFan (fan (more T) f Φ.start) ω0).node q.1 []), q.1.1.2 [] 0,
          reveal (P909.kid Φ.start (T.path ((restrictFan (fan (more T) f Φ.start) ω0).node q.1 []))) fun k => q.1.1.2 [] (k + 1)) = _
        rw [ep]; rfl
      · have h4 := child_world Φ.start g1 g2 g3 i
        change ((fun b => back ω0 ((fan (more T) f Φ.start).node q.1 (i :: b))),
          kidMarks (P909.kid Φ.start (T.path ((restrictFan (fan (more T) f Φ.start) ω0).node q.1 [])) i) (fun k => q.1.1.2 [] (k + 1)) (fun b => q.1.1.2 (i :: b)) (q.2 i)) = _
        rw [ep]
        refine Prod.ext (funext fun b => ?_) (by have h5 := congrArg Prod.snd h4; exact h5)
        exact congrArg (back ω0) (congrFun (congrArg Prod.fst h4) b)
    -- the law of the record
    have hrich : Φ.law.map (limitRich Φ) = ν := by
      have e := congrArg (Measure.map Prod.fst) key
      rw [Measure.map_map measurable_fst mPA, Measure.map_map measurable_fst mJ] at e
      have e3 : (ν.prod (many ℕ worldLaw)).map Prod.fst = ν := (measurePreserving_fst (μ := ν) (ν := many ℕ worldLaw)).map_eq
      have e4 : (Φ.law.prod (many ℕ listLaw)).map (limitRich Φ ∘ Prod.fst) = Φ.law.map (limitRich Φ) := by
        rw [← Measure.map_map mR measurable_fst, (measurePreserving_fst (μ := Φ.law) (ν := many ℕ listLaw)).map_eq]
      exact e4.symm.trans (e.trans e3)
    have hVν : ∀ᵐ p ∂ν, ∀ i, Valid (kidStart Φ.start p.1 i) := by
      have m1 : MeasurableSet {p : LimitRich | ∀ i, Valid (kidStart Φ.start p.1 i)} := by
        simp only [ofPred_forall]
        exact .iInter fun i => ((measurable_kidStart Φ.start i).comp measurable_fst) measurableSet_valid
      rw [← hrich]
      exact (ae_map_iff mR.aemeasurable m1).2 hV
    have mL : Measurable fun q : Z × (ℕ → (List ℕ → Ω) × P660.Marks) => (limitRich Φ q.1, q.2) := (mR.comp measurable_fst).prodMk measurable_snd
    rw [Measure.map_map mL mC, hrich]
    refine key.trans ?_
    have mM : Measurable (Function.uncurry fun (p : LimitRich) (ξ : ℕ → M.N) (i : ℕ) => (M.node (kidStart Φ.start p.1 i) (ξ i), M.marks (ξ i))) := by
      refine Measurable.of_eval fun i => ?_
      have h1 : Measurable fun q : LimitRich × (ℕ → M.N) => (kidStart Φ.start q.1.1 i, q.2 i) :=
        ((measurable_kidStart Φ.start i).comp measurable_fst.fst).prodMk (by fun_prop)
      exact (Measurable.of_eval fun b => (hM.2.1 b).comp h1).prodMk (hM.2.2.1.comp (by fun_prop))
    refine fibre_eq mG mM (hVν.mono fun p hp => ?_)
    have hone : ∀ i, worldLaw.map (fun ξ : World => ((restrictFan (fan (more T) f (toStart (kidStart Φ.start p.1 i))) ω0).node ξ, ξ.1.2)) =
        M.law.map fun ξ => (M.node (kidStart Φ.start p.1 i) ξ, M.marks ξ) := fun i =>
      law_eq (hfan _ (hvalid _ (hp i))) (hM.2.2.2.1 _ (hp i)) rfl
    have r1 := Measure.infinitePi_map_pi (μ := fun _ : ℕ => worldLaw)
      (f := fun i (ξ : World) => ((restrictFan (fan (more T) f (toStart (kidStart Φ.start p.1 i))) ω0).node ξ, ξ.1.2))
      fun i => measurable_all (hfan _ (hvalid _ (hp i)))
    have r2 := Measure.infinitePi_map_pi (μ := fun _ : ℕ => M.law) (f := fun i ξ => (M.node (kidStart Φ.start p.1 i) ξ, M.marks ξ))
      fun i => measurable_all (hM.2.2.2.1 _ (hp i))
    refine r1.trans (Eq.trans ?_ r2.symm)
    congr 1
    funext i; exact hone i
  · -- the children are the sub-fans
    have hgood : ∀ᵐ q ∂Φ.law.prod (many ℕ listLaw), ∀ i, Sub Φ q.1 i ((pack T Φ.start ((Φ.node q.1, Φ.marks q.1), q.2)).2 i) := by
      filter_upwards [Measure.quasiMeasurePreserving_fst.ae hB, Measure.quasiMeasurePreserving_fst.ae (list_ae hΦ),
        Measure.quasiMeasurePreserving_snd.ae spare_ae] with q g1 g2 g3 i
      exact kid_sub Φ q.1 i g1 g2 (g3 i)
    exact (ae_map_iff mC.aemeasurable (measurableSet_all_sub hΦ)).2 hgood

/-- **The task.** -/
theorem Gap2_of : CriticalFK.P909.Gap2 := fun _ _ => LimitBranch_of

end CriticalFK.P1227

#print axioms CriticalFK.P1227.Gap2_of
#check (CriticalFK.P1227.Gap2_of : CriticalFK.P909.Gap2)
