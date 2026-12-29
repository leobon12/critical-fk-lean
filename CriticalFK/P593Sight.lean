import CriticalFK.P593Defs
import CriticalFK.P593Factor
import CriticalFK.P1785
import CriticalFK.P887Same

/-! P593: root shapes are read from the sight by one map for all extractions (from P1785); the maps `h` from the shapes and
the areas. -/
noncomputable section
open Set MeasureTheory
open scoped ENNReal NNReal Classical
namespace CriticalFK.P593
open I01
open P887 (BlockRecord)

instance shape_standard : StandardBorelSpace Shape := inferInstance
instance shapes_standard : StandardBorelSpace (ℕ → Shape) := @StandardBorelSpace.pi_countable ℕ _ _ _ fun _ => shape_standard

/-! Nodes from shape and area. -/

/-- The node with this shape and this area. -/
def glue (v : Shape × ℝ≥0∞) : Unit ⊕ S12.PrimaryNode :=
  v.1.elim .inl fun s => .inr (s.1,s.2.1,s.2.2.1,s.2.2.2.1,s.2.2.2.2.1,v.2,s.2.2.2.2.2)

theorem glue_eq (v : Unit ⊕ S12.PrimaryNode) : glue (P559.nodeShape v,P559.nodeArea v) = v := by cases v <;> rfl

theorem elim_measurable {A B C D : Type} [MeasurableSpace A] [MeasurableSpace B] [MeasurableSpace C] [MeasurableSpace D]
    {f : A × B → D} {g : A × C → D} (hf : Measurable f) (hg : Measurable g) :
    Measurable fun q : A × (B ⊕ C) => q.2.elim (fun b => f (q.1,b)) fun c => g (q.1,c) := by
  have h := (hf.sumElim hg).comp (MeasurableEquiv.prodSumDistrib A B C).measurable
  convert h using 1
  funext ⟨a, v⟩
  cases v <;> rfl

theorem glue_measurable : Measurable glue := by
  have hg : Measurable fun q : ℝ≥0∞ × P559.NodeShape => (.inr (q.2.1,q.2.2.1,q.2.2.2.1,q.2.2.2.2.1,q.2.2.2.2.2.1,q.1,q.2.2.2.2.2.2) : Unit ⊕ S12.PrimaryNode) := by
    refine measurable_inr.comp ?_
    have h := (measurable_snd : Measurable fun q : ℝ≥0∞ × P559.NodeShape => q.2)
    exact h.fst.prodMk (h.snd.fst.prodMk (h.snd.snd.fst.prodMk (h.snd.snd.snd.fst.prodMk
      (h.snd.snd.snd.snd.fst.prodMk (measurable_fst.prodMk h.snd.snd.snd.snd.snd)))))
  exact (elim_measurable (f := fun q : ℝ≥0∞ × Unit => (.inl q.2 : Unit ⊕ S12.PrimaryNode)) (measurable_inl.comp measurable_snd) hg).comp
    measurable_swap

theorem nodeShape_measurable : Measurable P559.nodeShape := by
  have hg : Measurable fun v : S12.PrimaryNode => (v.1,v.2.1,v.2.2.1,v.2.2.2.1,v.2.2.2.2.1,v.2.2.2.2.2.2) := by
    have h := (measurable_id : Measurable fun v : S12.PrimaryNode => v)
    exact h.fst.prodMk (h.snd.fst.prodMk (h.snd.snd.fst.prodMk (h.snd.snd.snd.fst.prodMk
      (h.snd.snd.snd.snd.fst.prodMk h.snd.snd.snd.snd.snd.snd))))
  have h : Measurable (Sum.elim (fun u : Unit => (.inl u : Shape)) fun v : S12.PrimaryNode =>
      (.inr (v.1,v.2.1,v.2.2.1,v.2.2.2.1,v.2.2.2.2.1,v.2.2.2.2.2.2) : Shape)) :=
    measurable_inl.sumElim (measurable_inr.comp hg)
  convert h using 1
  funext v
  cases v <;> rfl

/-- **The maps h**, from root shapes, lower shapes and areas. -/
theorem finds_of (h1 : Reads rootShapes) (h2 : Reads lowerShapes) (h3 : AreasRead) :
    ∃ h : ℕ → Sight → TreeArray, (∀ n, Measurable (h n)) ∧ Finds h := by
  obtain ⟨H1, m1, e1⟩ := h1
  obtain ⟨H2, m2, e2⟩ := h2
  obtain ⟨H3, m3, e3⟩ := h3
  let S : ℕ → Sight → ℕ → S12.Address → Shape := fun n s i a => if a = [] then H1 n s i else H2 n s i a
  have mS : ∀ n, Measurable (S n) := fun n => measurable_pi_iff.2 fun i => measurable_pi_iff.2 fun a => by
    by_cases ha : a = []
    · simp only [S, ha, ite_true]; exact (measurable_pi_apply i).comp (m1 n)
    · simp only [S, ha, ite_false]; exact (measurable_pi_apply a).comp ((measurable_pi_apply i).comp (m2 n))
  refine ⟨fun n s i a => glue (S n s i a,H3 (s,S n s) i a), fun n => measurable_pi_iff.2 fun i => measurable_pi_iff.2 fun a => ?_,
    fun Ω _ p F L hp c hc b => ?_⟩
  · exact glue_measurable.comp (((measurable_pi_apply a).comp ((measurable_pi_apply i).comp (mS n))).prodMk
      ((measurable_pi_apply a).comp ((measurable_pi_apply i).comp (m3.comp (measurable_id.prodMk (mS n))))))
  · filter_upwards [e1 Ω p F L hp c hc b, e2 Ω p F L hp c hc b, e3 Ω p F L hp c hc b] with z z1 z2 z3
    have eS : S (terminals c b) (sight L c b z) = shapes (trees L c b z) := by
      funext i a
      by_cases ha : a = []
      · simp only [S, ha, ite_true, z1]; rfl
      · simp only [S, ha, ite_false, z2, lowerShapes]; rfl
    funext i a
    rw [eS, z3]
    exact glue_eq _

/-! The roots. -/

/-- The record of a block with normalised labels. -/
def normalRecord (w : BlockRecord) : BlockRecord := ((w.1.1,normalModes w.1.2),normalTrees w.1.2 w.2)

theorem normalModes_measurable : Measurable normalModes :=
  measurable_pi_iff.2 fun i => P599.normalMode_measurable.comp (measurable_pi_apply i)

theorem normalTrees_measurable : Measurable fun v : ModeArray × TreeArray => normalTrees v.1 v.2 :=
  measurable_pi_iff.2 fun i => by
    have h : Measurable fun v : ModeArray × TreeArray => (v.1 i,v.2 i) :=
      ((measurable_pi_apply i).comp measurable_fst).prodMk ((measurable_pi_apply i).comp measurable_snd)
    exact P599.normalTree_measurable.comp h

theorem normalRecord_measurable : Measurable normalRecord :=
  (measurable_fst.fst.prodMk (normalModes_measurable.comp measurable_fst.snd)).prodMk
    (normalTrees_measurable.comp (measurable_fst.snd.prodMk measurable_snd))

/-- A reading of the trees which is determined by the sight on one Borel set of raw records, for each number of terminals. -/
theorem reads_of_set {Z : Type} [MeasurableSpace Z] [StandardBorelSpace Z] [Nonempty Z] {Ψ : TreeArray → Z} (hΨ : Measurable Ψ)
    (R : ℕ → Set BlockRecord) (hR : ∀ n, MeasurableSet (R n))
    (h : ∀ n, ∀ v ∈ R n, ∀ w ∈ R n, (normalRecord v).1 = (normalRecord w).1 → Ψ (normalRecord v).2 = Ψ (normalRecord w).2)
    (ha : Always fun L c b z => (((L.actual c b z).2,(L.cut c z).2.1 (some b)),(L.cut c z).2.2 (some b)) ∈ R (terminals c b)) :
    Reads Ψ := by
  choose H mH eH using fun n => factor_of_set (hR n) (a := fun w => (normalRecord w).1) (b := fun w => Ψ (normalRecord w).2)
    normalRecord_measurable.fst (hΨ.comp normalRecord_measurable.snd) (h n)
  refine ⟨H, mH, fun Ω _ p F L hp c hc b => ?_⟩
  filter_upwards [ha Ω p F L hp c hc b] with z hz
  exact eH _ _ hz

theorem rootShapes_measurable : Measurable rootShapes :=
  measurable_pi_iff.2 fun i => nodeShape_measurable.comp ((measurable_pi_apply []).comp (measurable_pi_apply i))

/-- **Root shapes**, by P1785. -/
theorem roots_read (h1 : CriticalFK.S48.TreeExists) (h3 : CriticalFK.S48.FanTheorem) : Reads rootShapes := by
  refine reads_of_set rootShapes_measurable (fun n => ⋂ i, P1785.Raw (decide (i < n)) i)
    (fun n => .iInter fun i => P1785.measurable_raw _ i) (fun n v hv w hw e => ?_) fun Ω _ p F L hp c hc b => ?_
  · funext i
    have key : ∀ v ∈ ⋂ i, P1785.Raw (decide (i < n)) i, P1785.Rec (decide (i < n)) i (normalRecord v).1.1 ((normalRecord v).1.2 i) ((normalRecord v).2 i) := by
      intro v hv
      have h := (P1785.rec_of_raw (mem_iInter.1 hv i)).convert (r := 1) one_pos
      rwa [P887.convertPayload_one, P887.convertTree_one] at h
    have k1 := key v hv
    rw [e] at k1
    exact k1.unique (key w hw)
  · have hm := P1289.FiniteReaders_of P967.readout_borel P967.cut_borel P505.FiniteFanRealization_of Ω p F L hp c hc
    filter_upwards [ae_all_iff.2 fun i => P1785.raw_ae h1 h3 hp (b := b) hm i] with z hz
    exact mem_iInter.2 hz

end CriticalFK.P593
