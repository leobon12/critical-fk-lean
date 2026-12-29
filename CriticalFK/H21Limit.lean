import CriticalFK.H21Reach
import CriticalFK.P1785Limit
import CriticalFK.P1562
import CriticalFK.P1163Trees

/-! H21, second shared step, for `P1825.Gap3`: in the LIMIT record of a chart the tree at a node `a ≠ []` of an entry
is, below `a`, the primary limit tree below some address `e` (only the first coordinate, the code of the address,
differs). So everything known of the primary limit tree at almost every sample (no two equal jump sizes, positions
of the kept labels, order of the labels, the sides) holds at `a`. From `H21.same_ae` by `P1785.closed_limit`. -/
noncomputable section
open Set MeasureTheory Filter Topology
open scoped Classical ENNReal NNReal
namespace CriticalFK.H21
open I01 P559 P1295 P1665

/-- A node without the code of its address. -/
def bare (v : Unit ⊕ S12.PrimaryNode) : Unit ⊕ (S12.PrimaryNode × Unit) :=
  v.map id fun w => ((0, w.2), ())

theorem bare_continuous : Continuous bare :=
  Continuous.sumMap continuous_id ((continuous_const.prodMk continuous_snd).prodMk continuous_const)

/-- Below `a` the tree `T` is the tree `S` below `e`, up to the codes of the addresses. -/
def Below (T S : S12.PrimaryInput) (a e : S12.Address) : Prop := ∀ r, bare (T (a ++ r)) = bare (S (under e r))

theorem below_finite {x : PalmSample} {a e : S12.Address} {d d' : FanCaller (ST1.representative x.2.1.1.1)} {P unit : ℝ}
    (h : descendCaller x.2.1 d a = some d') (he : finiteCaller x e = some d') :
    Below (callerTree x.2.1 d P unit) (finitePrimary x P unit) a e := fun r => by
  have h1 : descendCaller x.2.1 d (a ++ r) = descendCaller x.2.1 d' r := by
    rw [P1163.descendCaller_append, h, Option.bind_some]
  have h2 : finiteCaller x (under e r) = descendCaller x.2.1 d' r := by
    rw [finiteCaller_under, he, Option.bind_some]
  simp only [callerTree, finitePrimary, h1, h2]
  cases descendCaller x.2.1 d' r <;> rfl

variable {Ω : Type} [MeasurableSpace Ω] {p : PrimaryData Ω} {F : LocalReaders} {L : BlockLimits Ω}

/-- The node `a` of entry `i` is absent or one of the first `n` addresses serves. -/
def BelowC (c : FiniteChartCode) (b : Fin c.blocks) (i : ℕ) (a : S12.Address) (n : ℕ) : Set (BlockJoint c) :=
  {x | continuation c b i x a = .inl () ∨ ∃ e ∈ (firsts n).filter (· ≠ []), Below (continuation c b i x) x.1 a e}

theorem isClosed_belowC (c : FiniteChartCode) (b : Fin c.blocks) (i : ℕ) (a : S12.Address) (n : ℕ) :
    IsClosed (BelowC c b i a n) := by
  have h : BelowC c b i a n = {x | continuation c b i x a = .inl ()} ∪
      ⋃ e ∈ (firsts n).filter (· ≠ []), ⋂ r, {x | bare (continuation c b i x (a ++ r)) = bare (x.1 (under e r))} := by
    ext x; simp [BelowC, Below]
  rw [h]
  refine IsClosed.union ?_ (isClosed_biUnion_finset fun e _ => isClosed_iInter fun r => ?_)
  · have := (P1562.present_open.preimage (continuous_cont (c := c) (b := b) (i := i) (a := a))).isClosed_compl
    convert this using 1
    ext x; simp
  · exact isClosed_eq (bare_continuous.comp continuous_cont)
      (bare_continuous.comp ((continuous_apply _).comp continuous_fst))

/-- **In the limit every node below the root of an entry is a node of the primary limit tree**, with all that is
below it, for every entry, fresh or not; and this node is not the root of the primary tree. -/
theorem below_ae (h1 : CriticalFK.S48.TreeExists) (h3 : CriticalFK.S48.FanTheorem) (hp : IsBlockExtraction p F L)
    (c : FiniteChartCode) (hc : c.Separable) (b : Fin c.blocks) (i : ℕ) : ∀ᵐ x ∂jointEnvelope p L c,
      ∀ a : S12.Address, a ≠ [] → continuation c b i x a = .inl () ∨ ∃ e, e ≠ [] ∧ Below (continuation c b i x) x.1 a e := by
  have hm : ∀ j, Measurable (finiteJointAt p F c j) :=
    P1289.FiniteReaders_of P967.readout_borel P967.cut_borel P505.FiniteFanRealization_of Ω p F L hp c hc
  refine ae_all_iff.2 fun a => ae_all_iff.2 fun ha => ?_
  have key : ∀ᵐ z ∂allChartMeasure p c, ∃ n, limitJointAt p L c z ∈ BelowC c b i a n := by
    refine P1785.closed_limit hp hm (isClosed_belowC c b i a)
      (fun n n' h x hx => hx.imp_right fun ⟨e, he, h1⟩ => ⟨e, Finset.filter_subset_filter _ (firsts_mono h) he, h1⟩) fun bound => ?_
    filter_upwards [same_ae h1 h3 hp.1 c bound] with z hz
    obtain ⟨E, hE⟩ := hz (some b) i a ha
    obtain ⟨n, hn⟩ := firsts_cover E
    refine ⟨n, hE.mono fun j hj => ?_⟩
    change continuation c b i (finiteJointAt p F c j z) a = .inl () ∨ ∃ e ∈ (firsts n).filter (· ≠ []),
      Below (continuation c b i (finiteJointAt p F c j z)) (finiteJointAt p F c j z).1 a e
    rw [finite_continuation]
    cases hd : finiteEntry p c b j i z with
    | none => exact .inl rfl
    | some d =>
      simp only [Option.map_some, Option.getD_some]
      cases hd' : descendCaller (p.finite j z.1).2.1 d a with
      | none => left; simp only [callerTree, hd']
      | some d' =>
        obtain ⟨e, he, h0, h4⟩ := hj d hd d' hd'
        exact .inr ⟨e, Finset.mem_filter.2 ⟨hn he, h0⟩, below_finite hd' h4⟩
  refine Measure.ae_sum_iff.2 fun bound => ?_
  have hms : MeasurableSet {x : BlockJoint c | ∃ n, x ∈ BelowC c b i a n} := by
    have hbo := (P1290.nice_joint c).bo
    rw [ofPred_exists]
    exact MeasurableSet.iUnion fun n => (isClosed_belowC c b i a n).measurableSet
  refine ((ae_map_iff (measurable_limitJointAt p F L hp c).aemeasurable hms).2
    ((ae_allCharts p c _).1 key bound)).mono fun x hx => ?_
  obtain ⟨n, hn⟩ := hx
  exact hn.imp_right fun ⟨e, he, h⟩ => ⟨e, (Finset.mem_filter.1 he).2, h⟩

end CriticalFK.H21
