import CriticalFK.P1295Pass
import CriticalFK.P505

/-! P1295: plan for `P559.Gap7`, the areas of an actual continuation. PROVED here and in the
files P1295Root/Defs/Window/Limit/Match/Pass, with no gap: the root area (every entry), all
areas of a fresh entry, and for an inherited entry the passage from finite matching to an exact
matching of every limiting node of positive perimeter with a payload node. The gaps concern
only inherited entries. -/
noncomputable section
open Set MeasureTheory Filter Topology
open scoped Classical ENNReal NNReal
namespace CriticalFK.P1295
open I01 P559

/-- The payload runs
`diskQueryCaller J` in the capped disk J with `localizedDiskSeeds x D J`; `mapQuery x D` is the
same caller in the original map. Show equal area and initial perimeter at every address other
than the root. The identification D = d.disk is done: `P1291.entry_inherited`, `inherited_payload`,
`capped_across`; the first route is `P1291.runs_equal`. For the deeper nodes build the seed match
of `P657.SeedMatch` and apply `P843.Gap6_of`. Gap1 and Gap3 of P1292Plan are the like statements
for fresh queries: reuse them. `joinedDisk` exists for positive perimeter (P506). -/
def Gap1 : Prop :=
  I01.L7_15_birth_keys_actual → ∀ (Ω : Type) [MeasurableSpace Ω] (p : PrimaryData Ω)
    (F : LocalReaders) (L : BlockLimits Ω), IsBlockExtraction p F L → ∀ c, c.Separable →
    ∀ b bound, Covariant p F c b bound

/-- Two routes from slot
zero of the same disk make the same steps while both targets are on the survivor and not active;
so the query of `Invariant` detaches the child of e too (its anchor may differ, it is only read at
perimeter zero). One slot step is `P1291.fork_slot`, one trace `P1291.trace_fork`; new is the
switch to a bridge child or a terminal survivor: induct along the inherited chain b'.
Both children are fresh when r is not empty; then use `P843.fresh_replay` and `Gap6_of` for the
identical map. The perimeters at a root differ by at most one slot (`frameAt`), hence 2/P. -/
def Gap2 : Prop :=
  ∀ (Ω : Type) [MeasurableSpace Ω] (p : PrimaryData Ω)
    (F : LocalReaders) (L : BlockLimits Ω), IsBlockExtraction p F L → ∀ c, c.Separable →
    ∀ (b : Fin c.blocks) bound, Invariant p c b bound

/-- Fix i, a and a lower bound of the perimeter. Take b' = the longest inherited proper prefix of a.
The child on the way to a is not the terminal survivor (its perimeter tends to zero), and the
running minima of both sides before its birth stay above a random positive level: S08.P5_11 with
P5_11a (`StrictSwallow`, `StrictForkTransmission`). So the slots within η of the target stay on
the survivor, and none is active (the active slot is outermost). Tightness: a subsequence contradiction in the coupling of P657/P909/P910
(`NodeData`, `Joint`; inherited lists are windows, `P657.WindowGeometry`), see P149Strict too. -/
def Gap3 : Prop :=
  S08.P5_11 → I01.L7_15_birth_keys_actual → ∀ (Ω : Type) [MeasurableSpace Ω] (p : PrimaryData Ω)
    (F : LocalReaders) (L : BlockLimits Ω), IsBlockExtraction p F L → ∀ c, c.Separable →
    ∀ (b : Fin c.blocks) bound, ArcTight p c b bound

/-- Children of the first
caller of a fixed query with perimeter at least δP are jumps of its path of size at least δ/2,
apart from the terminal survivor. Their number is tight, because the limiting path is càdlàg with
a finite lifetime and is small at the end. Use the route coupling in S08.P5_11, `callerChildren`
(sorted by perimeter) and the law of the payload disk. Any source and any window are allowed. -/
def Gap4 : Prop :=
  S08.P5_11 → ∀ (Ω : Type) [MeasurableSpace Ω] (p : PrimaryData Ω)
    (F : LocalReaders) (L : BlockLimits Ω), IsBlockExtraction p F L → ∀ c, c.Separable →
    ∀ (b : Fin c.blocks) bound, ChildTight p F c b bound

/-- In one payload disk all source-zero queries
follow one branching exploration. Two of their nodes are the same disk, with the same area, or
different disks; the perimeters of different disks are different almost surely, because after the
separation of two branches the jump sizes have laws without atoms (P662 `JumpDistinct`, S07.L5_1,
the same-field family law in S08.P5_11, S09.P5_17 for the joint areas). -/
def Gap5 : Prop :=
  S08.P5_11 → S09.P5_17 → ∀ (Ω : Type) [MeasurableSpace Ω] (p : PrimaryData Ω)
    (F : LocalReaders) (L : BlockLimits Ω), IsBlockExtraction p F L → ∀ c, c.Separable →
    ∀ b : Fin c.blocks, ∀ᵐ x ∂jointEnvelope p L c, ∀ i, (x.2.2.2.1 (some b) i).1 = false →
      ∀ s s' : ℕ × S12.Address, s.2 ≠ [] → s'.2 ≠ [] → (diskEntryQuery s.1).1 = 0 →
        (diskEntryQuery s'.1).1 = 0 →
        0 < nodePerim (payloadTree (x.2.1 b).2 i (s.1+1) s.2) →
        nodePerim (payloadTree (x.2.1 b).2 i (s.1+1) s.2) =
          nodePerim (payloadTree (x.2.1 b).2 i (s'.1+1) s'.2) →
        nodeArea (payloadTree (x.2.1 b).2 i (s.1+1) s.2) =
          nodeArea (payloadTree (x.2.1 b).2 i (s'.1+1) s'.2)

/-- Given its perimeter l, a node is a
critical Boltzmann disk, and its area is of order (l/P)^2 up to logarithms, tight after scaling
(S03 volume law, S09.P5_17). So the event {perimeter at most δP, area at least ε} has small
probability, uniformly in the size, as δ tends to 0; pass to the limit with
`P1295.joint_open_le`. Absent nodes have perimeter and area zero by definition. -/
def Gap6 : Prop :=
  S09.P5_17 → ∀ (Ω : Type) [MeasurableSpace Ω] (p : PrimaryData Ω)
    (F : LocalReaders) (L : BlockLimits Ω), IsBlockExtraction p F L → ∀ c, c.Separable →
    ∀ b : Fin c.blocks, ∀ᵐ x ∂jointEnvelope p L c, ∀ i, (x.2.2.2.1 (some b) i).1 = false →
      ∀ a, a ≠ [] → nodePerim (continuation c b i x a) ≤ 0 → nodeArea (continuation c b i x a) = 0

/-- Perimeters of all nodes below the root agree in two copies with the same local
observations. It is a gap here only because the plan checker admits no gaps of another plan. -/
def Gap7 : Prop :=
  I01.L7_15_stabilization_actual → I01.L7_15_dense_actual → S09.P5_17 →
  ∀ (Ω : Type) [MeasurableSpace Ω] (p : PrimaryData Ω) (F : LocalReaders)
    (L : BlockLimits Ω), IsBlockExtraction p F L → ∀ c, c.Separable → ∀ b i,
    ∀ μ : Measure (BlockJoint c), IsProbabilityMeasure μ → μ ≪ jointEnvelope p L c →
      ∀ ρ, LocalJoining μ (localInput c b) ρ →
        ∀ᵐ v ∂ρ, ∀ a, a ≠ [] → nodePerim (continuation c b i v.1 a) =
          nodePerim (continuation c b i v.2 a)

theorem Gap7_of_shapes (h6 : P559.Gap6) : Gap7 := by
  intro hs hd ha Ω _ p F L hp c hc b i μ hμ hac ρ hρ
  filter_upwards [h6 hs hd ha Ω p F L hp c hc b i μ hμ hac ρ hρ] with v hv a hane
  exact perim_of_shape (hv a hane)

/-- The fresh clause of the density statement, on the joint records. -/
theorem fresh_equal (hd : I01.L7_15_dense_actual) {Ω : Type} [MeasurableSpace Ω]
    {p : PrimaryData Ω} {F : LocalReaders} {L : BlockLimits Ω} (hp : IsBlockExtraction p F L)
    {c : FiniteChartCode} (hc : c.Separable) (b : Fin c.blocks) :
    ∀ᵐ x ∂jointEnvelope p L c, ∀ i, (x.2.2.2.1 (some b) i).1 = true → ∀ a, a ≠ [] →
      payloadTree (x.2.1 b).2 i 0 a = continuation c b i x a := by
  refine Measure.ae_sum_iff.2 fun bound => ?_
  have h := (ae_allCharts p c _).1 (hd Ω p F L hp c hc b) bound
  refine ae_all_iff.2 fun i => ?_
  have hset : MeasurableSet {x : BlockJoint c | (x.2.2.2.1 (some b) i).1 = true →
      ∀ a, a ≠ [] → payloadTree (x.2.1 b).2 i 0 a = continuation c b i x a} := by
    have h1 : Measurable fun x : BlockJoint c => (x.2.2.2.1 (some b) i).1 := by fun_prop
    have h2 (a : S12.Address) : Measurable fun x : BlockJoint c => payloadTree (x.2.1 b).2 i 0 a := by
      unfold payloadTree; fun_prop
    have h3 (a : S12.Address) : Measurable fun x : BlockJoint c => continuation c b i x a := by
      unfold continuation; fun_prop
    refine (h1 (measurableSet_singleton true)).imp ?_
    simp only [ofPred_forall]
    exact MeasurableSet.iInter fun a => MeasurableSet.iInter fun _ =>
      measurableSet_eq_fun (h2 a) (h3 a)
  refine (ae_map_iff (measurable_limitJointAt p F L hp c).aemeasurable hset).2 ?_
  filter_upwards [h] with z hz
  exact (hz i).2

theorem Gap7_plan (h1 : Gap1) (h2 : Gap2) (h3 : Gap3) (h4 : Gap4) (h5 : Gap5) (h6 : Gap6)
    (h7 : Gap7) (hr : S08.P5_11) (hb : I01.L7_15_birth_keys_actual)
    (hread : I01.BlockReadoutBorel) (hcut : I01.ChartCutBorel) : P559.Gap7 := by
  intro hs hd _ ha Ω _ p F L hp c hc b i μ hμ hac ρ hρ
  have hm : ∀ j, Measurable (finiteJointAt p F c j) :=
    P1289.FiniteReaders_of hread hcut P505.FiniteFanRealization_of Ω p F L hp c hc
  have hroot := joining_both hac hρ (limit_root (b := b) hp hm)
  have hfresh := joining_both hac hρ (fresh_equal hd hp hc b)
  have hmatch := joining_both hac hρ (limit_match (b := b) hp hm
    (h1 hb Ω p F L hp c hc b) (h2 Ω p F L hp c hc b) (h3 hr hb Ω p F L hp c hc b)
    (h4 hr Ω p F L hp c hc b))
  have hties := joining_both hac hρ (h5 hr ha Ω p F L hp c hc b)
  have hzero := joining_both hac hρ (h6 ha Ω p F L hp c hc b)
  filter_upwards [hρ.2.2.2, hroot, hfresh, hmatch, hties, hzero,
    h7 hs hd ha Ω p F L hp c hc b i μ hμ hac ρ hρ] with v hobs hro hfr hma hti hze hper a
  have hpay : (v.1.2.1 b).2 = (v.2.2.1 b).2 := congrArg Prod.fst hobs
  have hmode : v.1.2.2.2.1 (some b) i = v.2.2.2.2.1 (some b) i :=
    congrFun (congrArg Prod.snd hobs) i
  by_cases hane : a = []
  · rw [hane, hro.1 i, hro.2 i, hpay]
  cases hf : (v.1.2.2.2.1 (some b) i).1 with
  | true =>
    have hf' := hf
    rw [hmode] at hf'
    rw [← hfr.1 i hf a hane, ← hfr.2 i hf' a hane, hpay]
  | false =>
    have hf' := hf
    rw [hmode] at hf'
    have hpa := hper a hane
    rcases le_or_gt (nodePerim (continuation c b i v.1 a)) 0 with hle | hpos
    · rw [hze.1 i hf a hane hle, hze.2 i hf' a hane (hpa ▸ hle)]
    · obtain ⟨s, h11, h12, h13, h14⟩ := hma.1 i hf a hane hpos
      obtain ⟨s', h21, h22, h23, h24⟩ := hma.2 i hf' a hane (hpa ▸ hpos)
      have e1 := sub_eq_zero.1 (abs_eq_zero.1 (le_antisymm h14 (abs_nonneg _)))
      have e2 := sub_eq_zero.1 (abs_eq_zero.1 (le_antisymm h24 (abs_nonneg _)))
      rw [← h13, ← h23, ← hpay]
      rw [← hpay] at e2
      exact hti.1 i hf s s' h11 h21 h12 h22 (e1 ▸ hpos) (by rw [e1, e2, hpa])

/-- The form for the time when the shapes of P1294 are proved: six gaps. -/
theorem Gap7_plan_shapes (h1 : Gap1) (h2 : Gap2) (h3 : Gap3) (h4 : Gap4) (h5 : Gap5) (h6 : Gap6)
    (hshape : P559.Gap6) (hr : S08.P5_11) (hb : I01.L7_15_birth_keys_actual)
    (hread : I01.BlockReadoutBorel) (hcut : I01.ChartCutBorel) : P559.Gap7 :=
  Gap7_plan h1 h2 h3 h4 h5 h6 (Gap7_of_shapes hshape) hr hb hread hcut

#print axioms Gap7_of_shapes
#print axioms Gap7_plan
end CriticalFK.P1295
