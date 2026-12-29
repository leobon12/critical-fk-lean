import CriticalFK.P1300Same
import CriticalFK.P1300Ratio
import CriticalFK.P1297Endpoints
import CriticalFK.P1117Final
import CriticalFK.P1302Borel
import CriticalFK.P1302Codes
import CriticalFK.P1116Main
import CriticalFK.P161

/-! P1300: the key likelihood from single raw keys. One explicit weight of a raw key carries all
words, runs and fillings; the actual mass and the reference mass of a key are both this weight
times a continuous function of (S,Z). -/
noncomputable section
open Set MeasureTheory ProbabilityTheory Filter Topology
open scoped Classical ENNReal BigOperators
namespace CriticalFK.P1300
open I01

abbrev Macro := ChartScales × (ℕ → ℝ)

/-- True weights of the marked steps, runs and terminal fillings which one block retains. -/
def blockWords {c : FiniteChartCode} {b : Fin c.blocks} (a : BlockAtom c b) : ℝ≥0∞ :=
  (∏ i, ∏ k, ENNReal.ofReal (S08.moveWeight S03.cStar S03.f S03.gTilde (a.1.1.1.2 i k).1) *
    stepDecorationMass (a.1.1.1.2 i k).1 (a.1.1.1.2 i k).2) *
  (∏ j, S13.chunkMass (a.1.1.2.1 j) (a.1.1.2.2 j)) *
  ∏ j, S13.terminalAtomMass (some (a.2 j).1) (a.2 j)

/-- True weights of the raw words of the nuisance sweeps. -/
def nuisanceWords {c : FiniteChartCode} (n : NuisanceStage c) : ℝ≥0∞ :=
  ∏ i, if c.sweepRetained i.val then 1 else P1297.rawWordWeight (n.2.2 i)

/-- Number of sweeps of a block, of nuisance sweeps, of nuisance chunks. -/
def blockSweeps (c : FiniteChartCode) (b : Fin c.blocks) : ℕ := (compiledLayout c b).sweeps.length
def freeSweeps (c : FiniteChartCode) : ℕ :=
  (Finset.univ.filter fun i : Fin c.key.schema.sweeps => ¬ c.sweepRetained i.val).card
def freeChunks (c : FiniteChartCode) : ℕ :=
  (Finset.univ.filter fun j : Fin c.key.schema.chunks => ¬ c.chunkRetained j).card

/-- Rank of the image lattice of one block. -/
def blockRank (R : At.Rules) (c : FiniteChartCode) (b : Fin c.blocks) : ℕ :=
  Module.finrank ℤ ((At.compiledProgram R c).compile.lattice b)

/-- Order of the reference mass of one block atom: a duration costs 1/T with T = `peelingTime P`,
every free row costs 1/P, and the two endpoints of a retained sweep are not free. -/
def blockScale (R : At.Rules) (c : FiniteChartCode) (b : Fin c.blocks) (P : ℝ) : ℝ :=
  F05.peelingTime P ^ (-(blockSweeps c b : ℤ)) *
    P ^ (2 * (blockSweeps c b : ℤ) - blockRank R c b)

/-- Order of the reference mass of the nuisance stage given the blocks. -/
def nuisanceScale (R : At.Rules) (c : FiniteChartCode) (P : ℝ) : ℝ :=
  F05.peelingTime P ^ (-(freeSweeps c : ℤ)) *
    P ^ (2 * (freeSweeps c : ℤ) + (∑ b, (blockRank R c b : ℤ)) - c.firsts) *
    Real.sqrt P ^ (-(freeChunks c : ℤ))

/-- Order of the mass of a whole key: the ranks cancel. -/
def keyScale (c : FiniteChartCode) (P : ℝ) : ℝ :=
  F05.peelingTime P ^ (-((∑ b, (blockSweeps c b : ℤ)) + freeSweeps c)) *
    P ^ (2 * ((∑ b, (blockSweeps c b : ℤ)) + freeSweeps c) - c.firsts) *
    Real.sqrt P ^ (-(freeChunks c : ℤ))

def blockWeight (R : At.Rules) (c : FiniteChartCode) (b : Fin c.blocks) (P : ℝ)
    (a : BlockAtom c b) : ℝ := blockScale R c b P * (blockWords a).toReal

def nuisanceWeight (R : At.Rules) (c : FiniteChartCode) (P : ℝ) (n : NuisanceStage c) : ℝ :=
  nuisanceScale R c P * (nuisanceWords n).toReal

/-- The explicit weight of a raw key; it does not depend on the readers. -/
def keyWeight (c : FiniteChartCode) (P : ℝ) (k : RawChartKey c) : ℝ :=
  keyScale c P * ((∏ b, (blockWords (k.1 b)).toReal) * (nuisanceWords k.2).toReal)

theorem zpow_sum' {x : ℝ} (hx : x ≠ 0) {ι : Type} (I : Finset ι) (n : ι → ℤ) :
    x ^ (∑ i ∈ I, n i) = ∏ i ∈ I, x ^ n i := by
  induction I using Finset.induction_on with
  | empty => simp
  | insert a I ha ih => rw [Finset.sum_insert ha, Finset.prod_insert ha, zpow_add₀ hx, ih]

theorem peelingTime_pos {P : ℝ} (hP : 1 < P) : 0 < F05.peelingTime P := by
  have := Real.log_pos hP
  have : 0 < P := by linarith
  unfold F05.peelingTime
  positivity

/-- The weights of the two stages of the reference multiply to the weight of the key. -/
theorem keyWeight_eq (R : At.Rules) (c : FiniteChartCode) {P : ℝ} (hP : 1 < P)
    (k : RawChartKey c) :
    (∏ b, blockWeight R c b P (k.1 b)) * nuisanceWeight R c P k.2 = keyWeight c P k := by
  have hT := (peelingTime_pos hP).ne'
  have hP0 : P ≠ 0 := by linarith
  have e : (∏ b, blockScale R c b P) * nuisanceScale R c P = keyScale c P := by
    have h1 : -((∑ b, (blockSweeps c b : ℤ)) + freeSweeps c) =
        (∑ b, -(blockSweeps c b : ℤ)) + -(freeSweeps c : ℤ) := by
      rw [Finset.sum_neg_distrib]; ring
    have h2 : 2 * ((∑ b, (blockSweeps c b : ℤ)) + freeSweeps c) - c.firsts =
        (∑ b, (2 * (blockSweeps c b : ℤ) - blockRank R c b)) +
          (2 * (freeSweeps c : ℤ) + (∑ b, (blockRank R c b : ℤ)) - c.firsts) := by
      rw [Finset.sum_sub_distrib, ← Finset.mul_sum]; ring
    unfold blockScale nuisanceScale keyScale
    rw [Finset.prod_mul_distrib, h1, h2, zpow_add₀ hT, zpow_add₀ hP0, zpow_sum' hT, zpow_sum' hP0]
    ring
  unfold blockWeight nuisanceWeight keyWeight
  rw [Finset.prod_mul_distrib, ← e]
  ring

/-- Keys which the reference can produce and whose discrepancies are typical. -/
def KeyOk (R : At.Rules) {Ω : Type} [MeasurableSpace Ω] (p : PrimaryData Ω)
    (c : FiniteChartCode) (j : ℕ) (k : RawChartKey c) : Prop :=
  At.completedReferenceLaw R c (p.scale j) {k} ≠ 0 ∧ KeyTypical c (p.scale j) k

/-- Every ring which a sweep or a designated jump exposes has its two sides equal up to P^(3/4).
The key does not record the inner sides in the NUISANCE sweeps. Without this event a marked map
whose jump crosses a cutoff by its inner side alone has a tiny positive mass and wrong ranks. -/
def SidesBalanced (c : FiniteChartCode) (P : ℝ) (x : PalmSample) (m : MosaicMarks) : Prop :=
  ∀ p ∈ finiteMosaicPieces x P c.key.requests m, ∀ e ∈ p.events, ∀ s runs,
    e.step = F14.Step.face s runs → |(runs.sum : ℝ) - runs.length| ≤ P ^ (3/4 : ℝ)

/-- The cut at which a request begins, and the cut at which it ends. -/
def beginsAt : MosaicRequest → Option MosaicTime
  | .sweep _ t _ | .terminal _ t | .chunk _ _ t _ | .central t _ => some t
  | _ => none
def endsAt : MosaicRequest → Option MosaicTime
  | .sweep _ _ u | .chunk _ _ _ u | .central _ u => some u
  | _ => none

/-- A mark which begins a piece ends another one: two different marks do not stand for one cut. This is
syntax of the requests. -/
def Linked (q : MosaicRequests) : Prop :=
  ∀ r ∈ q, ∀ (lo hi : ℚ) (k : ℕ), beginsAt r = some (.mark lo hi k) →
    ∃ r' ∈ q, endsAt r' = some (.mark lo hi k)

/-- No step is forgotten between two pieces of one caller: a piece which begins after the start of its
caller begins where a sweep or a jump of the same caller ends. -/
def NoGap {x : PalmSample} (l : List (MosaicPiece x)) : Prop :=
  ∀ p ∈ l, 0 < p.first → ∃ q ∈ l, q.request.address = p.request.address ∧
    (q.request.isSweep = true ∨ q.request.isJump = true) ∧ q.last = p.first

/-- Every caller which the chart uses has a terminal, and the disk cut off by a designated jump is explored or retained. The other
charts leave out a disk without a triangle. -/
def Closed (c : FiniteChartCode) (x : PalmSample) (l : List (MosaicPiece x)) : Prop :=
  (∀ a ∈ P1302.callers c, ∃ t, MosaicRequest.terminal a t ∈ mosaicRequests c.key.requests) ∧
  ∀ p ∈ l, p.request.isJump = true → p.first ∈ P1302.entered c x p.request.address

/-- In front of every designated jump lies a sweep of the same caller which ends at a designated jump, at this step. -/
def Tight {x : PalmSample} (l : List (MosaicPiece x)) : Prop :=
  ∀ p ∈ l, p.request.isJump = true → ∃ q ∈ l, (∃ t i, q.request = .sweep p.request.address t (.beforeJump i)) ∧ q.last = p.first

/-- The good charts: balanced rings, nothing forgotten, nothing left open. -/
def Balanced (c : FiniteChartCode) (P : ℝ) (x : PalmSample) (m : MosaicMarks) : Prop :=
  SidesBalanced c P x m ∧ Linked (mosaicRequests c.key.requests) ∧
    NoGap (finiteMosaicPieces x P c.key.requests m) ∧
    Closed c x (finiteMosaicPieces x P c.key.requests m) ∧ Tight (finiteMosaicPieces x P c.key.requests m) ∧ [0] ∈ P1302.callers c

namespace Borel
open P564
section
variable {k : ℕ} {M : ST1.F (ST4.size k)} {t : ST1.Flag (ST4.size k)}

theorem trace_tape (a : S12.Address) : Measurable (β := List (Ev (corner M))) fun u : Seeds =>
    mosaicTrace (tapeAt M t (ST1.cornerMarks _,u)) a :=
  measurable_varying (B := List (Ev (corner M))) (f := fun u (o : Option (Cl (corner M))) =>
    (o.map (callerTrace (k := k) (corner M,u))).getD []) (fun o => by
      cases o with
      | none => exact (measurable_const : Measurable fun _ : Seeds => ([] : List (Ev (corner M))))
      | some c => exact callerTrace_measurable (corner M) c) (mosaicCaller_measurable (corner M) t a)
end

/-- A reader of the map, the flag and one trace is Borel. -/
theorem trace_reader {B : Type} [MeasurableSpace B] (a : S12.Address)
    (g : (k : ℕ) → (M : ST1.F (ST4.size k)) → ST1.Flag (ST4.size k) → List (PeelEvent (ST1.representative M)) → B) :
    Measurable fun x : PalmSample => g x.1 x.2.1.1.1 x.2.2 (mosaicTrace x a) := by
  apply P191.measurable_sigma_out
  intro k
  apply measurable_from_prod_countable_left
  intro t
  have hf : Measurable fun q : ST1.F (ST4.size k) × Seeds =>
      g k q.1 t (mosaicTrace (tapeAt q.1 t (ST1.cornerMarks _,q.2)) a) :=
    measurable_from_prod_countable_right fun M =>
      (measurable_of_countable (g k M t)).comp (trace_tape (M := M) (t := t) a)
  have hc : Measurable fun y : ST1.Sample (ST4.size k) => y.1 :=
    P191.measurable_sigma_out _ fun _ => measurable_const
  convert hf.comp ((hc.comp measurable_fst).prodMk measurable_snd) using 1
  funext x
  refine congrArg (g k x.1.1 t) ?_
  have h := mosaicCaller_marks (t := t) (x.1.2,x.2) (ST1.cornerMarks _,x.2) rfl a
  change ((mosaicCaller (tapeAt x.1.1 t (x.1.2,x.2)) a).map _).getD [] = ((mosaicCaller (tapeAt x.1.1 t (ST1.cornerMarks _,x.2)) a).map _).getD []
  rw [h]
  cases mosaicCaller (tapeAt x.1.1 t (ST1.cornerMarks _,x.2)) a with
  | none => rfl
  | some c => exact callerTrace_marks (x.1.2,x.2) (ST1.cornerMarks _,x.2) rfl c

/-- `mosaicJumpIndices` as a function of the steps. -/
def jumpsOf (l : List F14.Step) (t : ℝ) (f : Bool) : List ℕ :=
  (List.range l.length).filter fun i => match l[i]? with
    | some (.bridge _ j) => !f ∧ t < j
    | some (.face _ runs) => f ∧ t < max runs.length runs.sum
    | none => false

theorem jumps_eq (x : PalmSample) (a : S12.Address) (P : ℝ) (κ : ℚ) (f : Bool) :
    mosaicJumpIndices x a P κ f = jumpsOf ((mosaicTrace x a).map fun e => e.step) (κ * P) f := by
  unfold mosaicJumpIndices jumpsOf
  rw [List.length_map]
  refine List.filter_congr fun i _ => ?_
  rw [List.getElem?_map]
  cases (mosaicTrace x a)[i]? with
  | none => rfl
  | some e => simp only [Option.map_some]; cases e.step <;> rfl

theorem jumps_measurable (a : S12.Address) (κ : ℚ) (f : Bool) :
    Measurable fun x : PalmSample => mosaicJumpIndices x a (palmBlue x) κ f := by
  have h : Measurable fun x : PalmSample => jumpsOf ((mosaicTrace x a).map fun e => e.step) (κ * (palmBlue x : ℝ)) f :=
    trace_reader a fun k M t (l : List (PeelEvent (ST1.representative M))) =>
      jumpsOf (l.map fun e => e.step) (κ * (palmBlue (tapeAt M t (ST1.cornerMarks _,0)) : ℝ)) f
  simpa only [jumps_eq] using h

theorem childStep_measurable (b : S12.Address) : Measurable fun x : PalmSample => P1302.childStep x b := by
  unfold P1302.childStep
  cases b.getLast? with
  | none => exact measurable_const
  | some i =>
    simp only [Bind.bind, Option.bind_some]
    cases (Encodable.decode (α := Bool × ℚ × ℕ) (if b.dropLast = [] then i - 1 else i)) with
    | none => exact measurable_const
    | some q =>
      obtain ⟨f, κ, r⟩ := q
      simp only [Option.bind_some]
      split_ifs
      · exact measurable_const
      · exact (measurable_of_countable fun l : List ℕ => l[r]?).comp (jumps_measurable b.dropLast κ f)

theorem entered_measurable (c : FiniteChartCode) (a : S12.Address) : Measurable fun x : PalmSample => P1302.entered c x a := by
  unfold P1302.entered
  induction P1302.callers c with
  | nil => exact measurable_const
  | cons b L ih =>
    by_cases hb : b ≠ [] ∧ b ≠ [0] ∧ b.dropLast = a
    · convert (measurable_of_countable fun q : Option ℕ × List ℕ => q.1.toList ++ q.2).comp ((childStep_measurable b).prodMk ih) using 1
      funext x
      rw [List.filterMap_cons, ite_eq_left hb]
      cases h : P1302.childStep x b <;> simp [h]
    · convert ih using 1
      funext x
      rw [List.filterMap_cons, ite_eq_right hb]

end Borel
open Borel

theorem tight_measurable (c : FiniteChartCode) (P : ℝ) :
    Measurable fun z : PalmSample × MosaicMarks => Tight (finiteMosaicPieces z.1 P c.key.requests z.2) := by
  refine P1302.pieces_reader c P (fun x l => Tight l) fun M t u v l => ?_
  refine propext ⟨fun h p hp h0 => ?_, fun h p hp h0 => ?_⟩
  · obtain ⟨q, hq, h1⟩ := h _ (List.mem_map_of_mem hp) h0
    obtain ⟨q', hq', rfl⟩ := List.mem_map.1 hq
    exact ⟨q', hq', h1⟩
  · obtain ⟨p', hp', rfl⟩ := List.mem_map.1 hp
    obtain ⟨q, hq, h1⟩ := h p' hp' h0
    exact ⟨_, List.mem_map_of_mem hq, h1⟩

theorem closed_measurable (c : FiniteChartCode) (P : ℝ) :
    Measurable fun z : PalmSample × MosaicMarks => Closed c z.1 (finiteMosaicPieces z.1 P c.key.requests z.2) := by
  refine measurable_const.and ?_
  have h1 : ∀ a n, Measurable fun z : PalmSample × MosaicMarks =>
      ∃ p ∈ finiteMosaicPieces z.1 P c.key.requests z.2, p.request.isJump = true ∧ p.request.address = a ∧ p.first = n := fun a n => by
    refine P1302.pieces_reader c P (fun x l => ∃ p ∈ l, p.request.isJump = true ∧ p.request.address = a ∧ p.first = n) fun M t u v l => ?_
    refine propext ⟨fun ⟨p, hp, h⟩ => ?_, fun ⟨p, hp, h⟩ => ⟨_, List.mem_map_of_mem hp, h⟩⟩
    obtain ⟨p', hp', rfl⟩ := List.mem_map.1 hp
    exact ⟨p', hp', h⟩
  have h2 : ∀ a n, Measurable fun z : PalmSample × MosaicMarks => n ∈ P1302.entered c z.1 a := fun a n =>
    (measurable_of_countable fun l : List ℕ => n ∈ l).comp ((entered_measurable c a).comp measurable_fst)
  have h3 : Measurable fun z : PalmSample × MosaicMarks => ∀ a : S12.Address, ∀ n : ℕ,
      (∃ p ∈ finiteMosaicPieces z.1 P c.key.requests z.2, p.request.isJump = true ∧ p.request.address = a ∧ p.first = n) → n ∈ P1302.entered c z.1 a :=
    .forall fun a => .forall fun n => (h1 a n).imp (h2 a n)
  convert h3 using 1
  funext z
  exact propext ⟨fun h a n ⟨p, hp, hj, ha, hn⟩ => by subst ha; subst hn; exact h p hp hj, fun h p hp hj => h _ _ ⟨p, hp, hj, rfl, rfl⟩⟩

theorem noGap_measurable (c : FiniteChartCode) (P : ℝ) :
    Measurable fun z : PalmSample × MosaicMarks => NoGap (finiteMosaicPieces z.1 P c.key.requests z.2) := by
  refine P1302.pieces_reader c P (fun x l => NoGap l) fun M t u v l => ?_
  refine propext ⟨fun h p hp h0 => ?_, fun h p hp h0 => ?_⟩
  · obtain ⟨q, hq, h1⟩ := h _ (List.mem_map_of_mem hp) h0
    obtain ⟨q', hq', rfl⟩ := List.mem_map.1 hq
    exact ⟨q', hq', h1⟩
  · obtain ⟨p', hp', rfl⟩ := List.mem_map.1 hp
    obtain ⟨q, hq, h1⟩ := h p' hp' h0
    exact ⟨_, List.mem_map_of_mem hq, h1⟩

theorem sidesBalanced_measurable (c : FiniteChartCode) (P : ℝ) :
    MeasurableSet {z : PalmSample × MosaicMarks | SidesBalanced c P z.1 z.2} := by
  refine measurableSet_setOfPred.2 (P1302.pieces_reader c P (fun x l => ∀ p ∈ l, ∀ e ∈ p.events,
    ∀ s runs, e.step = F14.Step.face s runs →
      |(runs.sum : ℝ) - runs.length| ≤ P ^ (3/4 : ℝ)) fun M t u v l => ?_)
  simp only [List.forall_mem_map]
  rfl

theorem balanced_measurable (c : FiniteChartCode) (P : ℝ) :
    MeasurableSet {z : PalmSample × MosaicMarks | Balanced c P z.1 z.2} :=
  (sidesBalanced_measurable c P).inter ((MeasurableSet.const _).inter
    (measurableSet_setOfPred.2 ((noGap_measurable c P).and ((closed_measurable c P).and ((tight_measurable c P).and measurable_const)))))

/-- Chart event and key are Borel in the map and the marks. -/
def MeasurableAt (R : At.Rules) : Prop :=
  ∀ (c : FiniteChartCode) (P : ℝ),
    MeasurableSet {z : PalmSample × MosaicMarks | At.Realized R c z.1 P z.2} ∧
    Measurable fun z : PalmSample × MosaicMarks => At.rawChartKey R c z.1 P z.2

theorem measurable_now : MeasurableAt At.now := fun c P =>
  ⟨measurableSet_setOfPred.2 (P1115.realized_measurable c P), P564.rawChartKey_measurable c P⟩

/-- The law of the raw key on the balanced charts. -/
def goodLaw (R : At.Rules) {Ω : Type} [MeasurableSpace Ω] (p : PrimaryData Ω)
    (c : FiniteChartCode) (bound j : ℕ) : Measure (RawChartKey c) :=
  ((At.finiteChartMeasure R p c bound j).restrict
    {z | Balanced c (p.scale j) (p.finite j z.1) z.2}).map (At.finiteKey R p c j)

/-- An open set of full macroscopic reference mass. -/
def FullOpen {c : FiniteChartCode} (N : CompletionLimits c) (U : Set Macro) : Prop :=
  IsOpen U ∧ N.reference.map Prod.fst Uᶜ = 0

def ActualAtoms (R : At.Rules) : Prop :=
  At.OnComparisons R fun p _ c bound N => (∀ j, 1 < p.scale j) →
    ∃ (α : Macro → ℝ) (U : Set Macro), FullOpen N U ∧ ContinuousOn α U ∧ (∀ s ∈ U, 0 ≤ α s) ∧
      AtomLimit (KeyOk R p c) (fun j => keyMacro c (p.scale j))
        (fun j k => (goodLaw R p c bound j).real {k}) (fun j => keyWeight c (p.scale j)) α U

def BlockAtomsLimit (R : At.Rules) : Prop :=
  At.OnComparisons R fun p _ c _ N => (∀ j, 1 < p.scale j) → ∀ b : Fin c.blocks,
    ∃ (ρ : Macro → ℝ) (U : Set Macro), FullOpen N U ∧ ContinuousOn ρ U ∧ (∀ s ∈ U, 0 < ρ s) ∧
      AtomLimit (KeyOk R p c) (fun j => keyMacro c (p.scale j))
        (fun j k => (At.referenceBlockLaw R c b (p.scale j)).real {k.1 b})
        (fun j k => blockWeight R c b (p.scale j) (k.1 b)) ρ U

def NuisanceAtomsLimit (R : At.Rules) : Prop :=
  At.OnComparisons R fun p _ c _ N => (∀ j, 1 < p.scale j) →
    ∃ (ρ : Macro → ℝ) (U : Set Macro), FullOpen N U ∧ ContinuousOn ρ U ∧ (∀ s ∈ U, 0 < ρ s) ∧
      AtomLimit (KeyOk R p c) (fun j => keyMacro c (p.scale j))
        (fun j k => (At.nuisanceLaw R c (p.scale j) k.1).real {k.2})
        (fun j k => nuisanceWeight R c (p.scale j) k.2) ρ U

def ActualTypical (R : At.Rules) : Prop :=
  At.OnBlockCharts R fun p _ _ c => ∀ bound, Tendsto (fun j =>
    (At.finiteChartMeasure R p c bound j).real {z | ¬ (Balanced c (p.scale j) (p.finite j z.1) z.2 ∧
      KeyTypical c (p.scale j) (At.finiteKey R p c j z))}) atTop (𝓝 0)

def ReferenceTypical (R : At.Rules) : Prop :=
  ∀ c : FiniteChartCode, At.Separable R c → Tendsto (fun P : ℝ =>
    (At.completedReferenceLaw R c P).real {k | ¬ KeyTypical c P k}) atTop (𝓝 0)

/-- Keys of the map can be produced by the reference (`I01.U7_4_density_atoms_actual`). -/
def SupportAt (R : At.Rules) : Prop :=
  At.OnBlockCharts R fun p _ _ c => ∀ bound j, 1 < p.scale j → ∀ k,
    keyLawAt R p c bound j {k} ≠ 0 → At.completedReferenceLaw R c (p.scale j) {k} ≠ 0

theorem support_now : SupportAt At.now := by
  intro Ω _ p F L hex c hc bound j hP k hk
  have h := P562.U7_4_density_atoms_actual_plan P1115.Gap1_of P1116.Gap3_of P1117.Gap4_of
    (P161.E5_1_of P73.E3_3_of) Ω p F L hex c hc bound j hP
  have hm : Measurable (finiteKey p c j) := (P1115.Gap1_of Ω p hex.1 c bound j).1
  refine (h.1 k ?_).1.ne'
  change (finiteChartMeasure p c bound j).map (finiteKey p c j) {k} ≠ 0 at hk
  rwa [Measure.map_apply hm (measurableSet_singleton k)] at hk

end CriticalFK.P1300
