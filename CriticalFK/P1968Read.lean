import CriticalFK.P1942Plan
import CriticalFK.P1854Meas
import CriticalFK.P223Model
import CriticalFK.P495SideRoot
import CriticalFK.P1966Loops

/-! P1968: the scene is a Borel function of the cast (`scene_measurable`), and the turn of the label u is the turn of the scene (`scene_spin`). -/
set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped ENNReal NNReal Classical
namespace CriticalFK.P1968
open ST3 S08 S48 P495 I01 P1637 P1699 P1816 P1942
open S44 (levelLaw)
open S10 (AuxiliaryField)
open S04 (boundaryLabel boundaryCircle CircleLength)

/-- The least element of a random set of numbers. -/
theorem least_measurable {X : Type} [MeasurableSpace X] {P : X → ℕ → Prop} (h : ∀ n, MeasurableSet {x | P x n}) :
    Measurable fun x => sInf {n | P x n} := by
  have h0 : MeasurableSet {x | ∃ n, P x n} := by
    rw [ofPred_exists]; exact MeasurableSet.iUnion h
  refine measurable_to_countable' fun k => ?_
  have e : (fun x => sInf {n | P x n}) ⁻¹' {k} =
      {x | (P x k ∧ ∀ m, m < k → ¬P x m) ∨ (k = 0 ∧ ¬∃ n, P x n)} := by
    ext x
    simp only [mem_preimage, mem_singleton_iff, mem_ofPred_eq]
    constructor
    · intro hk
      by_cases hx : ∃ n, P x n
      · refine .inl ⟨?_, fun m hm => ?_⟩
        · rw [← hk]; exact Nat.sInf_mem (s := {n | P x n}) hx
        · rw [← hk] at hm; exact Nat.notMem_of_lt_sInf hm
      · refine .inr ⟨?_, hx⟩
        rw [← hk, show {n | P x n} = ∅ from eq_empty_iff_forall_notMem.2 fun n hn => hx ⟨n, hn⟩, Nat.sInf_empty]
    · rintro (⟨h1, h2⟩ | ⟨rfl, h2⟩)
      · refine le_antisymm (Nat.sInf_le h1) (not_lt.1 fun hc => h2 _ hc (Nat.sInf_mem (s := {n | P x n}) ⟨k, h1⟩))
      · rw [show {n | P x n} = ∅ from eq_empty_iff_forall_notMem.2 fun n hn => h2 ⟨n, hn⟩, Nat.sInf_empty]
  have h3 : MeasurableSet {x | ∀ m, m < k → ¬P x m} := by
    have : {x | ∀ m, m < k → ¬P x m} = ⋂ m, ⋂ (_ : m < k), {x | P x m}ᶜ := by ext x; simp
    rw [this]; exact MeasurableSet.iInter fun m => MeasurableSet.iInter fun _ => (h m).compl
  rw [e]
  exact ((h k).inter h3).union ((MeasurableSet.const _).inter h0.compl)

/-- **The number of the central wall is a Borel function.** -/
theorem central_measurable (hh : S10.U6_1h) : Measurable fun p : AuxiliaryField × Loop => central p.1 p.2 := by
  have : PolishSpace Loop := loop_polish
  refine least_measurable fun n => ?_
  have h1 : MeasurableSet {p : AuxiliaryField × Loop | S11.comparisonWalls p.1 n ≠ none} :=
    ((Lib.N34_2.measurableSet_option_ne_none S10.Wall).preimage ((measurable_pi_apply n).comp (P223.measurable_comparisonWalls hh))).preimage
      measurable_fst
  have h2 : MeasurableSet {p : AuxiliaryField × Loop | (P223.cwall p.1 n).loop = p.2} :=
    measurableSet_eq_fun (P208.measurable_wallLoop.comp ((P223.measurable_cwall hh n).comp measurable_fst)) measurable_snd
  have e : {p : AuxiliaryField × Loop | n % 2 = 1 ∧ ∃ W, S11.comparisonWalls p.1 n = some W ∧ W.loop = p.2} =
      {p | n % 2 = 1} ∩ ({p | S11.comparisonWalls p.1 n ≠ none} ∩ {p | (P223.cwall p.1 n).loop = p.2}) := by
    ext p
    simp only [mem_inter_iff, mem_ofPred_eq, P223.cwall, S10.selectedWall]
    refine and_congr_right fun _ => ?_
    cases S11.comparisonWalls p.1 n <;> simp
  exact e ▸ (MeasurableSet.const _).inter (h1.inter h2)

theorem here_measurable : Measurable here :=
  P782.measurable_moveRecord.comp (by fun_prop : Measurable fun v : Pre => (v.1.1.1.1,v.1.2))

/-- The root disks without loops. -/
def bare (x : CutRecord × ℝ) (b : Bool) : S05.D := (ringDisk x.1 x.2 b).1
theorem bare_measurable : Measurable bare := by
  refine measurable_pi_iff.2 fun b => ?_
  cases b
  · exact diskPair_measurable.fst.fst
  · exact diskPair_measurable.snd.fst

theorem scene_measurable (hh : S10.U6_1h) {F : (CutRecord × P1699.Marks) × AuxiliaryField → Bool × (Bool → Fld dWin)} (hF : Measurable F) :
    Measurable (sceneOf F) := by
  have m1 : Measurable fun y : Cast => here y.1 := here_measurable.comp measurable_fst
  have m2 : Measurable fun y : Cast => F ((y.1.1.1.1.1,y.1.1.2),y.2) := hF.comp (by fun_prop)
  have m3 : Measurable fun y : Cast => bare y.1.1.1.1 := bare_measurable.comp (by fun_prop)
  have m4 : Measurable fun y : Cast => central y.2 (here y.1).1.2.2.1 :=
    (central_measurable hh).comp (measurable_snd.prodMk m1.fst.snd.snd.fst)
  exact ((faceAt_measurable.comp measurable_fst).prodMk (measurable_snd.prodMk m4)).prodMk
    ((by fun_prop : Measurable fun y : Cast => y.1.2).prodMk
      ((measurable_pi_iff.2 fun b => ((measurable_pi_apply b).comp m3).prodMk ((measurable_pi_apply b).comp m2.snd)).prodMk m1.snd.snd.fst))

/-! ### The turn -/

/-- The label moved by t. -/
def shiftU (t : ℝ) (x : CutRecord × ℝ) : CutRecord × ℝ := (x.1,Int.fract (x.2+t))
def spin (t : ℝ) (y : Cast) : Cast := ((((shiftU t y.1.1.1.1,y.1.1.1.2),y.1.1.2),y.1.2),y.2)

theorem bare_shift {x : CutRecord × ℝ} (hl : 0 < x.1.2.1.1.1) (hc : ∀ b, CircleLength (bare x b).1.2.2 1) (t : ℝ) (b : Bool) :
    bare (shiftU t x) b = P1854.birthDisk (bare x b) (if b then -t else t) := by
  have h1 : (-1 : ℂ) ∈ boundaryCircle := by simp [boundaryCircle]
  have hA : 0 < (x.1.2.1.1.1 ^ 2)⁻¹ := by positivity
  have key : ∀ u v w : ℝ, (∃ n : ℤ, w = u + v + n) → boundaryLabel (S48.pairDisk (recordPair x.1) b).2.2 (-1) w =
      boundaryLabel (scaleDisk (x.1.2.1.1.1 ^ 2)⁻¹ (S48.pairDisk (recordPair x.1) b)).2.2
        (boundaryLabel (S48.pairDisk (recordPair x.1) b).2.2 (-1) u) v := by
    rintro u v _ ⟨n, rfl⟩
    rw [P114.label_int, ← scaleDisk_length_label hA (S48.pairDisk (recordPair x.1) b), ← scaleDisk_length_label hA (S48.pairDisk (recordPair x.1) b)]
    exact (P468.label_add one_pos (hc b) h1 u v).symm
  refine Prod.ext rfl ?_
  cases b
  · exact key x.2 t _ ⟨-⌊x.2+t⌋, by change Int.fract (x.2+t) = _; rw [← Int.self_sub_floor]; push_cast; ring⟩
  · exact key (x.1.2.1.2.2-x.2) (-t) _ ⟨⌊x.2+t⌋, by change x.1.2.1.2.2-Int.fract (x.2+t) = _; rw [← Int.self_sub_floor]; ring⟩

/-- **The scene of the moved cast is the turned scene.** -/
theorem scene_spin (F : (CutRecord × P1699.Marks) × AuxiliaryField → Bool × (Bool → Fld dWin)) {y : Cast} (hl : 0 < y.1.1.1.1.1.2.1.1.1)
    (hc : ∀ b, CircleLength (bare y.1.1.1.1 b).1.2.2 1) (t : ℝ) : sceneOf F (spin t y) = (sceneOf F y).turn t :=
  Prod.ext rfl (Prod.ext rfl (Prod.ext (funext fun b => Prod.ext (bare_shift hl hc t b) rfl) rfl))

end CriticalFK.P1968
