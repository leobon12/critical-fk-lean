import CriticalFK.P1641Plan
import CriticalFK.P1655Loops
import CriticalFK.P191Comparison
import CriticalFK.P191Regular
import CriticalFK.P781Sets

/-! P1673: the marked loop of a stage, its two side areas, its filling areas and its degree are Borel in the stage. -/
noncomputable section
open Set MeasureTheory Filter Topology
open scoped ENNReal NNReal Classical
namespace CriticalFK.P1673
open I01 P557 P1641

/-! Class of the map with the start flag of the marked loop: a countable reading. -/

abbrev Key := Σ c : Cls, ST1.Flag (ST4.size c.1)
instance key_space : MeasurableSpace Key := ⊤
instance key_discrete : DiscreteMeasurableSpace Key := ⟨fun _ => trivial⟩

def keyOf (z : PalmSample) : Key := ⟨cls z,z.2.2⟩

theorem keyOf_measurable : Measurable keyOf := by
  apply P191.measurable_sigma_out
  intro k
  have hc : Measurable fun y : ST1.Sample (ST4.size k) => y.1 :=
    P191.measurable_sigma_out _ fun _ => measurable_const
  exact (measurable_of_countable fun q : ST1.F (ST4.size k) × ST1.Flag (ST4.size k) => (⟨⟨k,q.1⟩,q.2⟩ : Key)).comp
    ((hc.comp measurable_fst.fst).prodMk measurable_snd)

theorem varying {X B : Type*} [MeasurableSpace X] [MeasurableSpace B] {f : X → Key → B} (hf : ∀ v, Measurable fun x => f x v)
    {g : X → PalmSample} (hg : Measurable g) : Measurable fun x => f x (keyOf (g x)) :=
  P505.measurable_varying hf (keyOf_measurable.comp hg)

/-- The marked interface. -/
def idx (v : Key) : ST1.Interface v.1.map.1.val v.1.map.2 :=
  (ST1.interfaceGraph v.1.map.1.val v.1.map.2).connectedComponentMk v.2

/-! The loop. -/

def back (c : Charts) : SphereContinuous := ⟨(homeo c).symm,(homeo c).symm.continuous⟩

/-- The interface of v in the placement of the stage s. -/
def curve (s : Stage) (v : Key) : ST3.ParametrizedLoop :=
  (back s.2).comp (P266.ring v.1.map.1 v.1.map.2 (marksAt v.1 s.1) (idx v))

/-- The placed marked loop. -/
def tour (s : Stage) : ST3.ParametrizedLoop := curve s (keyOf s.1)

theorem tour_injective (s : Stage) : Function.Injective (tour s) :=
  (homeo s.2).symm.injective.comp (P266.ring_injective _ _ _ _)

theorem tour_range (s : Stage) : range (tour s) = place s '' ST1.interfaceTrace
    (ST1.representative s.1.2.1.1.1).1.val (ST1.representative s.1.2.1.1.1).2 (markedLoop s.1).loop := by
  have h : move (cls s.1) s = place s := funext (move_cls s)
  rw [← h]
  change range ((homeo s.2).symm ∘ P266.ring _ _ _ _) = _
  rw [range_comp, P266.ring_range, image_image]
  rfl

theorem back_measurable : Measurable back := pairOf_homeo_measurable.snd

theorem loop_measurable : Measurable fun s : Stage => ST3.loopOf (tour s) := by
  refine varying (f := fun (s : Stage) v => ST3.loopOf (curve s v)) (fun v => ?_) measurable_fst
  have h1 : Continuous fun p : SphereContinuous × ST3.ParametrizedLoop => ST3.loopOf (p.1.comp p.2) :=
    ST3.loopOf_continuous.comp (continuous_fst.compCM continuous_snd)
  exact h1.measurable.comp ((back_measurable.comp measurable_snd).prodMk
    ((P1655.ring_continuous _ _ _).measurable.comp ((marksAt_measurable v.1).comp measurable_fst)))

/-! The areas of the two sides. -/

theorem move_joint (c : Cls) : Measurable fun p : Stage × ST1.FlagSphere c.map.1.val => move c p.1 p.2 :=
  homeo_symm_measurable.comp (measurable_fst.snd.prodMk ((P266.uniformizationMeasurable _ _).comp
    (((marksAt_measurable c).comp measurable_fst.fst).prodMk measurable_snd)))

def sideMass (side : Bool) (s : Stage) : ℝ :=
  (ST1.area (cls s.1).map.1.val {q | move (cls s.1) s q ∈ S08.sideDomain (ST3.loopOf (tour s)) side}).toReal

theorem sideSet_measurable (side : Bool) (c : Cls) : MeasurableSet
    {p : Stage × ST1.FlagSphere c.map.1.val | move c p.1 p.2 ∈ S08.sideDomain (ST3.loopOf (tour p.1)) side} := by
  have h1 : Measurable fun p : Stage × ST1.FlagSphere c.map.1.val => ((ST3.loopOf (tour p.1),side) : ST3.Loop × Bool) :=
    (loop_measurable.comp measurable_fst).prodMk measurable_const
  exact P781.measurable_side h1 (move_joint c)

def massAt (side : Bool) (s : Stage) (v : Key) : ℝ :=
  (ST1.area v.1.map.1.val {q | move v.1 s q ∈ S08.sideDomain (ST3.loopOf (tour s)) side}).toReal

theorem massAt_measurable (side : Bool) (v : Key) : Measurable fun s => massAt side s v := by
  have : IsProbabilityMeasure (ST1.area v.1.map.1.val) := P191.flagArea_probability _
  have h : Measurable fun s : Stage => ST1.area v.1.map.1.val
      (Prod.mk s ⁻¹' {p : Stage × ST1.FlagSphere v.1.map.1.val |
        move v.1 p.1 p.2 ∈ S08.sideDomain (ST3.loopOf (tour p.1)) side}) :=
    measurable_measure_prodMk_left (sideSet_measurable side v.1)
  exact h.ennreal_toReal

theorem sideMass_measurable (side : Bool) : Measurable (sideMass side) :=
  varying (massAt_measurable side) measurable_fst

theorem sideMass_eq (side : Bool) (s : Stage) : sideMass side s =
    (S09.placedArea ⟨ST4.size s.1.1,s.1.2.1.1⟩ (place s) (S08.sideDomain (ST3.loopOf (tour s)) side)).toReal := by
  have h : move (cls s.1) s = place s := funext (move_cls s)
  unfold sideMass
  rw [h, S09.placedArea, Measure.map_apply (place s).continuous.measurable (P781.side_open _ _).measurableSet]
  rfl

/-! Filling areas and degree. -/

/-- The finite marked map of a stage. -/
def marked (z : PalmSample) : S09.FiniteMarked := ⟨⟨ST4.size z.1,z.2.1.1⟩,((markedLoop z).loop,false)⟩

/-- The same with standard marks: a function of the key. -/
def bare (v : Key) : S09.FiniteMarked := ⟨⟨ST4.size v.1.1,⟨v.1.2,ST1.cornerMarks _⟩⟩,(idx v,false)⟩

theorem filling_measurable (side : Bool) : Measurable fun z => S09.markedFillingArea (marked z) side :=
  varying (f := fun (_ : PalmSample) v => S09.markedFillingArea (bare v) side) (fun _ => measurable_const) measurable_id

theorem degree_measurable : Measurable fun z => (S09.markedDegree (marked z) : ℝ) / S03.B (marked z).1.1 :=
  varying (f := fun (_ : PalmSample) v => (S09.markedDegree (bare v) : ℝ) / S03.B (bare v).1.1)
    (fun _ => measurable_const) measurable_id

/-! Convergence is a Borel event. -/

theorem tendsto_measurable {X : Type*} [MeasurableSpace X] {f : ℕ → X → ℝ} {g : X → ℝ} (hf : ∀ j, Measurable (f j))
    (hg : Measurable g) : Measurable fun e => Tendsto (fun j => f j e) atTop (𝓝 (g e)) := by
  have e : (fun e => Tendsto (fun j => f j e) atTop (𝓝 (g e))) =
      fun e => ∀ n : ℕ, ∃ N, ∀ j, N ≤ j → dist (f j e) (g e) < 1 / ((n : ℝ) + 1) := by
    funext e
    refine propext ⟨fun h n => Metric.tendsto_atTop.1 h _ Nat.one_div_pos_of_nat,fun h => Metric.tendsto_atTop.2 fun ε hε => ?_⟩
    obtain ⟨n,hn⟩ := exists_nat_one_div_lt hε
    obtain ⟨N,hN⟩ := h n
    exact ⟨N,fun j hj => (hN j hj).trans hn⟩
  rw [e]
  exact Measurable.forall fun n => Measurable.exists fun N => Measurable.forall fun j => measurable_const.imp
    (measurableSet_setOfPred.1 (measurableSet_lt ((hf j).dist hg) measurable_const))

end CriticalFK.P1673
