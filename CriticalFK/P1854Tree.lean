import CriticalFK.P655Numbers
import CriticalFK.P1645Equal
import CriticalFK.P1699Joint
import CriticalFK.P661Above

/-! P1854: **the tree of a pair of fans is a random variable** up to a null set (`tree_meas`). -/
set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped ENNReal NNReal Classical
namespace CriticalFK.P1854
open I01 S48 P1637 P655 P912

theorem ae_of_null {X N : Type} [MeasurableSpace X] [Countable N] [MeasurableSpace N] [MeasurableSpace.CountablyGenerated N] {μ : Measure X} {f : X → N}
    (h : ∀ b, NullMeasurableSet {x | b = f x} μ) : AEMeasurable f μ := by
  refine NullMeasurable.aemeasurable fun s _ => ?_
  have : f ⁻¹' s = ⋃ b ∈ s, {x | b = f x} := by ext x; simp
  rw [this]
  exact NullMeasurableSet.biUnion s.to_countable fun b _ => h b

variable {Ω Z : Type} [MeasurableSpace Ω] [MeasurableSpace Z] {T : TreeSpace Ω} {Φ : FanSpace T Z}

theorem place_meas (h : IsFan Φ) (a : List ℕ) (j : ℕ) : AEMeasurable (fun z => P661.placeAt Φ z a j) Φ.law := by
  have h1 := rim_aemeasurable h a
  have h2 := entry_aemeasurable h a (j+1)
  have hm : Measurable fun p : (ℝ × ℝ) × ℝ × ℝ × ℝ × ℝ => (p.1.1 - p.2.2.2.1) * p.2.2.2.2 := by fun_prop
  have h3 : AEMeasurable (fun z => (Φ.rim z a).own (P661.entryAt Φ z a j)) Φ.law :=
    hm.comp_aemeasurable ((h2.prodMk h2).prodMk (measurable_snd.comp_aemeasurable h1))
  have h4 : AEMeasurable (fun z => Int.fract (P661.entryAt Φ z a j + Φ.marks z a 0)) Φ.law :=
    measurable_fract.comp_aemeasurable (h2.add (marks_measurable h a 0).aemeasurable)
  have hb : AEMeasurable (fun z => decide (Φ.Fresh z a)) Φ.law := ae_of_null fun b => null_decide (null_fresh h a) b
  have hg : Measurable fun p : Bool × ℝ × ℝ => if p.1 then p.2.1 else p.2.2 :=
    Measurable.ite (measurable_fst (measurableSet_singleton true)) measurable_snd.fst measurable_snd.snd
  refine (hg.comp_aemeasurable (hb.prodMk (h4.prodMk h3))).congr (ae_of_all _ fun z => ?_)
  show (if decide (Φ.Fresh z a) = true then _ else _) = P661.placeAt Φ z a j
  unfold P661.placeAt
  by_cases hf : Φ.Fresh z a <;> simp [hf]

/-- The entry j is still on the rim. -/
def OnRim (Φ : FanSpace T Z) (z : Z) (a : List ℕ) (j : ℕ) : Prop := P661.entryAt Φ z a j ∈ Ioo (Φ.rim z a).lo (Φ.rim z a).hi

/-- Label and order of a slot: 1 and `none` off the rim. -/
theorem slot_meas (h : IsFan Φ) (a : List ℕ) (j : ℕ) :
    AEMeasurable (fun z => (P661.placeAt Φ z a j,decide (OnRim Φ z a j))) Φ.law := by
  refine (place_meas h a j).prodMk (ae_of_null fun b => null_decide ?_ b)
  have h1 := rim_aemeasurable h a
  have h2 := entry_aemeasurable h a (j+1)
  have hs : MeasurableSet {p : ℝ × P912.Coord | p.1 ∈ Ioo p.2.2.1 p.2.2.2.1} :=
    (measurableSet_lt (f := fun p : ℝ × P912.Coord => p.2.2.1) (g := fun p => p.1) (by fun_prop) (by fun_prop)).inter
      (measurableSet_lt (f := fun p : ℝ × P912.Coord => p.1) (g := fun p => p.2.2.2.1) (by fun_prop) (by fun_prop))
  exact null_pre (h2.prodMk h1) hs

def slotCode (p : ℝ × Bool) : Option ℝ := if p.2 then some p.1 else none
theorem slot_code (z : Z) (a : List ℕ) (j : ℕ) : P661.slotOf Φ z a j =
    slotCode (P661.placeAt Φ z a j,decide (OnRim Φ z a j)) := by
  unfold P661.slotOf slotCode
  by_cases h : OnRim Φ z a j
  · rw [ite_eq_left (show P661.entryAt Φ z a j ∈ Ioo (Φ.rim z a).lo (Φ.rim z a).hi from h)]; simp [h]
  · rw [ite_eq_right (show ¬P661.entryAt Φ z a j ∈ Ioo (Φ.rim z a).lo (Φ.rim z a).hi from h)]; simp [h]
theorem label_code : Measurable fun p : ℝ × Bool => (slotCode p).getD 1 := by
  have : (fun p : ℝ × Bool => (slotCode p).getD 1) = fun p => if p.2 then p.1 else 1 := by
    funext p; unfold slotCode; split_ifs <;> rfl
  rw [this]
  exact Measurable.ite (measurable_snd (measurableSet_singleton true)) measurable_fst measurable_const
theorem order_code : Measurable fun p : (ℝ × Bool) × (ℝ × Bool) => P661.orderOf (slotCode p.1) (slotCode p.2) := by
  have : (fun p : (ℝ × Bool) × (ℝ × Bool) => P661.orderOf (slotCode p.1) (slotCode p.2)) =
      fun p => if p.2.2 then (if p.1.2 then (if p.1.1 ≤ p.2.1 then 0 else 1) else 1) else 0 := by
    funext p
    rcases p with ⟨⟨x, b⟩, y, c⟩
    cases b <;> cases c <;> simp [slotCode, P661.orderOf]
  rw [this]
  exact Measurable.ite (measurable_snd.snd (measurableSet_singleton true)) (Measurable.ite (measurable_fst.snd (measurableSet_singleton true))
    (Measurable.ite (measurableSet_le measurable_fst.fst measurable_snd.fst) measurable_const measurable_const) measurable_const) measurable_const

theorem side_quasi (h : IsFan Φ) (s : Bool) : Measure.QuasiMeasurePreserving (fun q : Core Z => q.2.2 s) (coreLaw Φ) Φ.law := by
  have h3 : IsProbabilityMeasure Φ.law := h.2.2.2.1
  have s1 := P1699.fairBit_prob
  have s2 := P1361.mixedLength_prob
  have h1 : Measure.QuasiMeasurePreserving (fun q : Core Z => q.2.2) (coreLaw Φ) (Measure.pi fun _ : Bool => Φ.law) := by
    unfold coreLaw pairFanLaw
    exact Measure.QuasiMeasurePreserving.comp (g := Prod.snd) (f := Prod.snd) Measure.quasiMeasurePreserving_snd Measure.quasiMeasurePreserving_snd
  exact Measure.QuasiMeasurePreserving.comp (g := fun y : Bool → Z => y s) (f := fun q : Core Z => q.2.2)
    (Measure.quasiMeasurePreserving_eval (μ := fun _ : Bool => Φ.law) s) h1

/-- **The tree of the pair is a random variable.** -/
theorem tree_meas (h : IsFan Φ) : AEMeasurable (coreTree Φ) (coreLaw Φ) := by
  refine aemeasurable_pi_iff.2 fun A => measurable_inr.comp_aemeasurable (f := fun q => P661.treeLim Φ q A) ?_
  let s := (P661.sideOf A).1
  let a := (P661.sideOf A).2
  have lift : ∀ {N : Type} [MeasurableSpace N] {f : Z → N}, AEMeasurable f Φ.law → AEMeasurable (fun q : Core Z => f (q.2.2 s)) (coreLaw Φ) :=
    fun hf => hf.comp_quasiMeasurePreserving (side_quasi h s)
  have hr : Measurable fun q : Core Z => q.2.1 := measurable_snd.fst
  have hL : AEMeasurable (fun q : Core Z => q.2.1 * Φ.size (q.2.2 s) a) (coreLaw Φ) := hr.aemeasurable.mul (lift (size_aemeasurable h a []))
  have hP : AEMeasurable (fun q : Core Z => Φ.path (q.2.2 s) a) (coreLaw Φ) := lift (measurable_path h a).aemeasurable
  have hA : AEMeasurable (fun q : Core Z => (T.disk (Φ.node (q.2.2 s) a)).totalArea) (coreLaw Φ) :=
    lift (P484.measurable_totalArea.comp (h.1.2.1.comp (h.2.2.2.2.1 a))).aemeasurable
  have hf : AEMeasurable (fun z => decide (Φ.Fresh z a)) Φ.law := ae_of_null fun b => null_decide (null_fresh h a) b
  have hsrc : AEMeasurable (fun z => if Φ.Fresh z a then Φ.marks z a 0 else 0) Φ.law := by
    have hg : Measurable fun p : Bool × ℝ => if p.1 then p.2 else 0 := Measurable.ite (measurable_fst (measurableSet_singleton true)) measurable_snd measurable_const
    refine (hg.comp_aemeasurable (hf.prodMk (marks_measurable h a 0).aemeasurable)).congr (ae_of_all _ fun z => ?_)
    show (if decide (Φ.Fresh z a) = true then _ else _) = _
    by_cases hz : Φ.Fresh z a <;> simp [hz]
  have hd : AEMeasurable (fun q : Core Z => P661.dirOf Φ q.1 (q.2.2 s) a) (coreLaw Φ) := by
    unfold P661.dirOf
    by_cases ha : a = []
    · simp only [ha, ite_true]; exact measurable_fst.aemeasurable
    · simp only [ha, ite_false]; exact lift (ae_of_null fun b => null_rightward h a b)
  have hlab : ∀ j, AEMeasurable (fun z => (P661.slotOf Φ z a j).getD 1) Φ.law := fun j => by
    simp only [slot_code]; exact label_code.comp_aemeasurable (slot_meas h a j)
  have hord : ∀ i j, AEMeasurable (fun z => P661.orderOf (P661.slotOf Φ z a i) (P661.slotOf Φ z a j)) Φ.law := fun i j => by
    simp only [slot_code]; exact order_code.comp_aemeasurable ((slot_meas h a i).prodMk (slot_meas h a j))
  have hlife : AEMeasurable (fun q : Core Z => ENNReal.ofReal (q.2.1 * Φ.size (q.2.2 s) a * (Φ.path (q.2.2 s) a).1.toReal)) (coreLaw Φ) :=
    (hL.mul (measurable_fst.ennreal_toReal.comp_aemeasurable hP)).ennreal_ofReal
  exact aemeasurable_const.prodMk ((lift (ae_of_null fun b => null_positive h a b)).prodMk (hd.prodMk ((lift hsrc).prodMk (hlife.prodMk
    ((((hL.pow_const 2).mul hA).ennreal_ofReal).prodMk ((P1645.limPath_measurable.comp_aemeasurable (hP.prodMk hL)).prodMk
      ((aemeasurable_pi_iff.2 fun j => measurable_inr.comp_aemeasurable (lift (hlab j))).prodMk
        (aemeasurable_pi_iff.2 fun j => measurable_inr.comp_aemeasurable (lift (hord j.unpair.1 j.unpair.2))))))))))

end CriticalFK.P1854
