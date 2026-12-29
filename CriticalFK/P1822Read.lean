import CriticalFK.P1822Defs

/-! P1822: the reader of `P1621.Gap4`: one formula in the view, and it is Borel. -/
noncomputable section
open Set MeasureTheory ProbabilityTheory Filter Topology
open scoped Classical ENNReal
namespace CriticalFK.P1822
open I01 P701
open ST3 (Loop LoopCollection Occurrence occurrenceLoop)
open P591 (placesOf)

theorem nodeArea_measurable (e : S12.Address) : Measurable fun t : S12.PrimaryInput => nodeArea t e := by
  have h : Measurable fun n : Unit ⊕ S12.PrimaryNode => (match n with | .inl _ => 0 | .inr v => v.2.2.2.2.2.1 : ℝ≥0∞) :=
    measurable_fun_sum measurable_const measurable_snd.snd.snd.snd.snd.fst
  exact h.comp (measurable_pi_apply e)

theorem node_measurable (e : S12.Address) : MeasurableSet {t : S12.PrimaryInput | Node t e} := by
  have h : MeasurableSet {n : Unit ⊕ S12.PrimaryNode | ∃ v, n = .inr v ∧ v.2.1 = true} := by
    have h1 : {n : Unit ⊕ S12.PrimaryNode | ∃ v, n = .inr v ∧ v.2.1 = true} = Sum.inr '' {v : S12.PrimaryNode | v.2.1 = true} := by
      ext n
      exact ⟨fun ⟨v,h,h'⟩ => ⟨v,h',h.symm⟩,fun ⟨v,h,h'⟩ => ⟨v,h'.symm,h⟩⟩
    rw [h1]
    exact measurableSet_inr_image.2 (measurable_snd.fst (measurableSet_singleton true))
  have h2 : MeasurableSet {t : S12.PrimaryInput | ∃ v, t e = .inr v ∧ v.2.1 = true} :=
    (show Measurable fun t : S12.PrimaryInput => t e from measurable_pi_apply e) h
  exact (MeasurableSet.const _).inter ((MeasurableSet.const _).inter h2)

theorem side_open (L : Loop) (b : Bool) : IsOpen (S08.sideDomain L b) := P781.side_open L b

/-- State, loops, height; area. -/
abbrev Ball := ((ST2.State × LoopCollection) × ℝ) × ℝ≥0∞

/-- The side b of the loop has the area which is asked for, and contains z. -/
def Hit (b : Bool) (z : ST1.Sphere) : Set (Ball × Loop) := {q | z ∈ S08.sideDomain q.2 b ∧
  ENNReal.ofReal (Real.exp (2 * q.1.1.2)) * ENNReal.ofReal (S08.sideArea (q.1.1.1.1,q.2,b)) = q.1.2}

theorem hit_measurable (b : Bool) (z : ST1.Sphere) : MeasurableSet (Hit b z) := by
  have m1 : Measurable fun q : Ball × Loop => ((q.2,b),z) := (measurable_snd.prodMk measurable_const).prodMk measurable_const
  have m2 : Measurable fun q : Ball × Loop => ((q.1.1.1.1,q.2,b) : S08.PalmPoint) :=
    measurable_fst.fst.fst.fst.prodMk (measurable_snd.prodMk measurable_const)
  have m3 : Measurable fun q : Ball × Loop => ENNReal.ofReal (Real.exp (2 * q.1.1.2)) :=
    ENNReal.measurable_ofReal.comp (Real.measurable_exp.comp (measurable_const.mul measurable_fst.fst.snd))
  have m4 : Measurable fun q : Ball × Loop => ENNReal.ofReal (S08.sideArea (q.1.1.1.1,q.2,b)) :=
    ENNReal.measurable_ofReal.comp (P170.measurable_sideArea.comp m2)
  have h1 : MeasurableSet {q : Ball × Loop | z ∈ S08.sideDomain q.2 b} := m1 P170.measurableSet_side
  exact h1.inter (measurableSet_eq_fun (m3.mul m4) measurable_fst.snd)

theorem hit_iff (b : Bool) (z : ST1.Sphere) (w : Ball) (L : Loop) : (w,L) ∈ Hit b z ↔ z ∈ S08.sideDomain L b ∧
    ENNReal.ofReal (Real.exp (2 * w.1.2)) * (w.1.1.1.2 : Measure ST1.Sphere) (S08.sideDomain L b) = w.2 := by
  have h : ENNReal.ofReal (S08.sideArea (w.1.1.1,L,b)) = (w.1.1.1.2 : Measure ST1.Sphere) (S08.sideDomain L b) :=
    ENNReal.ofReal_toReal (measure_ne_top _ _)
  rw [← h]; rfl

/-- Some loop of the collection lies in a Borel set. -/
theorem some_loop {B : Set (Ball × Loop)} (hB : MeasurableSet B) :
    MeasurableSet {w : Ball | ∃ i : Occurrence w.1.1.2, (w,occurrenceLoop i) ∈ B} := by
  have m : Measurable fun w : Ball => w.1.1.2 := measurable_fst.fst.snd
  let κ : Kernel Ball Loop := P170.countingKernel.comap (fun w => w.1.1.2) m
  have h : Measurable fun w => κ w (Prod.mk w ⁻¹' B) := Kernel.measurable_kernel_prodMk_left hB
  have e : {w : Ball | ∃ i : Occurrence w.1.1.2, (w,occurrenceLoop i) ∈ B} = {w | κ w (Prod.mk w ⁻¹' B) = 0}ᶜ := by
    ext w
    have h1 : κ w (Prod.mk w ⁻¹' B) = 0 ↔ ∀ i : Occurrence w.1.1.2, occurrenceLoop i ∉ Prod.mk w ⁻¹' B := by
      rw [measure_eq_zero_iff_ae_notMem]
      exact P189.ae_counting (p := fun η => η ∉ Prod.mk w ⁻¹' B)
    rw [mem_compl_iff, mem_ofPred_eq, mem_ofPred_eq, h1, not_forall]
    exact exists_congr fun i => not_not.symm
  rw [e]
  exact (h (measurableSet_singleton 0)).compl

/-- Sides of area A which meet a given open set. -/
theorem sides_measurable {U : Set ST1.Sphere} (hU : IsOpen U) :
    MeasurableSet {w : Ball | (sidesOf w.1.1 w.1.2 w.2 ∩ U).Nonempty} := by
  let q := TopologicalSpace.denseSeq ST1.Sphere
  have e : {w : Ball | (sidesOf w.1.1 w.1.2 w.2 ∩ U).Nonempty} =
      ⋃ b : Bool, ⋃ n : ℕ, ⋃ (_ : q n ∈ U), {w : Ball | ∃ i : Occurrence w.1.1.2, (w,occurrenceLoop i) ∈ Hit b (q n)} := by
    ext w
    simp only [mem_iUnion, mem_ofPred_eq, hit_iff, exists_prop]
    constructor
    · rintro ⟨z,⟨i,b,hz,ha⟩,hzU⟩
      obtain ⟨n,hn⟩ := (TopologicalSpace.denseRange_denseSeq ST1.Sphere).exists_mem_open
        ((side_open (occurrenceLoop i) b).inter hU) ⟨z,hz,hzU⟩
      exact ⟨b,n,hn.2,i,hn.1,ha⟩
    · rintro ⟨b,n,hn,i,hz,ha⟩
      exact ⟨q n,⟨i,b,hz,ha⟩,hn⟩
  rw [e]
  exact .iUnion fun b => .iUnion fun n => .iUnion fun _ => some_loop (hit_measurable b _)

/-! ### The reader -/

/-- State and loops, and height, of a view. -/
def ballOf (v : ChartView) : (ST2.State × LoopCollection) × ℝ := (v.1.1.1,v.1.1.2.2)

theorem ballOf_measurable : Measurable ballOf := measurable_fst.fst.fst.prodMk measurable_fst.fst.snd.snd

/-- What the nodes e with D e leave in the view v. -/
def leftBy (D : S12.Address → ChartView → Prop) (v : ChartView) : Set ST1.Sphere :=
  ⋂ n : ℕ, closure (⋃ e ∈ {e | n ≤ Encodable.encode e ∧ Node v.1.2 e ∧ D e v},
    sidesOf (ballOf v).1 (ballOf v).2 (nodeArea v.1.2 e))

theorem leftBy_measurable {D : S12.Address → ChartView → Prop} (hD : ∀ e, Measurable (D e)) :
    Measurable fun v => placesOf (leftBy D v) := by
  refine measurable_pi_iff.2 fun i => measurable_to_bool ?_
  have h : (fun v => placesOf (leftBy D v) i) ⁻¹' {true} =
      ⋃ l, ⋃ (_ : closure (ballUnion l) ⊆ ballUnion i), ⋂ n : ℕ, ⋃ e : S12.Address, ⋃ (_ : n ≤ Encodable.encode e),
        ({v : ChartView | Node v.1.2 e} ∩ {v | D e v}) ∩
          {v | (sidesOf (ballOf v).1 (ballOf v).2 (nodeArea v.1.2 e) ∩ ballUnion l).Nonempty} := by
    ext v
    let S := {e : S12.Address // Node v.1.2 e ∧ D e v}
    have h1 : leftBy D v = ⋂ n : ℕ, closure (⋃ e ∈ {e : S | n ≤ Encodable.encode e.1},
        sidesOf (ballOf v).1 (ballOf v).2 (nodeArea v.1.2 e.1)) := by
      refine iInter_congr fun n => congrArg closure ?_
      ext z
      simp only [mem_iUnion, exists_prop, mem_ofPred_eq]
      exact ⟨fun ⟨e,he,hz⟩ => ⟨⟨e,he.2⟩,he.1,hz⟩,fun ⟨e,he,hz⟩ => ⟨e.1,⟨he,e.2⟩,hz⟩⟩
    have h2 := P1587.late_iff (fun e : S => Encodable.encode e.1)
      (fun e : S => sidesOf (ballOf v).1 (ballOf v).2 (nodeArea v.1.2 e.1)) i
    rw [← h1] at h2
    simp only [mem_preimage, mem_singleton_iff, placesOf, decide_eq_true_eq,
      mem_iUnion, mem_iInter, mem_inter_iff, mem_ofPred_eq, exists_prop]
    refine h2.trans (exists_congr fun l => and_congr_right fun _ => forall_congr' fun n => ?_)
    exact ⟨fun ⟨e,he,hz⟩ => ⟨e.1,he,e.2,hz⟩,fun ⟨e,he,hs,hz⟩ => ⟨⟨e,hs⟩,he,hz⟩⟩
  rw [h]
  have mt : Measurable fun v : ChartView => v.1.2 := measurable_fst.snd
  refine .iUnion fun l => .iUnion fun _ => .iInter fun n => .iUnion fun e => .iUnion fun _ =>
    ((mt (node_measurable e)).inter (measurableSet_setOfPred.2 (hD e))).inter ?_
  exact (ballOf_measurable.prodMk ((nodeArea_measurable e).comp mt)) (sides_measurable (P591.ballUnion_open l))

end CriticalFK.P1822
