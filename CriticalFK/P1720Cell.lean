import CriticalFK.P1720Field
import CriticalFK.P1720Rect
import CriticalFK.P1720Index

/-! P1720, part 6: the raw fields of the pieces (field in the chart of the cut without the constant; spare field for an unused label), and their
independence on the event that the labels in a finite set have given cuts and constants. -/
set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped ENNReal NNReal Classical unitInterval
namespace CriticalFK.P1720
open S44 (levelLaw critLaw signedSample)
open S07 (freshMarked cutIndex cutReadout)
open P475 (Data Cs mkd un)
open P650 (Inp Ext Smp law inpLaw extLaw smp)

abbrev Xt := (ℕ → S05.D) × (ℕ → I)
abbrev M0 : Measure Cs := (mkd (S05.K 2 1)).prod critLaw

/-- Spare disks and uniform variables. -/
def ex (e : Ext) : Xt := (fun n => (e n).1, fun n => (e n).2.1)
def q0 (w : Smp) : Cs × Xt := (smp w, ex w.2)

theorem meas_ex : Measurable ex :=
  (measurable_pi_iff.2 fun n => (measurable_pi_apply n).fst).prodMk (measurable_pi_iff.2 fun n => (measurable_pi_apply n).snd.fst)
theorem meas_q0 : Measurable q0 := P650.meas_smp.prodMk (meas_ex.comp measurable_snd)

/-- Borel versions: cuts, and cut numbers of the labels. -/
structure Ver where
  D : ∀ i, Data i M0
  J : ℕ → Cs → ℕ
  mJ : ∀ n, Measurable (J n)
  hJ : ∀ n, ∀ᵐ p ∂M0, num (cutIndex (cutReadout 2 p) n) = J n p

theorem exists_ver (H : S44.CritMap_exists) : Nonempty Ver := by
  choose J h1 h2 using index_meas H P650.marks_ae
  exact ⟨⟨fun i => (P475.exists_data H P650.marks_ae i).some, J, h1, h2⟩⟩

variable (V : Ver)

/-- Cut number (plus one) and constant of a label. -/
def Ver.cd (p : Cs) (n : ℕ) : ℕ × Fin 3 := (V.J n p, if V.J n p = 0 then 0 else rd ((V.D (V.J n p - 1)).k p))

def Ver.get (c : ℕ × Fin 3) (n : ℕ) (w : Smp) : Fld dWin :=
  if c.1 = 0 then (w.2 n).2.2 else sh (-lev c.2) ((V.D (c.1 - 1)).T (w.1.2.2, smp w))

def Ver.raw (w : Smp) (n : ℕ) : Fld dWin := V.get (V.cd (smp w) n) n w

theorem Ver.meas_cd (n : ℕ) : Measurable fun p => V.cd p n := by
  have h : Measurable fun z : ℕ × Cs => (z.1, if z.1 = 0 then (0 : Fin 3) else rd ((V.D (z.1 - 1)).k z.2)) :=
    measurable_from_prod_countable_right fun i => by
      by_cases hi : i = 0
      · simp only [hi, ite_true]; exact measurable_const
      · simp only [hi, ite_false]; exact measurable_const.prodMk (meas_rd.comp (V.D (i - 1)).mc)
  exact h.comp ((V.mJ n).prodMk measurable_id)

theorem Ver.meas_get (c : ℕ × Fin 3) (n : ℕ) : Measurable (V.get c n) := by
  unfold Ver.get
  by_cases hc : c.1 = 0
  · simp only [hc, ite_true]; exact ((measurable_pi_apply n).comp measurable_snd).snd.snd
  · simp only [hc, ite_false]
    exact (meas_sh _).comp ((V.D (c.1 - 1)).mT.comp (measurable_fst.snd.snd.prodMk P650.meas_smp))

theorem Ver.meas_raw : Measurable V.raw := measurable_pi_iff.2 fun n => by
  have h : Measurable fun z : (ℕ × Fin 3) × Smp => V.get z.1 n z.2 := measurable_from_prod_countable_right fun c => V.meas_get c n
  exact h.comp (((V.meas_cd n).comp P650.meas_smp).prodMk measurable_id)

/-! ## The sample with the field, or with the spare fields, apart -/

abbrev Om := (S05.D × ℝ) × Ext
def omLaw : Measure Om := ((S05.K 2 1).prod un).prod extLaw
instance : IsProbabilityMeasure omLaw := by unfold omLaw; infer_instance
def mo (x : Om) : S05.MarkedD := freshMarked x.1.1 x.1.2
def put (z : Om × Fld dWin) : Smp := ((z.1.1.1, (z.1.1.2, z.2)), z.1.2)

theorem meas_mo : Measurable mo := P229.measurable_fresh.comp measurable_fst

theorem put_law : MeasurePreserving put (omLaw.prod (levelLaw 0)) law := by
  have d1 := measurePreserving_prodAssoc ((S05.K 2 1).prod un) extLaw (levelLaw 0)
  have d2 : MeasurePreserving (Prod.map id Prod.swap : (S05.D × ℝ) × (Ext × Fld dWin) → (S05.D × ℝ) × (Fld dWin × Ext))
      (((S05.K 2 1).prod un).prod (extLaw.prod (levelLaw 0))) (((S05.K 2 1).prod un).prod ((levelLaw 0).prod extLaw)) :=
    (MeasurePreserving.id _).prod Measure.measurePreserving_swap
  have d3 : MeasurePreserving (MeasurableEquiv.prodAssoc.symm : (S05.D × ℝ) × (Fld dWin × Ext) → _)
      (((S05.K 2 1).prod un).prod ((levelLaw 0).prod extLaw)) ((((S05.K 2 1).prod un).prod (levelLaw 0)).prod extLaw) :=
    (measurePreserving_prodAssoc _ _ _).symm
  have d4 := (measurePreserving_prodAssoc (S05.K 2 1) un (levelLaw 0)).prod (MeasurePreserving.id extLaw)
  exact d4.comp (d3.comp (d2.comp d1))

theorem mo_law : (omLaw.map mo).prod critLaw = M0 := by
  have h : omLaw.map mo = mkd (S05.K 2 1) := by
    have h1 : MeasurePreserving Prod.fst omLaw ((S05.K 2 1).prod un) := measurePreserving_fst
    show omLaw.map ((fun w : S05.D × ℝ => freshMarked w.1 w.2) ∘ Prod.fst) = _
    rw [← Measure.map_map P229.measurable_fresh measurable_fst, h1.map_eq]; rfl
  rw [h]

theorem mo_marks : ∀ᵐ x ∂omLaw, P112.Marks (mo x) := by
  have h1 : MeasurePreserving Prod.fst omLaw ((S05.K 2 1).prod un) := measurePreserving_fst
  exact h1.quasiMeasurePreserving.ae (ae_of_ae_map P229.measurable_fresh.aemeasurable P650.marks_ae)

/-- The sample from its parts, the spare fields last. -/
def join (z : (Inp × Xt) × (ℕ → Fld dWin)) : Smp := (z.1.1, fun n => (z.1.2.1 n, (z.1.2.2 n, z.2 n)))

theorem join_law : MeasurePreserving join ((inpLaw.prod ((Measure.infinitePi fun _ : ℕ => S05.K 2 1).prod
    (Measure.infinitePi fun _ : ℕ => (volume : Measure I)))).prod (Measure.infinitePi fun _ : ℕ => levelLaw 0)) law := by
  set A := Measure.infinitePi fun _ : ℕ => S05.K 2 1
  set B := Measure.infinitePi fun _ : ℕ => levelLaw 0
  set U := Measure.infinitePi fun _ : ℕ => (volume : Measure I)
  have z1 := P485.zip_law (volume : Measure I) (levelLaw 0)
  have z2 := P485.zip_law (S05.K 2 1) ((volume : Measure I).prod (levelLaw 0))
  have s2 := z2.comp (((MeasurePreserving.id A).prod z1).comp (measurePreserving_prodAssoc A U B))
  exact ((MeasurePreserving.id inpLaw).prod s2).comp (measurePreserving_prodAssoc inpLaw (A.prod U) B)

/-- The spare fields are independent of the rest. -/
theorem spare_ind {A : Set (Cs × Xt)} (mA : MeasurableSet A) (W : Finset ℕ) {C : ℕ → Set (Fld dWin)} (mC : ∀ n, MeasurableSet (C n)) :
    law {w | q0 w ∈ A ∧ ∀ n ∈ W, (w.2 n).2.2 ∈ C n} = law {w | q0 w ∈ A} * ∏ n ∈ W, levelLaw 0 (C n) := by
  have mb : MeasurableSet (Set.pi (W : Set ℕ) C) := MeasurableSet.pi W.countable_toSet fun n _ => mC n
  have m1 : MeasurableSet {w | q0 w ∈ A} := meas_q0 mA
  have m2 : MeasurableSet {w : Smp | ∀ n ∈ W, (w.2 n).2.2 ∈ C n} :=
    (measurable_pi_iff.2 fun n => ((measurable_pi_apply n).comp measurable_snd).snd.snd : Measurable fun w : Smp => fun n => (w.2 n).2.2) mb
  let f : Inp × Xt → Cs × Xt := fun x => (signedSample 0 (freshMarked x.1.1 x.1.2.1, x.1.2.2), x.2)
  have mf : Measurable f := ((P475.sample_meas P463.Q13_transport_of 0).comp (P650.meas_fresh.comp measurable_fst)).prodMk measurable_snd
  have e1 : join ⁻¹' {w | q0 w ∈ A ∧ ∀ n ∈ W, (w.2 n).2.2 ∈ C n} = (f ⁻¹' A) ×ˢ Set.pi (W : Set ℕ) C := by ext z; rfl
  have e2 : join ⁻¹' {w | q0 w ∈ A} = (f ⁻¹' A) ×ˢ univ := by ext z; exact (and_iff_left (mem_univ _)).symm
  have k1 := join_law.measure_preimage (s := {w | q0 w ∈ A ∧ ∀ n ∈ W, (w.2 n).2.2 ∈ C n}) (m1.inter m2).nullMeasurableSet
  have k2 := join_law.measure_preimage m1.nullMeasurableSet
  rw [← k1, ← k2, e1, e2, Measure.prod_prod, Measure.prod_prod, measure_univ, mul_one, Measure.infinitePi_pi _ fun n _ => mC n]

end CriticalFK.P1720
