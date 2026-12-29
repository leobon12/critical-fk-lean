import CriticalFK.P1945Event
import CriticalFK.P131Typical
import CriticalFK.P1901Slots

/-! P1945, part 9: **the clause `touch`** (`touch_meas`): the inverse of an injective chart is a random variable (`inverse_ae`), and the turned scene with fresh
tapes has the law of the scene. -/
set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped ENNReal NNReal Classical
namespace CriticalFK.P1945
open P1854 P650 P1940
open S11 (QuantumChart)

/-- `S04.lengthTurn` as a function of one variable. -/
def len1 (q : (S04.DiskState × ℂ) × ℂ) : ℝ := S04.lengthTurn (q.1.1.2.2 : Measure ℂ) q.1.2 q.2
theorem len1_meas : Measurable len1 := P131.measurable_lengthTurn
theorem len1_eq (d : S04.DiskState) (v : ℂ) : len1 ((d,1),v) = S04.lengthTurn (d.2.2 : Measure ℂ) 1 v := rfl
theorem turn_ae {X : Type} [MeasurableSpace X] {ν : Measure X} {d : X → S04.DiskState} {v : X → ℂ} (hd : AEMeasurable d ν) (hv : AEMeasurable v ν) :
    AEMeasurable (fun x => len1 ((d x,(1 : ℂ)),v x)) ν := by
  have h2 : AEMeasurable (fun x => (((d x,(1 : ℂ)),v x) : (S04.DiskState × ℂ) × ℂ)) ν := (hd.prodMk aemeasurable_const).prodMk hv
  exact len1_meas.comp_aemeasurable h2

/-- Injective on the closed disk. -/
def inj : Set (QuantumChart × Sph) := {y | InjOn y.1.embed (closure IGBlueprint.D)}

theorem embed_eq_meas : MeasurableSet {q : (QuantumChart × Sph) × ℂ | q.1.1.embed q.2 = q.1.2} :=
  measurableSet_eq_fun (P227.measurable_chart_embed.comp (measurable_fst.fst.prodMk measurable_snd)) measurable_fst.snd

theorem inj_null (ν : Measure (QuantumChart × Sph)) [SFinite ν] : NullMeasurableSet inj ν := by
  have := P227.quantum_standard
  have m1 : Measurable fun q : (QuantumChart × Sph) × (ℂ × ℂ) => q.1.1.embed q.2.1 := P227.measurable_chart_embed.comp (measurable_fst.fst.prodMk measurable_snd.fst)
  have m2 : Measurable fun q : (QuantumChart × Sph) × (ℂ × ℂ) => q.1.1.embed q.2.2 := P227.measurable_chart_embed.comp (measurable_fst.fst.prodMk measurable_snd.snd)
  have mC : MeasurableSet (closure IGBlueprint.D) := isClosed_closure.measurableSet
  have h : MeasurableSet {q : (QuantumChart × Sph) × (ℂ × ℂ) | (q.2.1 ∈ closure IGBlueprint.D ∧ q.2.2 ∈ closure IGBlueprint.D) ∧
      q.1.1.embed q.2.1 = q.1.1.embed q.2.2 ∧ ¬q.2.1 = q.2.2} :=
    ((measurable_snd.fst mC).inter (measurable_snd.snd mC)).inter ((measurableSet_eq_fun m1 m2).inter (measurableSet_eq_fun measurable_snd.fst measurable_snd.snd).compl)
  refine (InteractingSLE.nullMeasurableSet_setOf_exists h ν).compl.congr (.of_forall fun y => propext ⟨fun hy => ?_, fun hy => ?_⟩)
  · intro z hz z' hz' e
    by_contra hn
    exact hy ⟨(z,z'), ⟨hz, hz'⟩, e, hn⟩
  · rintro ⟨⟨z, z'⟩, ⟨hz, hz'⟩, e, hn⟩
    exact hn (hy hz hz' e)

/-- **The inverse of an injective chart is a random variable.** -/
theorem inverse_ae (ν : Measure (QuantumChart × Sph)) [SFinite ν] : AEMeasurable (fun y : QuantumChart × Sph => if y ∈ inj then y.1.inverse y.2 else 0) ν := by
  have := P227.quantum_standard
  have mC : MeasurableSet (closure IGBlueprint.D) := isClosed_closure.measurableSet
  let ex : Set ℂ → Set (QuantumChart × Sph) := fun B => {y | ∃ z, (z ∈ closure IGBlueprint.D ∧ z ∈ B) ∧ y.1.embed z = y.2}
  have hex : ∀ B, MeasurableSet B → NullMeasurableSet (ex B) ν := fun B mB => by
    have h : MeasurableSet {q : (QuantumChart × Sph) × ℂ | (q.2 ∈ closure IGBlueprint.D ∧ q.2 ∈ B) ∧ q.1.1.embed q.2 = q.1.2} :=
      ((measurable_snd mC).inter (measurable_snd mB)).inter embed_eq_meas
    exact InteractingSLE.nullMeasurableSet_setOf_exists h ν
  let j : ℂ := Classical.choice ⟨(0 : ℂ)⟩
  refine NullMeasurable.aemeasurable fun B mB => ?_
  have e : (fun y : QuantumChart × Sph => if y ∈ inj then y.1.inverse y.2 else 0) ⁻¹' B =
      (inj ∩ ex B) ∪ ((inj ∩ ((ex univ)ᶜ ∩ {_y | j ∈ B})) ∪ (injᶜ ∩ {_y | (0 : ℂ) ∈ B})) := by
    ext y
    by_cases hi : y ∈ inj
    · by_cases hx : ∃ z, z ∈ closure IGBlueprint.D ∧ y.1.embed z = y.2
      · have h1 : y.1.inverse y.2 ∈ closure IGBlueprint.D := Function.invFunOn_mem hx
        have h2 : y.1.embed (y.1.inverse y.2) = y.2 := Function.invFunOn_eq hx
        have h3 : y ∈ ex univ := by obtain ⟨z, a, b⟩ := hx; exact ⟨z, ⟨a, mem_univ z⟩, b⟩
        simp only [mem_preimage, hi, ite_true, mem_union, mem_inter_iff, true_and, mem_compl_iff, h3, not_true_eq_false, false_and, or_false]
        constructor
        · intro h; exact ⟨_, ⟨h1, h⟩, h2⟩
        · rintro ⟨z, ⟨a, b⟩, c⟩
          rw [hi h1 a (h2.trans c.symm)]; exact b
      · have h1 : y.1.inverse y.2 = j := dite_eq_right hx
        have h3 : y ∉ ex univ := by rintro ⟨z, ⟨a, -⟩, b⟩; exact hx ⟨z, a, b⟩
        have h4 : y ∉ ex B := by rintro ⟨z, ⟨a, -⟩, b⟩; exact hx ⟨z, a, b⟩
        simp only [mem_preimage, hi, ite_true, mem_union, mem_inter_iff, true_and, mem_compl_iff, h3, not_false_eq_true, h4, false_or, not_true_eq_false,
          false_and, or_false, h1, mem_ofPred_eq]
    · simp only [mem_preimage, hi, ite_false, mem_union, mem_inter_iff, false_and, mem_compl_iff, not_false_eq_true, true_and, false_or, mem_ofPred_eq]
  rw [e]
  have i := inj_null ν
  exact (i.inter (hex B mB)).union ((i.inter ((hex univ MeasurableSet.univ).compl.inter (MeasurableSet.const _).nullMeasurableSet)).union
    (i.compl.inter (MeasurableSet.const _).nullMeasurableSet))

section
variable {Λ : Measure Scene} {M : ℕ → Set Scene} {D : ℕ → Scene → Window} {m : ℕ → Scene → ℝ} (H : Setting Λ M D m)
include H

/-- The turned scene with the second tapes. -/
theorem turned_pres : MeasurePreserving (fun q : ((Scene × Tapes) × ℝ) × Tapes => (q.1.1.1.turn q.1.2,q.2)) (((Λ.prod tapesLaw).prod unif).prod tapesLaw)
    (Λ.prod tapesLaw) := by
  have := H.scene.prob
  have t : MeasurePreserving (fun p : Scene × ℝ => p.1.turn p.2) (Λ.prod unif) Λ := by
    refine ⟨turn_meas.fst, ?_⟩
    have e := congrArg (Measure.map Prod.fst) H.scene.turned
    rw [Measure.map_map measurable_fst turn_meas, Measure.map_fst_prod, measure_univ, one_smul] at e
    exact e
  have r : MeasurePreserving (fun p : (Scene × Tapes) × ℝ => (p.1.1,p.2)) ((Λ.prod tapesLaw).prod unif) (Λ.prod unif) :=
    (measurePreserving_fst (μ := Λ) (ν := tapesLaw)).prod (MeasurePreserving.id unif)
  exact (t.comp r).prod (MeasurePreserving.id tapesLaw)

theorem first_pres : MeasurePreserving (fun q : ((Scene × Tapes) × ℝ) × Tapes => q.1.1) (((Λ.prod tapesLaw).prod unif).prod tapesLaw) (Λ.prod tapesLaw) := by
  have := H.scene.prob
  exact measurePreserving_fst.comp measurePreserving_fst

/-- Scene, tapes, turn, second tapes. -/
abbrev Two := ((Scene × Tapes) × ℝ) × Tapes
omit H in
/-- Their law. -/
def twoLaw (Λ : Measure Scene) : Measure Two := ((Λ.prod tapesLaw).prod unif).prod tapesLaw

/-- The closing point of A on the sphere. -/
def closing (A : Adr) (p : Scene × Tapes) : Sph := (P1854.chartAt p.1 p.2 A).embed (giftAt p.1 p.2 A).disk.2

theorem closing_meas (A : Adr) : AEMeasurable (closing A) (Λ.prod tapesLaw) :=
  P227.measurable_chart_embed.comp_aemeasurable ((chartAt_meas H.scene H.known A).prodMk
    (measurable_snd.comp_aemeasurable ((all_ae H.known A.2).1.md.comp_quasiMeasurePreserving (seed_pres H.scene A.1).quasiMeasurePreserving)))

/-- The point in the chart. -/
def label (y : QuantumChart × Sph) : ℝ := len1 ((y.1.disk,1),if y ∈ inj then y.1.inverse y.2 else 0)

omit H in
theorem label_ae (ν : Measure (QuantumChart × Sph)) [SFinite ν] : AEMeasurable label ν := by
  have h1 : AEMeasurable (fun y : QuantumChart × Sph => y.1.disk) ν := (P231.measurable_disk.comp measurable_fst).aemeasurable
  exact turn_ae h1 (inverse_ae ν)

def spotAt (A : Adr) (n : ℕ) (q : Two) : QuantumChart × Sph := (pick (q.1.1.1.turn q.1.2) q.2 n,closing A q.1.1)

theorem spot_meas (A : Adr) (n : ℕ) : AEMeasurable (spotAt A n) (twoLaw Λ) :=
  ((picks_meas H n).comp_quasiMeasurePreserving (turned_pres H).quasiMeasurePreserving).prodMk
    ((closing_meas H A).comp_quasiMeasurePreserving (first_pres H).quasiMeasurePreserving)

theorem number_null (A : Adr) (o : Option ℕ) : NullMeasurableSet {p : Scene × Tapes | o = number p.1 p.2 A} (Λ.prod tapesLaw) := by
  have hE : ∀ n, NullMeasurableSet {p : Scene × Tapes | some n = number p.1 p.2 A} (Λ.prod tapesLaw) := fun n =>
    (named_null H A n).congr (.of_forall fun p => propext number_iff.symm)
  cases o with
  | some n => exact hE n
  | none =>
    refine (NullMeasurableSet.iUnion hE).compl.congr (.of_forall fun q => propext ⟨fun h => ?_, fun h => ?_⟩)
    · cases e : number q.1 q.2 A with
      | none => exact e.symm
      | some n => exact absurd (mem_iUnion.2 ⟨n, e.symm⟩) h
    · intro h'
      obtain ⟨n, hn⟩ := mem_iUnion.1 h'
      exact Option.some_ne_none n (hn.trans h.symm)

theorem closing_ae (A : Adr) : ∀ᵐ p ∂Λ.prod tapesLaw, (giftAt p.1 p.2 A).disk.2 ∈ Metric.closedBall (0 : ℂ) 1 := by
  refine (seed_pres H.scene A.1).quasiMeasurePreserving.ae (p := fun ζ : P1854.Seed => (P1940.disk A.2 ζ).2 ∈ Metric.closedBall (0 : ℂ) 1) ?_
  have C := (all_ae H.known A.2).1
  have := C.probi
  have e : seedLaw.map (P1940.disk A.2) = S05.K 2 1 := by
    have e := congrArg (Measure.map Prod.snd) C.dsk
    rw [AEMeasurable.map_map_of_aemeasurable measurable_snd.aemeasurable (C.mi.prodMk C.md), Measure.map_snd_prod, measure_univ, one_smul] at e
    exact e
  refine ae_of_ae_map (p := fun d : S05.D => d.2 ∈ Metric.closedBall (0 : ℂ) 1) C.md ?_
  rw [e]
  exact (P231.ae_K P158.l44 P192.intrinsic_version_closed one_pos).mono fun d hd => mem_closedBall_zero_iff.2 hd.root.le

omit H in
theorem touch_some {S S' : Scene} {τ τ' : Tapes} {A : Adr} {n : ℕ} (e : some n = number S τ A) (e' : S'.1 = S.1) (g : Good S' τ')
    (d : (giftAt S τ A).disk.2 ∈ Metric.closedBall (0 : ℂ) 1) : touchLabel S τ S' τ' A = label (pick S' τ' n,closing A (S,τ)) := by
  have hn := number_iff.1 e
  have hs : S'.bare = S.bare := by
    unfold Scene.bare Scene.slice Scene.real Scene.field Scene.wall Scene.face
    rw [e']
  have hm : K13.Met S'.bare n := by rw [hs]; exact hn.2.toCell.bare
  obtain ⟨B, -, hc, he⟩ := pick_spec (g.callers.onto n hm)
  have hi : (pick S' τ' n,closing A (S,τ)) ∈ inj := by
    show InjOn (pick S' τ' n).embed (closure IGBlueprint.D)
    rw [he]; exact hc.valid.2.1
  have hw : closing A (S,τ) = emb S τ A (giftAt S τ A).disk.2 := cell_embed hn.2.toCell d
  unfold touchLabel label
  rw [← e, ite_eq_left hi, len1_eq]
  show S04.lengthTurn (pick S' τ' n).disk.2.2 1 ((pick S' τ' n).inverse (emb S τ A (giftAt S τ A).disk.2)) =
    S04.lengthTurn (pick S' τ' n).disk.2.2 1 ((pick S' τ' n).inverse (closing A (S,τ)))
  rw [hw]

/-- **The clause `touch`.** -/
theorem touch_meas (A : Adr) : AEMeasurable (fun q : Two => touchLabel q.1.1.1 q.1.1.2 (q.1.1.1.turn q.1.2) q.2 A) (twoLaw Λ) := by
  have := H.scene.prob
  have : IsProbabilityMeasure (twoLaw Λ) := by unfold twoLaw; infer_instance
  have p1 : Measure.QuasiMeasurePreserving (fun q : Two => q.1.1) (twoLaw Λ) (Λ.prod tapesLaw) := (first_pres H).quasiMeasurePreserving
  have p2 : Measure.QuasiMeasurePreserving (fun q : Two => (q.1.1.1.turn q.1.2,q.2)) (twoLaw Λ) (Λ.prod tapesLaw) := (turned_pres H).quasiMeasurePreserving
  refine glue (ι := Option ℕ) (E := fun o => {q | o = number q.1.1.1 q.1.1.2 A}) (g := fun o => o.elim (fun _ => 0) fun n q => label (spotAt A n q))
    (fun o => (number_null H A o).preimage p1) (.of_forall fun q => ⟨_, rfl⟩) (fun o => ?_) (fun o => ?_)
  · cases o with
    | none => exact aemeasurable_const
    | some n => exact (label_ae _).comp_aemeasurable (spot_meas H A n)
  · cases o with
    | none =>
      refine .of_forall fun q hq => ?_
      have e : number q.1.1.1 q.1.1.2 A = none := Eq.symm hq
      unfold touchLabel
      rw [e]; rfl
    | some n =>
      filter_upwards [p2.ae H.good, p1.ae (closing_ae H A)] with q a d hq
      exact touch_some hq rfl a d
end

end CriticalFK.P1945
#print axioms CriticalFK.P1945.touch_meas
