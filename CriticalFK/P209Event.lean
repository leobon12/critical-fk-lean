import CriticalFK.P209CutGreen
import CriticalFK.P209Piece
import CriticalFK.P209Walls

/-! P209: the event that a wall has a given parent, its measurability, and the cut layer as a random layer. -/
set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology Metric LQGMetric
open IGBlueprint hiding Wall
open scoped ENNReal Classical

namespace CriticalFK.P209
open S10 P202

theorem canon_valid {W : Wall} (hW : W.Valid) : (canon W).Valid := by
  refine ⟨hW.1, ?_⟩
  have hn : ¬ ∀ m, pt (rationalPoint m) ∉ W.side .left := by
    obtain ⟨n, hn⟩ := exists_rp (side_open hW .left) (sides hW .left).connA.nonempty
    exact fun h => h n hn
  exact fun h5 => (side_disj hW .left).le_bot ⟨fpt_mem hn, h5⟩

theorem sw_canon {W : Wall} (hW : W.Valid) (s : Side) : sw s (canon W) = sideWindow W s := by
  rw [sw_eq (canon_valid hW)]
  unfold sideWindow
  rw [P208.sameWall_side (canon_same hW)]

theorem lay_canon {W : Wall} (hW : W.Valid) (s : Side) (J : AuxiliaryField) :
    lay s (canon W, liftAtWall J W) = lyr J W s := by
  rw [lay_eq (canon_valid hW)]
  show fl (sideWindow (canon W) s) ((canon W).datum s) (liftAtWall J W) = fl _ _ _
  unfold sideWindow
  rw [P208.sameWall_side (canon_same hW), P208.sameWall_datum (canon_same hW)]

/-- The cut layer as a function of the walls and the lifts. -/
def ldM (s t : Side) (q : (Wall × Wall) × (PlaneField × PlaneField)) : Layer :=
  cutL s q.1.1 (lay t (q.1.2, q.2.2)) fun i =>
    layerMean (sw t q.1.2) (lay t (q.1.2, q.2.2)) (rationalPoint i) + (q.2.1 one0 - q.2.2 one0)

/-- The mean at a point of a random window and layer. -/
theorem meas_lm {α : Type} [MeasurableSpace α] {U : α → Window} {A : α → Layer} (hU : Measurable U)
    (hA : Measurable A) (z : ℂ) : Measurable fun x => layerMean (U x) (A x) z := by
  have h := measurable_layerMean
  generalize hg : (fun p : (Window × Layer) × ℂ => layerMean p.1.1 p.1.2 p.2) = g at h
  have e : (fun x => layerMean (U x) (A x) z) = fun x => g ((U x, A x), z) := by rw [← hg]
  rw [e]
  exact h.comp ((hU.prodMk hA).prodMk measurable_const)

/-- The cut layer with random entries. -/
theorem meas_ld {α : Type} [MeasurableSpace α] {W : α → Wall} {A : α → Layer} {U : α → Window} {r : α → ℝ}
    (hW : Measurable W) (hA : Measurable A) (hU : Measurable U) (hr : Measurable r) (s : Side) :
    Measurable fun x => cutL s (W x) (A x) fun i => layerMean (U x) (A x) (rationalPoint i) + r x :=
  measurable_cutL s hW hA (measurable_pi_iff.2 fun i => (meas_lm hU hA _).add hr)

theorem measurable_ldM (ha : U6_1a) (s t : Side) : Measurable (ldM s t) := by
  have h0 : Measurable fun q : (Wall × Wall) × (PlaneField × PlaneField) => q.1.2 := measurable_snd.comp measurable_fst
  have h1 : Measurable fun q : (Wall × Wall) × (PlaneField × PlaneField) => (q.1.2, q.2.2) :=
    h0.prodMk (measurable_snd.comp measurable_snd)
  have h2 : Measurable fun q : (Wall × Wall) × (PlaneField × PlaneField) => lay t (q.1.2, q.2.2) :=
    (measurable_lay ha t).comp h1
  have h3 : Measurable fun q : (Wall × Wall) × (PlaneField × PlaneField) => sw t q.1.2 := (measurable_sw t).comp h0
  have h4 : Measurable fun q : (Wall × Wall) × (PlaneField × PlaneField) => q.2.1 one0 - q.2.2 one0 :=
    ((measurable_distOn_apply one0).comp (measurable_fst.comp measurable_snd)).sub
      ((measurable_distOn_apply one0).comp (measurable_snd.comp measurable_snd))
  have h5 : Measurable fun q : (Wall × Wall) × (PlaneField × PlaneField) => q.1.1 := measurable_fst.comp measurable_fst
  exact meas_ld h5 h2 h3 h4 s

theorem ld_eq {J : AuxiliaryField} {W P : Wall} (hW : W.Valid) (hP : P.Valid) (s t : Side) :
    ld J s t W P = ldM s t ((canon W, canon P), (liftAtWall J W, liftAtWall J P)) := by
  unfold ld ldM cutL
  simp only [lay_canon hP, sw_canon hW, sw_canon hP, sw_eq hW]
  rfl

/-- The parameters of the event. -/
structure Prm where
  Ef : Set Wall
  Et : Set Wall
  j : ℕ
  κ : ℝ
  l : ℤ
  s : Side
  t : Side

/-- The `m`th even wall encloses the side `s` of the `n`th odd wall, with the given data. -/
structure Rl (θ : Prm) (J : AuxiliaryField) (n m : ℕ) : Prop where
  onF : (J, n) ∈ On false
  onT : (J, m) ∈ On true
  inF : canon (wl false (J, n)) ∈ θ.Ef
  inT : canon (wl true (J, m)) ∈ θ.Et
  enc : Enc (walls true J) (wl false (J, n)) θ.s (wl true (J, m)) θ.t
  back : rp θ.j ∈ (wl true (J, m)).side θ.t.opp
  gap : gap J (wl false (J, n)) (wl true (J, m)) = θ.κ
  level : (wl true (J, m)).level = θ.l

theorem Rl.occF {θ : Prm} {J : AuxiliaryField} {n m : ℕ} (h : Rl θ J n m) : Occurs (walls false J) (wl false (J, n)) :=
  ⟨n, on_occurs h.onF⟩
theorem Rl.occT {θ : Prm} {J : AuxiliaryField} {n m : ℕ} (h : Rl θ J n m) : Occurs (walls true J) (wl true (J, m)) :=
  ⟨m, on_occurs h.onT⟩

/-- The parent is unique. -/
theorem Rl.unique {θ : Prm} {J : AuxiliaryField} (hJ : Nice J) {n m m' : ℕ} (h : Rl θ J n m) (h' : Rl θ J n m') :
    m = m' :=
  (hJ.valid true).2.1 _ _ _ _ (on_occurs h.onT) (on_occurs h'.onT)
    (enc_unique (hJ.valid true) (valid_of (hJ.valid false) h.occF) h.occT h'.occT h.enc h'.enc h.back h'.back).1

section
variable (hh : U6_1h)
include hh

theorem meas_mem_side (p : Bool) (n i : ℕ) (u : Side) :
    MeasurableSet {J : AuxiliaryField | rp i ∈ (wl p (J, n)).side u} :=
  ((measurable_wl hh p).comp (emb n).measurable) (measurableSet_side _ u)

theorem meas_meet (p q : Bool) (n m : ℕ) (u v : Side) :
    MeasurableSet {J : AuxiliaryField | Meet ((wl p (J, n)).side u) ((wl q (J, m)).side v)} := by
  have e : {J : AuxiliaryField | Meet ((wl p (J, n)).side u) ((wl q (J, m)).side v)} =
      ⋃ i, {J : AuxiliaryField | rp i ∈ (wl p (J, n)).side u} ∩ {J | rp i ∈ (wl q (J, m)).side v} := by
    ext J; simp only [Meet, mem_iUnion, mem_inter_iff, mem_ofPred_eq]
  rw [e]
  exact MeasurableSet.iUnion fun i => (meas_mem_side hh p n i u).inter (meas_mem_side hh q m i v)

/-- The enclosing relation through rational points. -/
def EncM (s t : Side) (J : AuxiliaryField) (n m : ℕ) : Prop :=
  ¬ Meet ((wl false (J, n)).side s) ((wl true (J, m)).side t.opp) ∧
    ∀ (k : ℕ) (u : Side), (J, k) ∈ On true → k ≠ m → ¬ Meet ((wl true (J, k)).side u) ((wl true (J, m)).side t.opp) →
      Meet ((wl false (J, n)).side s) ((wl true (J, k)).side u.opp)

omit hh in
theorem enc_encM {J : AuxiliaryField} (hJ : Nice J) {n m : ℕ} (hn : (J, n) ∈ On false) (hm : (J, m) ∈ On true)
    (s t : Side) : Enc (walls true J) (wl false (J, n)) s (wl true (J, m)) t ↔ EncM s t J n m := by
  have hW := valid_of (hJ.valid false) ⟨n, on_occurs hn⟩
  have hP := valid_of (hJ.valid true) ⟨m, on_occurs hm⟩
  unfold Enc EncM
  rw [not_meet (side_open hW s) (side_open hP _)]
  refine and_congr_right fun _ => ⟨fun h k u hk hkm hd => ?_, fun h V u hV => ?_⟩
  · have hV := valid_of (hJ.valid true) ⟨k, on_occurs hk⟩
    by_contra hn'
    refine h _ u ⟨⟨k, on_occurs hk⟩, fun he => hkm ((hJ.valid true).2.1 _ _ _ _ (on_occurs hk) (on_occurs hm) he), ?_⟩
      ((not_meet (side_open hW s) (side_open hV _)).1 hn')
    exact (sub_iff hP (side_open hV u)).2 ((not_meet (side_open hV u) (side_open hP _)).1 hd)
  · obtain ⟨k, hk, rfl⟩ := occurs_iff.1 hV.1
    have hVv := valid_of (hJ.valid true) hV.1
    have h1 := h k u hk (fun e => hV.2.1 (by rw [e])) ((not_meet (side_open hVv u) (side_open hP _)).2
      ((sub_iff hP (side_open hVv u)).1 hV.2.2))
    exact fun h2 => ((not_meet (side_open hW s) (side_open hVv _)).2 h2) h1

theorem meas_encM (s t : Side) (n m : ℕ) : MeasurableSet {J : AuxiliaryField | EncM s t J n m} := by
  have e : {J : AuxiliaryField | EncM s t J n m} =
      {J | Meet ((wl false (J, n)).side s) ((wl true (J, m)).side t.opp)}ᶜ ∩
      ⋂ k, ⋂ u, ({J | (J, k) ∈ On true}ᶜ ∪ ({_J | k = m} ∪
        ({J | Meet ((wl true (J, k)).side u) ((wl true (J, m)).side t.opp)} ∪
          {J | Meet ((wl false (J, n)).side s) ((wl true (J, k)).side u.opp)}))) := by
    ext J
    simp only [EncM, mem_ofPred_eq, mem_inter_iff, mem_compl_iff, mem_iInter, mem_union]
    refine and_congr_right fun _ => forall_congr' fun k => forall_congr' fun u => ?_
    tauto
  have hs : Countable Side := by
    have : Function.Injective fun s : Side => (match s with | .left => true | .right => false) := by
      intro a b h; cases a <;> cases b <;> simp_all
    exact this.countable
  rw [e]
  refine (meas_meet hh _ _ _ _ _ _).compl.inter (MeasurableSet.iInter fun k => MeasurableSet.iInter fun u => ?_)
  exact ((emb k).measurable (measurableSet_on hh true)).compl.union ((MeasurableSet.const _).union
    ((meas_meet hh _ _ _ _ _ _).union (meas_meet hh _ _ _ _ _ _)))
end

section
variable (hb : U6_1b) (hh : U6_1h)

/-- Measurable versions of the lifts. -/
def Hl (p : Bool) : AuxiliaryField × ℕ → PlaneField := (lf_aem hb hh p).mk _

theorem measurable_Hl (p : Bool) : Measurable (Hl hb hh p) := (lf_aem hb hh p).measurable_mk

theorem ae_Hl : ∀ᵐ J ∂auxiliaryLaw, ∀ p n, (J, n) ∈ On p → lf p (J, n) = Hl hb hh p (J, n) :=
  ae_all_iff.2 fun p => ae_on_sec (measurableSet_on hh p).nullMeasurableSet (lf_aem hb hh p).ae_eq_mk

include hb hh

/-- **The event is measurable.** -/
theorem null_rl {θ : Prm} (hf : MeasurableSet θ.Ef) (ht : MeasurableSet θ.Et) (hN : ∀ᵐ J ∂auxiliaryLaw, Nice J)
    (n m : ℕ) : NullMeasurableSet {J | Rl θ J n m} auxiliaryLaw := by
  have w : ∀ p k, Measurable fun J : AuxiliaryField => wl p (J, k) := fun p k =>
    (measurable_wl hh p).comp (emb k).measurable
  have g : ∀ p k, Measurable fun J : AuxiliaryField => Hl hb hh p (J, k) one0 := fun p k =>
    (measurable_distOn_apply one0).comp ((measurable_Hl hb hh p).comp (emb k).measurable)
  let S : Set AuxiliaryField := {J | (J, n) ∈ On false} ∩ ({J | (J, m) ∈ On true} ∩
    ({J | canon (wl false (J, n)) ∈ θ.Ef} ∩ ({J | canon (wl true (J, m)) ∈ θ.Et} ∩ ({J | EncM θ.s θ.t J n m} ∩
    ({J | rp θ.j ∈ (wl true (J, m)).side θ.t.opp} ∩ ({J | Hl hb hh false (J, n) one0 - Hl hb hh true (J, m) one0 = θ.κ} ∩
    {J | (wl true (J, m)).level = θ.l}))))))
  have hS : MeasurableSet S := by
    refine ((emb n).measurable (measurableSet_on hh false)).inter (((emb m).measurable (measurableSet_on hh true)).inter
      (((measurable_canon.comp (w false n)) hf).inter (((measurable_canon.comp (w true m)) ht).inter
      ((meas_encM hh _ _ _ _).inter ((meas_mem_side hh _ _ _ _).inter ((measurableSet_eq_fun ((g false n).sub (g true m))
      measurable_const).inter ((measurable_level.comp (w true m)) (measurableSet_singleton _))))))))
  refine hS.nullMeasurableSet.congr (eventuallyEqSet_iff.2 ?_)
  filter_upwards [hN, ae_Hl hb hh] with J hJ hH
  constructor
  · rintro ⟨a, b, c, d, e, f, g, h⟩
    refine ⟨a, b, c, d, (enc_encM hJ a b _ _).2 e, f, ?_, h⟩
    have g' : Hl hb hh false (J, n) one0 - Hl hb hh true (J, m) one0 = θ.κ := g
    rw [← hH false n a, ← hH true m b] at g'
    exact g'
  · rintro ⟨a, b, c, d, e, f, g, h⟩
    refine ⟨a, b, c, d, (enc_encM hJ a b _ _).1 e, f, ?_, h⟩
    show Hl hb hh false (J, n) one0 - Hl hb hh true (J, m) one0 = θ.κ
    rw [← hH false n a, ← hH true m b]
    exact g

/-- The random cut layer. -/
def LM (s t : Side) (n m : ℕ) (J : AuxiliaryField) : Layer :=
  ldM s t ((canon (wl false (J, n)), canon (wl true (J, m))), (Hl hb hh false (J, n), Hl hb hh true (J, m)))

theorem measurable_LM (ha : U6_1a) (s t : Side) (n m : ℕ) : Measurable (LM hb hh s t n m) := by
  have w : ∀ p k, Measurable fun J : AuxiliaryField => wl p (J, k) := fun p k =>
    (measurable_wl hh p).comp (emb k).measurable
  have g : ∀ p k, Measurable fun J : AuxiliaryField => Hl hb hh p (J, k) := fun p k =>
    (measurable_Hl hb hh p).comp (emb k).measurable
  exact (measurable_ldM ha s t).comp ((((measurable_canon.comp (w false n))).prodMk (measurable_canon.comp (w true m))).prodMk
    ((g false n).prodMk (g true m)))

theorem ae_LM (hN : ∀ᵐ J ∂auxiliaryLaw, Nice J) : ∀ᵐ J ∂auxiliaryLaw, ∀ s t n m, (J, n) ∈ On false → (J, m) ∈ On true →
    ld J s t (wl false (J, n)) (wl true (J, m)) = LM hb hh s t n m J := by
  filter_upwards [hN, ae_Hl hb hh] with J hJ hH s t n m hn hm
  rw [ld_eq (valid_of (hJ.valid false) ⟨n, on_occurs hn⟩) (valid_of (hJ.valid true) ⟨m, on_occurs hm⟩)]
  unfold LM
  rw [← hH false n hn, ← hH true m hm]
  rfl
end

/-- Sets of pairs with measurable sections. -/
theorem null_of_sections {S : Set (AuxiliaryField × ℕ)} (h : ∀ n, NullMeasurableSet {J | (J, n) ∈ S} auxiliaryLaw) :
    NullMeasurableSet S ct := by
  choose T hT he using h
  refine ⟨⋃ n, Prod.snd ⁻¹' {n} ∩ Prod.fst ⁻¹' T n, MeasurableSet.iUnion fun n =>
    (measurable_snd (measurableSet_singleton n)).inter (measurable_fst (hT n)), eventuallyEqSet_iff.2 (ae_ct.2 ?_)⟩
  filter_upwards [ae_all_iff.2 fun n => eventuallyEqSet_iff.1 (he n)] with J hJ n
  refine (hJ n).trans ?_
  simp only [mem_iUnion, mem_inter_iff, mem_preimage, mem_singleton_iff]
  exact ⟨fun h => ⟨n, rfl, h⟩, fun ⟨k, h1, h2⟩ => by rw [h1]; exact h2⟩

/-- Functions of pairs with measurable sections. -/
theorem aem_of_sections {Z : Type} [MeasurableSpace Z] {f : AuxiliaryField × ℕ → Z}
    (h : ∀ n, AEMeasurable (fun J => f (J, n)) auxiliaryLaw) : AEMeasurable f ct := by
  choose g hg he using h
  refine ⟨fun x => g x.2 x.1, measurable_from_prod_countable_left fun n => hg n, ae_ct.2 ?_⟩
  filter_upwards [ae_all_iff.2 he] with J hJ n using hJ n

end CriticalFK.P209
