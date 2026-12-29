import CriticalFK.P564FanTree
import CriticalFK.I01StatementsActualDensity
import Mathlib.Probability.ProductMeasure

/-! The unexplored disks of the pieces outside of the blocks: what is known at their entry
(header), their private tapes, and the canonical continuation of a disk with given entry data. -/
noncomputable section
open Set MeasureTheory ProbabilityTheory
open scoped Classical ENNReal
namespace CriticalFK.P564
open I01

/-- Entry data of all pieces: modes of the block entries, modes of the nuisance entries, and
perimeters of the nuisance entries (`none`: there is no such entry). -/
abbrev Header := ((ℕ → ℕ → EntryMode) × (ℕ → EntryMode)) × (ℕ → Option ℕ)

/-- For every label whether it is inside of the disk, and the ends of the arc of these labels. A
label outside has the value 1, which is also a limit of labels inside. -/
abbrev EntryExtra := (ℕ → Bool) × ℝ × ℝ

/-- Entry data with perimeters in units of P, and what is needed to see the labels in the limit. -/
abbrev ScaledHeader :=
  (((ℕ → ℕ → EntryMode) × (ℕ → EntryMode)) × (ℕ → Unit ⊕ ℝ)) × (ℕ → EntryExtra)

def scaledSize (P : ℝ) : Option ℕ → Unit ⊕ ℝ
  | none => .inl ()
  | some n => .inr ((n : ℝ) / P)

def insideLabel : Unit ⊕ ℝ → Bool
  | .inl _ => false
  | .inr r => decide (r < 1)

def labelOr (d : ℝ) : Unit ⊕ ℝ → ℝ
  | .inl _ => d
  | .inr r => if r < 1 then r else d

/-- The label of a slot inside of the disk, the active slot (label 0) excluded. -/
def lowLabel : Unit ⊕ ℝ → ℝ
  | .inl _ => 1
  | .inr r => if 0 < r ∧ r < 1 then r else 1

def entryExtra (m : EntryMode) : EntryExtra :=
  (fun k => insideLabel (m.2.2.1 k),⨅ k, lowLabel (m.2.2.1 k),⨆ k, labelOr 0 (m.2.2.1 k))

def scaleHeader (P : ℝ) (h : Header) : ScaledHeader :=
  ((h.1,fun i => scaledSize P (h.2 i)),fun i => entryExtra (h.1.2 i))

/-- Typical limits of the data of one entry: it is absent, or its perimeter is positive and it is
fresh or has distinct labels, which are dense in one arc or outside. -/
def RegularEntry (size : Unit ⊕ ℝ) (m : EntryMode) (e : EntryExtra) : Prop :=
  size = .inl () ∨ (∃ r, 0 < r ∧ size = .inr r) ∧ (m.1 = true ∨
    (0 ≤ e.2.1 ∧ e.2.1 < e.2.2 ∧ e.2.2 ≤ 1 ∧
      (∀ k, e.1 k = false ∧ m.2.2.1 k = .inr 1 ∨
        e.1 k = true ∧ ∃ x ∈ Ioo e.2.1 e.2.2, m.2.2.1 k = .inr x) ∧
      (∀ k l, e.1 k = true → m.2.2.1 k = m.2.2.1 l → k = l) ∧
      ∀ a b, e.2.1 ≤ a → a < b → b ≤ e.2.2 →
        ∃ k, e.1 k = true ∧ ∃ x ∈ Ioo a b, m.2.2.1 k = .inr x))

def RegularHeader (h : ScaledHeader) : Prop :=
  ∀ i, RegularEntry (h.1.2 i) (h.1.1.2 i) (h.2 i)

section Canonical
variable {p : ℕ} {D : S03.Disk p}

/-- The caller which enters a canonical disk with a given mode. A fresh caller draws its source
from the tape. An inherited one starts at slot 0; its target list has the private key [2],
which no disk has, and one slot more than the boundary for the labels outside of the disk;
the eligible slots are those which carry a label. It is never positive; the mode of a stopped
terminal shows the signs of the stopped caller instead. -/
def entryCaller (J : JoinedDisk p D) (u : Seeds) (m : EntryMode) :
    FanCaller (ST1.representative J.sample.1) :=
  if m.1 then freshCaller (J.sample,u) J.interior m.2.1.1 else
    { disk := J.interior
      poolKey := [2]
      originalRim := J.interior.boundary ++ [8 * (ST4.size J.index : ℕ)]
      eligible := J.interior.boundary.filter fun a =>
        ∃ j r, m.2.2.1 j = .inr r ∧ ⌊r * p⌋₊ = J.interior.boundary.idxOf a
      sourceIndex := 0
      fresh := false
      positive := false }

/-- The uniform variable which gives the slot of a transmitted label. -/
def labelSeed (p : ℕ) : Unit ⊕ ℝ → ℝ
  | .inl _ => ((p : ℝ) + 1/2) / (p + 1)
  | .inr r => (((min ⌊r * p⌋₊ p : ℕ) : ℝ) + 1/2) / (p + 1)

/-- The tape of a canonical disk with the entry data written into it: the direction of the loop
around it, and the target list of an inherited caller. -/
def entryTape (J : JoinedDisk p D) (u : Seeds) (m : EntryMode) : Seeds := fun q =>
  if q = (0,[],physicalLoopKey (ST1.representative J.sample.1) J.anchor) then
    (if m.2.1.2 then 0 else 3/4)
  else if m.1 = false ∧ q.1 = 2 ∧ q.2.1 = [2] then labelSeed p (m.2.2.1 q.2.2)
  else u q

end Canonical

/-- The continuation in a full disk D with private tape u and entry mode m. -/
def entryTree (P : ℝ) (D : S08.Filling) (u : Seeds) (m : EntryMode) : S12.PrimaryInput :=
  match joinedDisk D.2 with
  | none => S12.emptyPrimary
  | some J => callerTree (J.sample,entryTape J u m) (entryCaller J (entryTape J u m) m) P
      (pairAreaUnit P)

/-- A fresh critical disk of the given perimeter with a fresh tape; an absent entry has the
point disk, as in `tapeOfEntry`. -/
def freshDisk : Option ℕ → Measure (S08.Filling × Seeds)
  | none => (Measure.dirac ⟨0,S03.pointDisk⟩).prod seedsLaw
  | some n => ((S03.criticalDisk n).map (Sigma.mk n)).prod seedsLaw

/-- Independent fresh disks for finitely many entries. -/
def freshDisks (I : Finset ℕ) (o : ℕ → Option ℕ) : Measure (I → S08.Filling × Seeds) :=
  Measure.pi fun i => freshDisk (o i)

section Actual
variable {Ω : Type} [MeasurableSpace Ω] (p : PrimaryData Ω) (c : FiniteChartCode)

def entryAt (j : ℕ) (z : Ω × MosaicMarks) (i : ℕ) :
    Option (FanCaller (ST1.representative (p.finite j z.1).2.1.1.1)) :=
  nuisanceEntry c (p.finite j z.1) (p.scale j) z.2 i

def headerAt (j : ℕ) (z : Ω × MosaicMarks) : Header :=
  (((finiteRest p c j z).1,(finiteRest p c j z).2.1),
    fun i => (entryAt p c j z i).map (·.disk.filling.1))

/-- The filling of entry number i and the seeds of the map inside of it. An absent entry and a
disk without joined sphere get unused seeds of the sixth supply under their own name. -/
def tapeOfEntry (j : ℕ) (z : Ω × MosaicMarks) (i : ℕ) : S08.Filling × Seeds :=
  let unused : Seeds := fun q => augmentationSeed (p.finite j z.1).2.1.2
    [Encodable.encode c,c.blocks,i,q.1.val,Encodable.encode q.2.1] q.2.2
  match entryAt p c j z i with
  | none => (⟨0,S03.pointDisk⟩,unused)
  | some d => (d.disk.filling, match joinedDisk d.disk.filling.2 with
    | none => unused
    | some J => localizedDiskSeeds (p.finite j z.1).2.1 d.disk J)

/-- Private tapes of all retained disks. -/
def blockTapes (j : ℕ) (z : Ω × MosaicMarks) : Fin c.blocks → BlockSeeds := fun b =>
  actualBlockSeeds c b (p.finite j z.1) (p.scale j) z.2

def blockTapesLaw : Measure (Fin c.blocks → BlockSeeds) := Measure.pi fun _ => blockSeedsLaw

/-- Law of a marked map given its raw key. -/
def givenKey (bound j : ℕ) (k : RawChartKey c) : Measure (Ω × MosaicMarks) :=
  (finiteChartMeasure p c bound j)[|{z | finiteKey p c j z = k}]

end Actual

theorem entryExtra_measurable : Measurable entryExtra := by
  have hl : ∀ k, Measurable fun m : EntryMode => m.2.2.1 k := fun k =>
    (measurable_pi_apply k).comp (measurable_fst.comp (measurable_snd.comp measurable_snd))
  have h0 : Measurable fun r : ℝ => decide (r < 1) := measurable_to_bool (by
    convert measurableSet_Iio (a := (1:ℝ)) using 1
    ext
    simp)
  have h1 : Measurable insideLabel := measurable_fun_sum measurable_const h0
  have h2 : ∀ d, Measurable (labelOr d) := fun d => measurable_fun_sum measurable_const
    (Measurable.ite measurableSet_Iio measurable_id measurable_const)
  have hlow : Measurable lowLabel := measurable_fun_sum measurable_const
    (Measurable.ite measurableSet_Ioo measurable_id measurable_const)
  exact (measurable_pi_iff.2 fun k => h1.comp (hl k)).prodMk
    ((Measurable.iInf fun k => hlow.comp (hl k)).prodMk
      (Measurable.iSup fun k => (h2 0).comp (hl k)))

theorem scaleHeader_measurable (P : ℝ) : Measurable (scaleHeader P) :=
  (measurable_fst.prodMk (measurable_pi_iff.2 fun i =>
    (measurable_of_countable (scaledSize P)).comp ((measurable_pi_apply i).comp measurable_snd))).prodMk
    (measurable_pi_iff.2 fun i => entryExtra_measurable.comp
      ((measurable_pi_apply i).comp (measurable_snd.comp measurable_fst)))

theorem entryCaller_measurable {p : ℕ} {D : S03.Disk p} (J : JoinedDisk p D) :
    Measurable (β := FanCaller (ST1.representative J.sample.1))
      (fun z : Seeds × EntryMode => entryCaller J z.1 z.2) := by
  let f : (FanCaller (ST1.representative J.sample.1) × FanCaller (ST1.representative J.sample.1)) ×
      (Bool × Bool) × (Fin J.interior.boundary.length → Bool) →
        FanCaller (ST1.representative J.sample.1) := fun q =>
    if q.2.1.1 then (if q.2.1.2 then q.1.1 else q.1.2) else
      { disk := J.interior
        poolKey := [2]
        originalRim := J.interior.boundary ++ [8 * (ST4.size J.index : ℕ)]
        eligible := J.interior.boundary.filter fun a =>
          if h : J.interior.boundary.idxOf a < J.interior.boundary.length then
            q.2.2 ⟨_,h⟩ else false
        sourceIndex := 0
        fresh := false
        positive := false }
  have h1 : Measurable (β := FanCaller (ST1.representative J.sample.1) ×
      FanCaller (ST1.representative J.sample.1)) fun z : Seeds × EntryMode =>
      (freshCaller (J.sample,z.1) J.interior true, freshCaller (J.sample,z.1) J.interior false) :=
    ((freshCaller_measurable J.sample J.interior true).comp measurable_fst).prodMk
      ((freshCaller_measurable J.sample J.interior false).comp measurable_fst)
  have h2 : Measurable fun z : Seeds × EntryMode => (z.2.1, z.2.2.1.1) :=
    (measurable_fst.comp measurable_snd).prodMk
      (measurable_fst.comp (measurable_fst.comp (measurable_snd.comp measurable_snd)))
  have h3 : Measurable fun z : Seeds × EntryMode => fun i : Fin J.interior.boundary.length =>
      decide (∃ j r, z.2.2.2.1 j = .inr r ∧ ⌊r * p⌋₊ = i.val) := by
    refine measurable_pi_iff.2 fun i => ?_
    refine measurable_to_bool ?_
    have hset : (fun z : Seeds × EntryMode => decide (∃ j r, z.2.2.2.1 j = .inr r ∧ ⌊r * p⌋₊ = i.val)) ⁻¹'
        {true} = ⋃ j, (fun z : Seeds × EntryMode => z.2.2.2.1 j) ⁻¹'
          (Sum.inr '' {r : ℝ | ⌊r * p⌋₊ = i.val}) := by
      ext z
      simp only [mem_preimage, mem_singleton_iff, decide_eq_true_eq, mem_iUnion, mem_image,
        mem_ofPred_eq]
      exact exists_congr fun j => exists_congr fun r => ⟨fun h => ⟨h.2,h.1.symm⟩,
        fun h => ⟨h.2.symm,h.1⟩⟩
    rw [hset]
    refine MeasurableSet.iUnion fun j => ?_
    have hm : Measurable fun z : Seeds × EntryMode => z.2.2.2.1 j :=
      (measurable_pi_apply j).comp (measurable_fst.comp (measurable_snd.comp
        (measurable_snd.comp measurable_snd)))
    have hs : MeasurableSet {r : ℝ | ⌊r * p⌋₊ = i.val} :=
      ((measurable_id.mul_const (p : ℝ)).nat_floor) (measurableSet_singleton _)
    exact hm (measurableSet_inr_image.2 hs)
  have h := (measurable_of_countable f).comp (h1.prodMk (h2.prodMk h3))
  convert h using 1
  funext z
  obtain ⟨u, m1, ⟨m2, m3⟩, lab, ord⟩ := z
  cases m1
  · simp only [Function.comp_apply, f, entryCaller, Bool.false_eq_true, ite_false]
    congr 1
    refine List.filter_congr fun a ha => ?_
    have hlt : J.interior.boundary.idxOf a < J.interior.boundary.length := List.idxOf_lt_length_iff.2 ha
    simp only [hlt, dite_true]
  · cases m2 <;> rfl

theorem labelSeed_measurable (p : ℕ) : Measurable (labelSeed p) := by
  refine measurable_fun_sum measurable_const ?_
  exact (((measurable_of_countable (fun n : ℕ => ((min n p : ℕ) : ℝ))).comp
    ((measurable_id.mul_const (p : ℝ)).nat_floor)).add_const _).div_const _

theorem entryTape_measurable {p : ℕ} {D : S03.Disk p} (J : JoinedDisk p D) :
    Measurable fun z : Seeds × EntryMode => entryTape J z.1 z.2 := by
  have hmode : Measurable fun z : Seeds × EntryMode => (z.2.1, z.2.2.1.2) :=
    (measurable_fst.comp measurable_snd).prodMk
      (measurable_snd.comp (measurable_fst.comp (measurable_snd.comp measurable_snd)))
  refine measurable_pi_iff.2 fun q => ?_
  unfold entryTape
  by_cases h1 : q = (0,[],physicalLoopKey (ST1.representative J.sample.1) J.anchor)
  · simp only [h1, ite_true]
    have h := (measurable_of_countable (fun b : Bool × Bool => if b.2 then (0:ℝ) else 3/4)).comp hmode
    exact h
  · simp only [h1, ite_false]
    by_cases h2 : q.1 = 2 ∧ q.2.1 = [2]
    · simp only [h2, and_true]
      refine Measurable.ite ?_ ?_ ((measurable_pi_apply q).comp measurable_fst)
      · exact (measurable_fst.comp measurable_snd) (measurableSet_singleton false)
      · exact (labelSeed_measurable p).comp ((measurable_pi_apply _).comp
          (measurable_fst.comp (measurable_snd.comp (measurable_snd.comp measurable_snd))))
    · simp only [h2, and_false, ite_false]
      exact (measurable_pi_apply q).comp measurable_fst

/-- The canonical continuation is a Borel function of disk, tape and mode. -/
theorem entryTree_measurable (P : ℝ) :
    Measurable fun z : (S08.Filling × Seeds) × EntryMode => entryTree P z.1.1 z.1.2 z.2 := by
  have hD : ∀ D : S08.Filling, Measurable fun z : Seeds × EntryMode => entryTree P D z.1 z.2 := by
    intro D
    unfold entryTree
    cases joinedDisk D.2 with
    | none => exact measurable_const
    | some J =>
      have htree : Measurable fun q : FanCaller (ST1.representative J.sample.1) × Seeds =>
          callerTree (J.sample,q.2) q.1 P (pairAreaUnit P) :=
        measurable_from_prod_countable_right fun c => callerTree_measurable J.sample c P _
      have ht := entryTape_measurable J
      have hc := (entryCaller_measurable J).comp (ht.prodMk measurable_snd)
      exact htree.comp (hc.prodMk ht)
  have h : Measurable fun q : S08.Filling × (Seeds × EntryMode) => entryTree P q.1 q.2.1 q.2.2 :=
    measurable_from_prod_countable_right hD
  exact h.comp ((measurable_fst.comp measurable_fst).prodMk
    ((measurable_snd.comp measurable_fst).prodMk measurable_snd))

#print axioms entryTree_measurable
end CriticalFK.P564
