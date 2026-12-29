import CriticalFK.P1244Fair
import CriticalFK.P1240Final
import CriticalFK.P1243Pass

/-! P1855: **directions of loops in disjoint sets of loops** are fair and independent. First the disks (`disk_fair`): given the unsigned tree, the
probability that all k loops in A ∪ B have the pole on the left (in A) and on the right (in B) is 2⁻ᵏ. From `P203.DiskSignFactorization`. -/
noncomputable section
open Set MeasureTheory ProbabilityTheory Filter Topology IGBlueprint
open scoped ENNReal NNReal Classical
namespace CriticalFK.P1855.Fair
open S10 P38 P203 P1084 P1166 P1243 P1244

/-- Slots with a loop in A. -/
def hitsT (A : Set ST3.Loop) (T : UnsignedTree) : Set ℕ := {n | T n ∈ some '' A}
def hits (A : Set ST3.Loop) (S : WallSystem) : Set ℕ := hitsT A (unsignedTree S)

theorem mem_hits {A : Set ST3.Loop} {S : WallSystem} {n : ℕ} : n ∈ hits A S ↔ ∃ W, S n = some W ∧ W.loop ∈ A := by
  change (S n).map S10.Wall.loop ∈ some '' A ↔ _
  constructor
  · rintro ⟨L, hL, e⟩
    obtain ⟨W, hW, rfl⟩ := Option.map_eq_some_iff.1 e.symm
    exact ⟨W, hW, hL⟩
  · rintro ⟨W, hW, hL⟩
    exact ⟨_, hL, by rw [hW]; rfl⟩

/-- Loops in A have the pole on the left, loops in B on the right: in the code of the disks. -/
def ObeysT (A B : Set ST3.Loop) (S : WallSystem) : Prop :=
  ∀ n, (n ∈ hits A S → slotSign S n = true) ∧ (n ∈ hits B S → slotSign S n = false)

theorem hitsT_measurable {A : Set ST3.Loop} (hA : MeasurableSet A) (n : ℕ) : MeasurableSet {T : UnsignedTree | n ∈ hitsT A T} :=
  measurable_pi_apply (X := fun _ : ℕ => Option ST3.Loop) n (MeasurableSpace.measurableSet_generateFrom (Or.inr ⟨A, hA, rfl⟩))

theorem hits_measurable {A : Set ST3.Loop} (hA : MeasurableSet A) (n : ℕ) : MeasurableSet {S : WallSystem | n ∈ hits A S} :=
  measurable_unsignedTree (hitsT_measurable hA n)

theorem obeysT_measurable {A B : Set ST3.Loop} (hA : MeasurableSet A) (hB : MeasurableSet B) : MeasurableSet {S | ObeysT A B S} := by
  have e : {S | ObeysT A B S} = ⋂ n, {S | (n ∈ hits A S → slotSign S n = true) ∧ (n ∈ hits B S → slotSign S n = false)} := by ext S; simp [ObeysT]
  rw [e]
  refine MeasurableSet.iInter fun n => ?_
  exact ((hits_measurable hA n).imp (P1240.measurable_slotSign n (measurableSet_singleton true))).inter
    ((hits_measurable hB n).imp (P1240.measurable_slotSign n (measurableSet_singleton false)))

/-- One pattern: which slots are hit, and which of them by A. -/
abbrev Pattern (k : ℕ) := {I : Finset ℕ // I.card = k} × (Fin k → Bool)
def slot {k : ℕ} (x : Pattern k) : Fin k → ℕ := x.1.1.orderEmbOfFin x.1.2
def patternSet (A B : Set ST3.Loop) {k : ℕ} (x : Pattern k) : Set UnsignedTree :=
  {T | (∀ n, n ∈ hitsT (A ∪ B) T ↔ n ∈ x.1.1) ∧ ∀ j, slot x j ∈ hitsT A T ↔ x.2 j = true}

theorem slot_mem {k : ℕ} (x : Pattern k) (j : Fin k) : slot x j ∈ x.1.1 := Finset.orderEmbOfFin_mem _ _ _
theorem slot_onto {k : ℕ} (x : Pattern k) {n : ℕ} (hn : n ∈ x.1.1) : ∃ j, slot x j = n := by
  have h := Finset.range_orderEmbOfFin x.1.1 x.1.2
  have : n ∈ range (x.1.1.orderEmbOfFin x.1.2) := by rw [h]; exact hn
  exact this

theorem patternSet_measurable {A B : Set ST3.Loop} (hA : MeasurableSet A) (hB : MeasurableSet B) {k : ℕ} (x : Pattern k) :
    MeasurableSet (patternSet A B x) := by
  have e : patternSet A B x = (⋂ n, {T | n ∈ hitsT (A ∪ B) T ↔ n ∈ x.1.1}) ∩ ⋂ j, {T | slot x j ∈ hitsT A T ↔ x.2 j = true} := by
    ext T; simp [patternSet]
  rw [e]
  exact (MeasurableSet.iInter fun n => (hitsT_measurable (hA.union hB) n).iff (MeasurableSet.const (n ∈ x.1.1))).inter
    (MeasurableSet.iInter fun j : Fin k => (hitsT_measurable hA (slot x j)).iff (MeasurableSet.const (x.2 j = true)))

theorem pattern_unique {A B : Set ST3.Loop} {k : ℕ} {x y : Pattern k} {T : UnsignedTree} (hx : T ∈ patternSet A B x) (hy : T ∈ patternSet A B y) :
    x = y := by
  have h1 : x.1 = y.1 := Subtype.ext (Finset.ext fun n => (hx.1 n).symm.trans (hy.1 n))
  obtain ⟨I, ε⟩ := x
  obtain ⟨I', δ⟩ := y
  obtain rfl : I = I' := h1
  refine Prod.ext rfl (funext fun j => Bool.eq_iff_iff.2 ((hx.2 j).symm.trans (hy.2 j)))

theorem pattern_exists {A B : Set ST3.Loop} {k : ℕ} {T : UnsignedTree} (h : (hitsT (A ∪ B) T).encard = k) : ∃ x : Pattern k, T ∈ patternSet A B x := by
  have hf : (hitsT (A ∪ B) T).Finite := finite_of_encard_eq_coe h
  have hc : hf.toFinset.card = k := by
    rw [hf.encard_eq_coe_toFinset_card] at h
    exact_mod_cast h
  exact ⟨(⟨hf.toFinset, hc⟩, fun j => decide ((hf.toFinset.orderEmbOfFin hc j) ∈ hitsT A T)), fun n => by simp, fun j => by simp [slot]⟩

theorem pattern_card {A B : Set ST3.Loop} {k : ℕ} {x : Pattern k} {T : UnsignedTree} (h : T ∈ patternSet A B x) : (hitsT (A ∪ B) T).encard = k := by
  have : hitsT (A ∪ B) T = (x.1.1 : Set ℕ) := ext fun n => h.1 n
  rw [this, encard_coe_eq_coe_finsetCard, x.1.2]

theorem hitsT_mono {A B : Set ST3.Loop} (h : A ⊆ B) (T : UnsignedTree) : hitsT A T ⊆ hitsT B T := fun _ hn => image_mono h hn

theorem pattern_obeys {A B : Set ST3.Loop} (hd : Disjoint A B) {k : ℕ} {x : Pattern k} {S : WallSystem} (h : unsignedTree S ∈ patternSet A B x) :
    ObeysT A B S ↔ ∀ j, slotSign S (slot x j) = x.2 j := by
  constructor
  · intro ho j
    by_cases hj : x.2 j = true
    · rw [hj]; exact (ho _).1 ((h.2 j).2 hj)
    · have h1 : slot x j ∉ hitsT A (unsignedTree S) := fun h' => hj ((h.2 j).1 h')
      have h2 : slot x j ∈ hitsT B (unsignedTree S) := by
        obtain ⟨L, hL, e⟩ := (h.1 _).2 (slot_mem x j)
        exact hL.elim (fun h3 => (h1 ⟨L, h3, e⟩).elim) fun h3 => ⟨L, h3, e⟩
      rw [Bool.eq_false_iff.2 hj]
      exact (ho _).2 h2
  · intro ho n
    constructor
    · intro hn
      obtain ⟨j, rfl⟩ := slot_onto x ((h.1 n).1 (hitsT_mono subset_union_left _ hn))
      rw [ho j]; exact (h.2 j).1 hn
    · intro hn
      obtain ⟨j, rfl⟩ := slot_onto x ((h.1 n).1 (hitsT_mono subset_union_right _ hn))
      rw [ho j]
      refine Bool.eq_false_iff.2 fun hj => ?_
      obtain ⟨L, hL, e⟩ := (h.2 j).2 hj
      obtain ⟨L', hL', e'⟩ := hn
      obtain rfl : L = L' := Option.some.inj (e.trans e'.symm)
      exact disjoint_left.1 hd hL hL'

/-- **One disk.** -/
theorem gff_fair (hF : S43.U6_1a) (hd : DiskSignFactorization) {U : Window} (hU : S43.BoundedDisk U) (c : ℝ) {A B : Set ST3.Loop} (hA : MeasurableSet A)
    (hB : MeasurableSet B) (hAB : Disjoint A B) {X : Set UnsignedTree} (hX : MeasurableSet X) (k : ℕ) :
    gffLaw U (fun _ => c) {h | signedDiskSystem U c h ∈ {S | (unsignedTree S ∈ X ∧ (hits (A ∪ B) S).encard = k) ∧ ObeysT A B S}} =
      (1 / 2 : ℝ≥0∞) ^ k * gffLaw U (fun _ => c) {h | signedDiskSystem U c h ∈ {S | unsignedTree S ∈ X ∧ (hits (A ∪ B) S).encard = k}} := by
  have hm := measurable_system (U := U) c hF hU
  let E : Pattern k → Set (Fld U) := fun x => {h | unsignedTree (signedDiskSystem U c h) ∈ X ∩ patternSet A B x}
  let E' : Pattern k → Set (Fld U) := fun x => {h | unsignedTree (signedDiskSystem U c h) ∈ X ∩ patternSet A B x ∧
    ∀ j, slotSign (signedDiskSystem U c h) (slot x j) = x.2 j}
  have mE (x) : MeasurableSet (E x) := (measurable_unsignedTree.comp hm) (hX.inter (patternSet_measurable hA hB x))
  have mE' (x) : MeasurableSet (E' x) := by
    refine (mE x).inter ?_
    have e : {h : Fld U | ∀ j, slotSign (signedDiskSystem U c h) (slot x j) = x.2 j} = ⋂ j, {h | slotSign (signedDiskSystem U c h) (slot x j) = x.2 j} := by ext; simp
    change MeasurableSet {h : Fld U | ∀ j, slotSign (signedDiskSystem U c h) (slot x j) = x.2 j}
    rw [e]
    exact MeasurableSet.iInter fun j => ((P1240.measurable_slotSign (slot x j)).comp hm) (measurableSet_singleton (x.2 j))
  have dE : Pairwise fun x y => Disjoint (E x) (E y) := fun x y hxy => disjoint_left.2 fun h h1 h2 => hxy (pattern_unique h1.2 h2.2)
  have dE' : Pairwise fun x y => Disjoint (E' x) (E' y) := fun x y hxy => disjoint_left.2 fun h h1 h2 => hxy (pattern_unique h1.1.2 h2.1.2)
  have u1 : {h | signedDiskSystem U c h ∈ {S | unsignedTree S ∈ X ∧ (hits (A ∪ B) S).encard = k}} = ⋃ x, E x := by
    ext h
    simp only [mem_iUnion]
    exact ⟨fun ⟨h1, h2⟩ => (pattern_exists h2).imp fun x hx => ⟨h1, hx⟩, fun ⟨x, h1, h2⟩ => ⟨h1, pattern_card h2⟩⟩
  have u2 : {h | signedDiskSystem U c h ∈ {S | (unsignedTree S ∈ X ∧ (hits (A ∪ B) S).encard = k) ∧ ObeysT A B S}} = ⋃ x, E' x := by
    ext h
    simp only [mem_iUnion]
    exact ⟨fun ⟨⟨h1, h2⟩, h3⟩ => (pattern_exists h2).imp fun x hx => ⟨⟨h1, hx⟩, (pattern_obeys hAB hx).1 h3⟩,
      fun ⟨x, ⟨h1, h2⟩, h3⟩ => ⟨⟨h1, pattern_card h2⟩, (pattern_obeys hAB h2).2 h3⟩⟩
  rw [u1, u2, measure_iUnion dE mE, measure_iUnion dE' mE', ← ENNReal.tsum_mul_left]
  refine tsum_congr fun x => hd U hU c k (slot x) (x.1.1.orderEmbOfFin x.1.2).injective _ (hX.inter (patternSet_measurable hA hB x)) (fun h hh j => ?_) x.2
  obtain ⟨W, hW, -⟩ := mem_hits.1 ((hh.2.1 _).2 (slot_mem x j) : slot x j ∈ hits (A ∪ B) (signedDiskSystem U c h))
  rw [hW]; rfl

theorem encard_measurable {A : Set ST3.Loop} (hA : MeasurableSet A) (k : ℕ) : MeasurableSet {S : WallSystem | (hits A S).encard = k} := by
  have e : {S : WallSystem | (hits A S).encard = k} = ⋃ I : {I : Finset ℕ // I.card = k}, ⋂ n, {S | n ∈ hits A S ↔ n ∈ I.1} := by
    ext S
    simp only [mem_ofPred_eq, mem_iUnion, mem_iInter]
    constructor
    · intro h
      have hf : (hits A S).Finite := finite_of_encard_eq_coe h
      refine ⟨⟨hf.toFinset, ?_⟩, fun n => by simp⟩
      rw [hf.encard_eq_coe_toFinset_card] at h
      exact_mod_cast h
    · rintro ⟨I, h⟩
      have : hits A S = (I.1 : Set ℕ) := ext h
      rw [this, encard_coe_eq_coe_finsetCard, I.2]
  rw [e]
  exact MeasurableSet.iUnion fun I => MeasurableSet.iInter fun n => (hits_measurable hA n).iff (MeasurableSet.const _)

/-- **The disks with both phases.** -/
theorem disk_fair (hF : S43.U6_1a) (hd : DiskSignFactorization) (p : Bool) (R : ℕ) {A B : Set ST3.Loop} (hA : MeasurableSet A) (hB : MeasurableSet B)
    (hAB : Disjoint A B) {X : Set UnsignedTree} (hX : MeasurableSet X) (k : ℕ) :
    mixedDiskSamples p R {x | x.2 ∈ {S | (unsignedTree S ∈ X ∧ (hits (A ∪ B) S).encard = k) ∧ ObeysT A B S}} =
      (1 / 2 : ℝ≥0∞) ^ k * mixedDiskSamples p R {x | x.2 ∈ {S | unsignedTree S ∈ X ∧ (hits (A ∪ B) S).encard = k}} := by
  have m0 : MeasurableSet {S | unsignedTree S ∈ X ∧ (hits (A ∪ B) S).encard = k} := (measurable_unsignedTree hX).inter (encard_measurable (hA.union hB) k)
  have m1 : MeasurableSet {S | (unsignedTree S ∈ X ∧ (hits (A ∪ B) S).encard = k) ∧ ObeysT A B S} := m0.inter (obeysT_measurable hA hB)
  rw [mixed_apply hF p R m1, mixed_apply hF p R m0,
    gff_fair hF hd (fieldBall_boundedDisk R) _ hA hB hAB hX, gff_fair hF hd (fieldBall_boundedDisk R) _ hA hB hAB hX]
  ring

end CriticalFK.P1855.Fair
