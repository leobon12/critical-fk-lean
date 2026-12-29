import CriticalFK.P463Smp
import CriticalFK.P463Rgn
import CriticalFK.P106Clock
import CriticalFK.P106Side

/-! P463: the raw cuts and the quantum clock of a measurable family of good samples. -/
noncomputable section
open Set Filter Topology MeasureTheory MoT
open IGBlueprint hiding H
open scoped ENNReal NNReal Classical
namespace CriticalFK.P463
open CriticalFK.S05

variable {X : Type} [MeasurableSpace X]

theorem region_simply {d : MarkedD} {g : Geometry} (hd : P112.Marks d) (hg : P106.Gen g) {s : ℝ≥0} {U : Set ℂ}
    (hU : IsComp (complementAt d g s) U) :
    P112.Cht U (componentChart U) ∧ IsSimplyConnected U ∧ IsConnected U ∧ U ⊆ IGBlueprint.D := by
  have h0 : ‖P103.pathTo d hg.tame s 0‖ = 1 := by
    show ‖parentTrace d g (0 * _)‖ = 1
    rw [zero_mul]; exact P112.trace_zero hd hg.tame hg.full0
  have h1 : IsComp (IGBlueprint.D \ range (P103.pathTo d hg.tame s)) U := by rw [P103.range_pathTo]; exact hU
  exact ⟨P112.comp_chart _ h0 h1, P112.simply _ h0 h1, ⟨P112.comp_ne h1, P112.comp_conn h1⟩,
    (P112.comp_sub h1).trans sdiff_subset⟩

/-- A value defined on a measurable set, as an option. -/
theorem option_meas {Z : Type} [MeasurableSpace Z] {P : X → Prop} (hP : MeasurableSet {x | P x}) {f : X → Z}
    (hf : Measurable fun x : {x // P x} => f x) : Measurable fun x => if P x then some (f x) else none := by
  have hs : Measurable (some : Z → Option Z) := measurable_some
  have h := Measurable.dite (s := {x | P x}) (f := fun x => some (f x.1)) (g := fun _ => (none : Option Z))
    (hs.comp hf) measurable_const hP
  convert h using 2 with x
  by_cases h1 : P x <;> simp [h1]

/-- A measurable subset of a measurable subtype. -/
theorem sub_meas {P Q : X → Prop} (hP : MeasurableSet {x | P x}) (h : MeasurableSet {x : {x // P x} | Q x}) :
    MeasurableSet {x | P x ∧ Q x} := by
  have := (MeasurableEmbedding.subtype_coe hP).measurableSet_image.2 h
  convert this using 1
  ext x
  constructor
  · rintro ⟨h1, h2⟩; exact ⟨⟨x, h1⟩, h2, rfl⟩
  · rintro ⟨⟨y, h1⟩, h2, rfl⟩; exact ⟨h1, h2⟩

namespace Smp
variable (R : Smp X)

theorem rgnV : Rgn fun p : X × ℝ≥0 => R.V p.1 p.2 := by
  have h := fun p : X × ℝ≥0 => region_simply (R.marks p.1) (R.gen p.1) (R.V_comp p.1 p.2)
  exact ⟨fun p => R.V_open _ _, fun p => (h p).2.2.1, (R.comp measurable_fst).V_meas measurable_snd,
    fun p => (h p).1, fun p => (h p).2.1, fun p => (h p).2.2.2⟩

theorem rgnU (n : ℕ) : Rgn fun x : {x // R.Vd n x} => R.U n x := by
  have h := fun x : {x // R.Vd n x} => region_simply (R.marks x.1) (R.gen x.1) (R.U_comp x.2)
  exact ⟨fun x => R.U_open _ _, fun x => (h x).2.2.1, (R.U_meas n).comp measurable_subtype_coe,
    fun x => (h x).1, fun x => (h x).2.1, fun x => (h x).2.2.2⟩

/-- the chart, the disk and the perimeter of a cut -/
def F (n : ℕ) (x : X) : ℂ → ℂ := componentChart (R.U n x)
def dk (γ : ℝ) (n : ℕ) (x : X) : S04.DiskState := pulledDisk γ (R.D x).1.1 (R.F n x)
def L (γ : ℝ) (n : ℕ) (x : X) : ℝ := (((R.dk γ n x).2.2 : Measure ℂ) univ).toReal
def Pos (n : ℕ) (x : X) : Prop := isPositiveBirth (R.G x) (R.ct n x)

/-- the cut of a probe -/
def cutOf (γ : ℝ) (n : ℕ) (x : X) : PinchDisk S05.D :=
  { disk := (R.dk γ n x, primePreimage (R.F n x) (R.T x (R.ct n x))), time := R.ct n x,
    side := birthSide (R.D x) (R.G x) (rationalPoint n), positive := decide (R.Pos n x), perimeter := R.L γ n x,
    root := R.T x (R.ct n x), chart := R.F n x, boundary := (R.dk γ n x).2.2,
    prime := fun h => S04.boundaryLabel (R.dk γ n x).2.2 (primePreimage (R.F n x) (R.T x (R.ct n x)))
      ((if birthSide (R.D x) (R.G x) (rationalPoint n) then h else -h) / R.L γ n x) }

theorem raw_eq (γ : ℝ) (n : ℕ) (x : X) :
    rawCut γ (R.D x) (R.G x) n = if R.Vd n x then some (R.cutOf γ n x) else none := by
  unfold rawCut; exact if_congr Iff.rfl rfl rfl

theorem dk_meas (γ : ℝ) (n : ℕ) : Measurable fun x : {x // R.Vd n x} => R.dk γ n x :=
  (R.rgnU n).disk_meas γ (d := fun x : {x // R.Vd n x} => (R.D x).1.1) (R.fld_meas.comp measurable_subtype_coe)

theorem per_meas : Measurable fun d : S04.DiskState => ((d.2.2 : Measure ℂ) univ).toReal := by
  have h : Measurable fun d : S04.DiskState => (d.2.2 : Measure ℂ) := measurable_subtype_coe.comp (measurable_snd.comp measurable_snd)
  exact ((Measure.measurable_coe MeasurableSet.univ).comp h).ennreal_toReal

theorem L_meas (γ : ℝ) (n : ℕ) : Measurable fun x : {x // R.Vd n x} => R.L γ n x := per_meas.comp (R.dk_meas γ n)

theorem Pos_meas (n : ℕ) : MeasurableSet {x | R.Pos n x} := by
  have e : {x | R.Pos n x} = ⋃ m, ({x | P106.has m (R.G x)} ∩ {x | (P106.ends m (R.G x)).2 = R.ct n x}) := by
    ext x
    simp only [mem_ofPred_eq, mem_iUnion, mem_inter_iff]
    exact P106.positive_iff _ _
  rw [e]
  exact MeasurableSet.iUnion fun m => (R.mG (P106.has_meas m)).inter
    (measurableSet_eq_fun ((measurable_snd.comp (P106.ends_meas m)).comp R.mG) (R.ct_meas n))

/-- The number of positive cuts of size about `ε`. -/
def CN (γ : ℝ) (k : ℕ) (p : X × ℝ≥0) : ℝ :=
  ({n | (R.Vd n p.1 ∧ R.L γ n p.1 ∈ Ioc ((1 / 2 : ℝ) ^ k) (2 * (1 / 2 : ℝ) ^ k)) ∧ R.Pos n p.1 ∧
    R.ct n p.1 ∈ Ioc (0 : ℝ≥0) p.2}.ncard : ℝ)

theorem count_eq (γ : ℝ) (k : ℕ) (p : X × ℝ≥0) :
    positiveCount (rawCut γ (R.D p.1) (R.G p.1)) 0 p.2 ((1 / 2 : ℝ) ^ k) = R.CN γ k p := by
  unfold positiveCount CN
  congr 2
  ext n
  constructor
  · rintro ⟨c, hc, hp, hw⟩
    rw [raw_eq] at hc
    by_cases hv : R.Vd n p.1
    · rw [ite_eq_left hv] at hc
      obtain rfl := Option.some.inj hc
      exact ⟨⟨hv, hw.2⟩, of_decide_eq_true hp, hw.1⟩
    · rw [ite_eq_right hv] at hc; exact absurd hc (by simp)
  · rintro ⟨⟨hv, h1⟩, h2, h3⟩
    exact ⟨R.cutOf γ n p.1, by rw [raw_eq, ite_eq_left hv], decide_eq_true h2, h3, h1⟩

/-- the quantum clock -/
def Q (γ : ℝ) (x : X) (s : ℝ≥0) : ℝ := quantumClock γ (R.D x) (R.G x) s

theorem CN_meas (γ : ℝ) (k : ℕ) : Measurable (R.CN γ k) := by
  refine MoT.S08I.measurable_ncard fun n => ?_
  have hc : Measurable fun p : X × ℝ≥0 => R.ct n p.1 := (R.ct_meas n).comp measurable_fst
  have h1 : MeasurableSet {x | R.Vd n x ∧ R.L γ n x ∈ Ioc ((1 / 2 : ℝ) ^ k) (2 * (1 / 2 : ℝ) ^ k)} :=
    sub_meas (R.Vd_meas n) ((R.L_meas γ n) measurableSet_Ioc)
  have h2 : MeasurableSet {p : X × ℝ≥0 | R.ct n p.1 ∈ Ioc (0 : ℝ≥0) p.2} :=
    MeasurableSet.inter (s₁ := {p : X × ℝ≥0 | 0 < R.ct n p.1}) (s₂ := {p : X × ℝ≥0 | R.ct n p.1 ≤ p.2})
      (measurableSet_lt measurable_const hc) (measurableSet_le hc measurable_snd)
  exact (measurable_fst h1).inter ((measurable_fst (R.Pos_meas n)).inter h2)

theorem Q_meas (γ : ℝ) : Measurable fun p : X × ℝ≥0 => R.Q γ p.1 p.2 := by
  have e : (fun p : X × ℝ≥0 => R.Q γ p.1 p.2) = fun p => limUnder atTop fun k : ℕ => R.CN γ k p / countRate γ ((1 / 2 : ℝ) ^ k) := by
    funext p
    unfold Q quantumClock recoveredClock
    simp only [R.count_eq]
  rw [e]
  exact measurable_limUnder fun k => (R.CN_meas γ k).div_const _

end Smp
end CriticalFK.P463
