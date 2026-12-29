import CriticalFK.P1854Past
import IGBlueprint.Lib.N25_1PlaneMarkov

/-! P1854: **the numbers for the exploration.** One sample: scene S, tapes τ, turn t of the frame, second tapes τ' (they only choose the charts), spare
numbers w. A birth A with the number n gives its source and target numbers to n, turned by the label of its closing point in the chart of n. The
result `outB` is independent of (S,t,τ') and again a field of independent uniform numbers. -/
set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped ENNReal NNReal Classical
namespace CriticalFK.P1854

/-! ### Turned marks -/

theorem fract_law (c : ℝ) : unif.map (fun u => Int.fract (c + u)) = unif := by
  have h : unif = volume.restrict (Icc (0 : ℝ) 1) := Measure.restrict_congr_set Ico_ae_eq_Icc
  rw [show (unif.map fun u => Int.fract (c + u)) = (volume.restrict (Icc (0 : ℝ) 1)).map fun u => Int.fract (c + u) by rw [h]]
  exact IGBlueprint.Lib.N25_1.map_fract_add_Icc c

/-- The source at m 0 and the targets at m 0 + m (j+1), all turned by r. -/
def twist (r : ℝ) (m : Mark) : Mark := fun i => if i = 0 then Int.fract (r + m 0) else Int.fract (r + m 0 + m i)
theorem twist_meas : Measurable (Function.uncurry twist) := by
  refine measurable_pi_iff.2 fun i => ?_
  by_cases h : i = 0
  · simp only [Function.uncurry_def, twist, h, ite_true]
    exact measurable_fract.comp (by fun_prop)
  · simp only [Function.uncurry_def, twist, h, ite_false]
    exact measurable_fract.comp (by fun_prop)

theorem shift_law (c : ℝ) : markLaw.map (fun (m : Mark) i => Int.fract (c + m i)) = markLaw := by
  unfold markLaw
  rw [Measure.infinitePi_map_pi (f := fun _ u => Int.fract (c + u)) _ fun i => measurable_fract.comp (by fun_prop)]
  simp only [fract_law]

theorem twist_law (r : ℝ) : markLaw.map (twist r) = markLaw := by
  obtain ⟨I, hI⟩ : ∃ I : Set ℕ, ∀ i, i ∈ I ↔ i = 0 := ⟨{0}, fun _ => Iff.rfl⟩
  let mg : Mark × Mark → Mark := fun p i => if i ∈ I then p.1 i else p.2 i
  have hmg : Measurable mg := by
    refine measurable_pi_iff.2 fun i => ?_
    by_cases h : i ∈ I
    · simp only [mg, h, ite_true]; fun_prop
    · simp only [mg, h, ite_false]; fun_prop
  have pmg : MeasurePreserving mg (markLaw.prod markLaw) markLaw := ⟨hmg, Relabel.merge_law unif I⟩
  have h1 : Measurable fun (m : Mark) (i : ℕ) => Int.fract (r + m i) := measurable_pi_iff.2 fun i => measurable_fract.comp (by fun_prop)
  have p1 : MeasurePreserving (fun (m : Mark) (i : ℕ) => Int.fract (r + m i)) markLaw markLaw := ⟨h1, shift_law r⟩
  have h2 : Measurable (Function.uncurry fun (m : Mark) (m' : Mark) (i : ℕ) => Int.fract (r + m 0 + m' i)) :=
    measurable_pi_iff.2 fun i => measurable_fract.comp (by fun_prop)
  have p2 := p1.skew_product (g := fun (m m' : Mark) (i : ℕ) => Int.fract (r + m 0 + m' i)) h2 (Eventually.of_forall fun m => shift_law (r + m 0))
  have e : twist r ∘ mg = mg ∘ fun p : Mark × Mark => (fun i => Int.fract (r + p.1 i),fun i => Int.fract (r + p.1 0 + p.2 i)) := by
    funext p i
    by_cases h : i = 0
    · subst h; simp [mg, twist, hI]
    · simp [mg, twist, hI, h]
  have ht : Measurable (twist r) := twist_meas.comp measurable_prodMk_left
  conv_lhs => rw [← pmg.map_eq]
  rw [Measure.map_map ht hmg, e, ← Measure.map_map hmg p2.measurable, p2.map_eq, pmg.map_eq]

/-! ### The sample and its rearrangement -/

/-- (((scene, tapes), turn), tapes for the charts), spare numbers. -/
abbrev Big := (((Scene × Tapes) × ℝ) × Tapes) × Numbers
def bigLaw (Λ : Measure Scene) : Measure Big := (((Λ.prod tapesLaw).prod unif).prod tapesLaw).prod numbersLaw
/-- What does not see the marks: scene, turn, second tapes; and the spare variables. -/
abbrev Rest := ((Scene × ℝ) × Tapes) × (Bool → Spares)
instance : MeasurableSpace ((Scene × ℝ) × Tapes) := Prod.instMeasurableSpace
instance : MeasurableSpace (((Scene × ℝ) × Tapes) × Numbers) := Prod.instMeasurableSpace
instance : MeasurableSpace Rest := Prod.instMeasurableSpace
instance : MeasurableSpace (Rest × (Adr ⊕ ℕ → Mark)) := Prod.instMeasurableSpace
def restLaw (Λ : Measure Scene) : Measure Rest := ((Λ.prod unif).prod tapesLaw).prod (Measure.pi fun _ : Bool => sparesLaw)

section
variable {X Y Z : Type} [MeasurableSpace X] [MeasurableSpace Y] [MeasurableSpace Z] (μ : Measure X) (ν : Measure Y) (ρ : Measure Z)
  [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] [IsProbabilityMeasure ρ]
/-- (x,y),z ↦ (x,z),y. -/
theorem swap_right : MeasurePreserving (fun p : (X × Y) × Z => ((p.1.1,p.2),p.1.2)) ((μ.prod ν).prod ρ) ((μ.prod ρ).prod ν) := by
  have h1 := measurePreserving_prodAssoc μ ν ρ
  have h2 := (MeasurePreserving.id μ).prod (Measure.measurePreserving_swap (μ := ν) (ν := ρ))
  have h3 := (measurePreserving_prodAssoc μ ρ ν).symm
  exact h3.comp (h2.comp h1)

/-- Six independent variables in another order. -/
theorem rearrange {X E K U T N : Type} [MeasurableSpace X] [MeasurableSpace E] [MeasurableSpace K] [MeasurableSpace U] [MeasurableSpace T] [MeasurableSpace N]
    (Λ : Measure X) (P : Measure E) (M : Measure K) (u : Measure U) (t : Measure T) (n : Measure N) [IsProbabilityMeasure Λ] [IsProbabilityMeasure P]
    [IsProbabilityMeasure M] [IsProbabilityMeasure u] [IsProbabilityMeasure t] [IsProbabilityMeasure n] :
    MeasurePreserving (fun p : (((X × (E × K)) × U) × T) × N => ((((p.1.1.1.1,p.1.1.2),p.1.2),p.1.1.1.2.1),(p.1.1.1.2.2,p.2)))
      ((((Λ.prod (P.prod M)).prod u).prod t).prod n) ((((Λ.prod u).prod t).prod P).prod (M.prod n)) := by
  have h1 := (measurePreserving_prodAssoc Λ P M).symm
  have h2 := (swap_right (Λ.prod P) M u).comp (h1.prod (MeasurePreserving.id u))
  have h3 := (swap_right ((Λ.prod P).prod u) M t).comp (h2.prod (MeasurePreserving.id t))
  have h4 := (measurePreserving_prodAssoc (((Λ.prod P).prod u).prod t) M n).comp (h3.prod (MeasurePreserving.id n))
  have h5 := (swap_right (Λ.prod u) P t).comp ((swap_right Λ P u).prod (MeasurePreserving.id t))
  exact (h5.prod (MeasurePreserving.id _)).comp h4

theorem rearrange_by {X E K U T N T₀ K₀ : Type} [MeasurableSpace X] [MeasurableSpace E] [MeasurableSpace K] [MeasurableSpace U] [MeasurableSpace T]
    [MeasurableSpace N] [MeasurableSpace T₀] [MeasurableSpace K₀] (Λ : Measure X) {P : Measure E} {M : Measure K} (u : Measure U) (t : Measure T)
    {n : Measure N} [IsProbabilityMeasure Λ] [IsProbabilityMeasure P] [IsProbabilityMeasure M] [IsProbabilityMeasure u] [IsProbabilityMeasure t]
    [IsProbabilityMeasure n] {t₀ : Measure T₀} [IsProbabilityMeasure t₀] {k : Measure K₀} [IsProbabilityMeasure k] {f : T₀ → E × K} (hf : MeasurePreserving f t₀ (P.prod M))
    {g : K × N → K₀} (hg : MeasurePreserving g (M.prod n) k) :
    MeasurePreserving (fun p : (((X × T₀) × U) × T) × N => ((((p.1.1.1.1,p.1.1.2),p.1.2),(f p.1.1.1.2).1),g ((f p.1.1.1.2).2,p.2)))
      ((((Λ.prod t₀).prod u).prod t).prod n) ((((Λ.prod u).prod t).prod P).prod k) :=
  ((MeasurePreserving.id (((Λ.prod u).prod t).prod P)).prod hg).comp ((rearrange Λ P M u t n).comp
    ((((MeasurePreserving.id Λ).prod hf).prod (MeasurePreserving.id u)).prod (MeasurePreserving.id t) |>.prod (MeasurePreserving.id n)))
end

def sorted (p : Big) : Rest × (Adr ⊕ ℕ → Mark) :=
  ((((p.1.1.1.1,p.1.1.2),p.1.2),sparesOf p.1.1.1.2),both (marksOf p.1.1.1.2,p.2))

theorem sorted_law (Λ : Measure Scene) [IsProbabilityMeasure Λ] : MeasurePreserving sorted (bigLaw Λ) ((restLaw Λ).prod (Relabel.marks markLaw)) := by
  have h0 : MeasurePreserving (fun τ => (sparesOf τ,marksOf τ)) tapesLaw
      ((Measure.pi fun _ : Bool => sparesLaw).prod (Measure.infinitePi fun _ : Adr => markLaw)) := ⟨sparesOf_meas.prodMk marksOf_meas, tapes_split⟩
  exact rearrange_by Λ unif tapesLaw h0 ⟨both_meas, both_law⟩

/-! ### The numbers of the callers -/

def numberOf (x : Rest) (z : Adr ⊕ ℕ → Mark) (A : Adr) : Option ℕ := number x.1.1.1 (glue x.2 z) A
def turnOf (x : Rest) (z : Adr ⊕ ℕ → Mark) (A : Adr) : ℝ := touchLabel x.1.1.1 (glue x.2 z) (x.1.1.1.turn x.1.1.2) x.1.2 A
/-- **Source and target numbers of all callers.** -/
def outB (p : Big) : Numbers :=
  Relabel.out twist (numberOf (sorted p).1) (turnOf (sorted p).1) univ (sorted p).2

theorem glue_sorted (p : Big) : glue (sorted p).1.2 (sorted p).2 = p.1.1.1.2 := rfl

/-- A birth gives its marks to its number. -/
theorem outB_birth {p : Big} (h1 : ∀ A B n, number p.1.1.1.1 p.1.1.1.2 A = some n → number p.1.1.1.1 p.1.1.1.2 B = some n → A = B) {A : Adr} {n : ℕ}
    (h : number p.1.1.1.1 p.1.1.1.2 A = some n) :
    outB p n = twist (touchLabel p.1.1.1.1 p.1.1.1.2 (p.1.1.1.1.turn p.1.1.2) p.1.2 A) ((p.1.1.1.2 A.1).1 A.2) :=
  Relabel.out_hit (g := twist) (θ := turnOf (sorted p).1) (c := numberOf (sorted p).1) (z := (sorted p).2) h1 (mem_univ A) h

/-! ### Back to the sample -/

def unsorted (w : Rest × (Adr ⊕ ℕ → Mark)) : Big := ((((w.1.1.1.1,glue w.1.2 w.2),w.1.1.1.2),w.1.1.2),fun n => w.2 (.inr n))
theorem unsorted_meas : Measurable unsorted :=
  ((((measurable_fst.fst.fst.fst).prodMk (glue_meas.comp (measurable_fst.snd.prodMk measurable_snd))).prodMk measurable_fst.fst.fst.snd).prodMk
    measurable_fst.fst.snd).prodMk (measurable_pi_iff.2 fun n => (measurable_pi_apply (Sum.inr n)).comp measurable_snd)
theorem unsorted_law (Λ : Measure Scene) [IsProbabilityMeasure Λ] :
    MeasurePreserving unsorted ((restLaw Λ).prod (Relabel.marks markLaw)) (bigLaw Λ) := by
  have h := sorted_law Λ
  refine ⟨unsorted_meas, ?_⟩
  rw [← h.map_eq, Measure.map_map unsorted_meas h.measurable]
  exact Measure.map_id

end CriticalFK.P1854
