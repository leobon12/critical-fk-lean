import CriticalFK.P1841Thin

/-! P1841: `P1830.Gap8`. The mean of a test over the limit history is a Borel function of the label. -/
noncomputable section
open Set MeasureTheory ProbabilityTheory Filter Topology IGBlueprint
open scoped ENNReal NNReal Classical
namespace CriticalFK.P1841
open I01 P704 P1830

section
variable {X : Type} [MeasurableSpace X]

theorem state_area_measurable : Measurable fun v : Label => (v.1.1.1.2 : ST1.AreaMeasure) :=
  (show Measurable (fun s : ST2.State => s.2) from continuous_snd.measurable).comp measurable_fst.fst.fst

/-- The area restricted to a side of a loop. -/
theorem restricted_measurable {V : X → Label} {l : X → ST3.Loop} {s : X → Bool} (hV : Measurable V) (hl : Measurable l) (hs : Measurable s) :
    Measurable fun x => ((V x).1.1.1.2 : ProbabilityMeasure ST1.Sphere).toFiniteMeasure.restrict (S08.sideDomain (l x) (s x)) := by
  let κ : Kernel X ST3.Sphere := ⟨fun x => ((V x).1.1.1.2 : Measure ST3.Sphere),
    P48.measurable_probability_coe.comp (state_area_measurable.comp hV)⟩
  have : IsMarkovKernel κ := ⟨fun x => inferInstanceAs (IsProbabilityMeasure ((V x).1.1.1.2 : Measure ST3.Sphere))⟩
  refine Measurable.subtype_mk (Measure.measurable_of_measurable_coe _ fun B hB => ?_)
  have h := Kernel.measurable_kernel_prodMk_left (κ := κ)
    (t := {y : X × ST3.Sphere | y.2 ∈ B ∧ y.2 ∈ S08.sideDomain (l y.1) (s y.1)})
    ((measurable_snd hB).inter (P170.measurableSet_side.preimage
      (((hl.comp measurable_fst).prodMk (hs.comp measurable_fst)).prodMk measurable_snd)))
  convert h using 2 with x
  exact Measure.restrict_apply hB

theorem limitHistory_measurable {V : X → Label} {l : X → ST3.Loop} {s : X → Bool} {σ : X → ℕ → Bool} {p : X → Pool}
    (hV : Measurable V) (hl : Measurable l) (hs : Measurable s) (hσ : Measurable σ) (hp : Measurable p) :
    Measurable fun x => limitHistory (V x) (l x) (s x) (σ x) (p x) := by
  have hΓ : Measurable fun x => (V x).1.1.2 := hV.fst.fst.snd
  have ht (b : Bool) : Measurable fun x => thin (V x).1.1.2 (σ x) b := (thin_measurable b).comp (hΓ.prodMk hσ)
  have hh : Measurable fun x => Real.exp (2 * (V x).1.2) := Real.measurable_exp.comp (measurable_const.mul hV.fst.snd)
  exact (((state_area_measurable.comp hV).prodMk (restricted_measurable hV hl hs)).prodMk
    (hl.prodMk ((ht true).prodMk (ht false)))).prodMk (hh.prodMk hp)

end

/-- A sum of nonnegative Borel functions; a divergent sum is 0. -/
theorem tsum_measurable {X : Type} [MeasurableSpace X] {f : ℕ → X → ℝ} (h : ∀ n, Measurable (f n)) (h0 : ∀ n x, 0 ≤ f n x) :
    Measurable fun x => ∑' n, f n x := by
  have e : (fun x => ∑' n, f n x) = fun x => (∑' n, ENNReal.ofReal (f n x)).toReal := by
    funext x
    rw [ENNReal.tsum_toReal_eq fun _ => ENNReal.ofReal_ne_top]
    exact tsum_congr fun n => (ENNReal.toReal_ofReal (h0 n x)).symm
  rw [e]
  exact (Measurable.tsum fun n => (h n).ennreal_ofReal).ennreal_toReal

theorem limitTerm_measurable {G : P1831.History → ℝ} (hG : P1831.IsTest G) {q : Label × ST3.Loop → ℝ} (hq : Measurable q)
    {c : Label × ST3.Loop → Bool} (hc : Measurable c) (m : Kernel (Label × ST3.Loop) ST1.Sphere) [IsMarkovKernel m] (n : ℕ) :
    Measurable fun v => limitTerm G q c m v n := by
  have := coins_probability
  have hL : Measurable fun v : Label => (v,P493.enumLoop v.1.1.2 n) :=
    measurable_id.prodMk ((P493.measurable_enumLoop n).comp measurable_fst.fst.snd)
  have hG' : Measurable G := by
    have := P1832.history_borel
    exact hG.1.measurable
  let Y := Label × ((ℕ → Bool) × Pool)
  have hY : Measurable fun y : Y => (y.1,P493.enumLoop y.1.1.1.2 n) := hL.comp measurable_fst
  let κ : Kernel Y ST1.Sphere := m.comap _ hY
  have h1 : Measurable fun z : Y × ST1.Sphere =>
      G (limitHistory z.1.1 (P493.enumLoop z.1.1.1.1.2 n) (c (z.1.1,P493.enumLoop z.1.1.1.1.2 n)) z.1.2.1 z.1.2.2,z.2) :=
    hG'.comp ((limitHistory_measurable measurable_fst.fst (hY.comp measurable_fst).snd (hc.comp (hY.comp measurable_fst))
      measurable_fst.snd.fst measurable_fst.snd.snd).prodMk measurable_snd)
  have h2 := h1.stronglyMeasurable.integral_kernel_prod_right' (κ := κ)
  have h3 := h2.integral_prod_right' (ν := coins.prod poolLaw)
  refine Measurable.ite ?_ ((hq.comp hL).mul h3.measurable) measurable_const
  exact measurable_fst.fst.snd (P493.measurableSet_enum_present n)

theorem limitTerm_nonneg {G : P1831.History → ℝ} (hG : P1831.IsTest G) {q : Label × ST3.Loop → ℝ} (hq : ∀ p, 0 ≤ q p)
    (c : Label × ST3.Loop → Bool) (m : Kernel (Label × ST3.Loop) ST1.Sphere) (v : Label) (n : ℕ) : 0 ≤ limitTerm G q c m v n := by
  unfold limitTerm
  split_ifs
  · exact mul_nonneg (hq _) (integral_nonneg fun _ => integral_nonneg fun _ => (hG.2 _).1)
  · exact le_rfl

/-- **`P1830.Gap8`**: `limitSampler` is a Borel function of the label. -/
theorem Gap8_of : CriticalFK.P1830.Gap8 := fun _ c m hq hq0 hc _ _ hG =>
  tsum_measurable (fun n => limitTerm_measurable hG hq hc m n) fun n v => limitTerm_nonneg hG hq0 c m v n

end CriticalFK.P1841

#print axioms CriticalFK.P1841.Gap8_of
