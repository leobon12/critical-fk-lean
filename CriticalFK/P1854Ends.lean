import CriticalFK.P1854Big
import CriticalFK.P348Seeds
import CriticalFK.P495SideRoot

/-! P1854: laws of the ends and of the root point, for one base. Uniform numbers become points of the rim by `boundaryLabel`. -/
set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped ENNReal NNReal Classical
namespace CriticalFK.P1854
open S04 (boundaryLabel boundaryCircle)
open P1853 (GoodRim)

theorem unif_open : unif = volume.restrict (Ioo (0 : ℝ) 1) := (Measure.restrict_congr_set Ioo_ae_eq_Ico).symm

theorem seed_label {ν : Measure ℂ} (h : GoodRim ν) {a : ℂ} (ha : a ∈ boundaryCircle) : unif.map (boundaryLabel ν a) = S11.seedLaw 0 ν := by
  obtain ⟨l, hl, h⟩ := h
  rw [unif_open, P91.map_label hl h ha]
  unfold S11.seedLaw S11.lengthSampling S04.lengthProbability
  rw [ite_eq_left]
  rw [h.2.1]
  exact ⟨ENNReal.ofReal_pos.2 hl, ENNReal.ofReal_lt_top⟩

theorem label_meas {ν : Measure ℂ} (h : GoodRim ν) {a : ℂ} (ha : a ∈ boundaryCircle) : Measurable (boundaryLabel ν a) := by
  obtain ⟨l, hl, h⟩ := h
  exact (P91.label_cont hl h ha).measurable

theorem unif_neg : unif.map (fun t => Int.fract (-t)) = unif := by
  have h1 : (volume.restrict (Ioo (0 : ℝ) 1)).map (fun t => 1 - t) = volume.restrict (Ioo (0 : ℝ) 1) := by
    have h2 := (Measure.measurePreserving_sub_left (volume : Measure ℝ) 1).restrict_preimage (s := Ioo (0 : ℝ) 1) measurableSet_Ioo
    have e : (fun t : ℝ => 1 - t) ⁻¹' Ioo (0 : ℝ) 1 = Ioo 0 1 := by
      ext t; simp only [Set.mem_preimage, Set.mem_Ioo]; constructor <;> rintro ⟨a, b⟩ <;> constructor <;> linarith
    rw [e] at h2
    exact h2.map_eq
  rw [unif_open]
  refine Eq.trans (Measure.map_congr ?_) h1
  refine (ae_restrict_mem measurableSet_Ioo).mono fun t ht => ?_
  show Int.fract (-t) = 1 - t
  rw [← Int.fract_add_one, Int.fract_eq_self.2 ⟨by linarith [ht.2], by linarith [ht.1]⟩]; ring

/-- The point at −t is uniform too. -/
theorem seed_back {ν : Measure ℂ} (h : GoodRim ν) {a : ℂ} (ha : a ∈ boundaryCircle) : unif.map (fun t => boundaryLabel ν a (-t)) = S11.seedLaw 0 ν := by
  have m : Measurable fun t : ℝ => Int.fract (-t) := measurable_fract.comp measurable_neg
  rw [← seed_label h ha, ← unif_neg, Measure.map_map (label_meas h ha) m, unif_neg]
  exact congrArg (fun f => unif.map f) (funext fun t => (P91.label_fract ν a (-t)).symm)

/-! ### Ends -/

theorem endsOf_meas (ν : Measure ℂ) : Measurable (endsOf ν) := by
  by_cases h : GoodRim ν
  · have : endsOf ν = fun x => (boundaryLabel ν 1 (x 0),fun j => boundaryLabel ν 1 (x (j+1))) := funext fun x => ite_eq_left h
    rw [this]
    have m := label_meas h P1853.one_mem
    exact (m.comp (measurable_pi_apply 0)).prodMk (measurable_pi_iff.2 fun j => m.comp (measurable_pi_apply (j+1)))
  · have : endsOf ν = fun _ => (0,fun _ => 0) := funext fun x => ite_eq_right h
    rw [this]; exact measurable_const

theorem endsOf_law {ν : Measure ℂ} (h : GoodRim ν ∨ ν = 0) : markLaw.map (endsOf ν) = (S11.seedLaw 0 ν).prod (S11.densePoolLaw 0 ν) := by
  by_cases g : GoodRim ν
  · have e : endsOf ν = (Prod.map (boundaryLabel ν 1) fun (y : ℕ → ℝ) j => boundaryLabel ν 1 (y j)) ∘ fun x : ℕ → ℝ => (x 0,fun j => x (j+1)) :=
      funext fun x => ite_eq_left g
    have m := label_meas g P1853.one_mem
    have m2 : Measurable fun (y : ℕ → ℝ) j => boundaryLabel ν 1 (y j) := measurable_pi_iff.2 fun j => m.comp (measurable_pi_apply j)
    have m1 : Measurable fun x : ℕ → ℝ => (x 0,fun j => x (j+1)) := (measurable_pi_apply 0).prodMk (measurable_pi_iff.2 fun j => measurable_pi_apply (j+1))
    have h1 := P348.infinitePi_head_tail unif
    unfold markLaw S11.densePoolLaw
    rw [e, ← Measure.map_map (m.prodMap m2) m1, h1, ← Measure.map_prod_map _ _ m m2, seed_label g P1853.one_mem,
      Measure.infinitePi_map_pi (f := fun _ => boundaryLabel ν 1) _ fun _ => m, seed_label g P1853.one_mem]
  · have h0 := h.resolve_left g
    have e : endsOf ν = fun _ => (0,fun _ => 0) := funext fun x => ite_eq_right g
    have s : S11.seedLaw (0 : ℂ) ν = Measure.dirac 0 := by unfold S11.seedLaw; rw [h0]; simp
    unfold S11.densePoolLaw
    rw [e, Measure.map_const, measure_univ, one_smul, s, Measure.infinitePi_dirac, Measure.dirac_prod_dirac]

/-- **The ends of all callers.** -/
theorem ends_draw (d : K13.Base) (h : ∀ n, GoodRim (d.2.2.2 n).disk.2.2 ∨ ((d.2.2.2 n).disk.2.2 : Measure ℂ) = 0) :
    numbersLaw.map (fun x n => endsOf (d.2.2.2 n).disk.2.2 (x n)) = K13.endsLaw d := by
  have h1 := Measure.infinitePi_map_pi (μ := fun _ : ℕ => markLaw) (f := fun n => endsOf ((d.2.2.2 n).disk.2.2 : Measure ℂ)) fun n => endsOf_meas _
  refine h1.trans ?_
  unfold K13.endsLaw
  congr 1
  funext n
  exact endsOf_law (h n)

/-! ### The root point -/

/-- The point of the central loop at −t from the root of the blue disk. -/
def rootAt (S : Scene) (t : ℝ) : Sph := S.side false (S11.closedRetraction (boundaryLabel (S.germ false).1.1.2.2 (S.germ false).1.2 (-t)))

/-- The turn is undone. -/
theorem rootAt_turn {S : Scene} (h : (S.germ false).1.2 ∈ boundaryCircle ∧ S04.CircleLength (S.germ false).1.1.2.2 1) (t : ℝ) :
    rootAt (S.turn t) t = rootPoint S false := by
  refine congrArg (fun z => S.side false (S11.closedRetraction z)) ?_
  show boundaryLabel (S.germ false).1.1.2.2 (boundaryLabel (S.germ false).1.1.2.2 (S.germ false).1.2 t) (-t) = _
  rw [P468.label_add one_pos h.2 h.1, add_neg_cancel, P114.label_zero]

end CriticalFK.P1854
