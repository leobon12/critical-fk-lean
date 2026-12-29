import CriticalFK.P769Kernel
import CriticalFK.P769Root
import CriticalFK.P769Data
import CriticalFK.P469ConditionalPath
import CriticalFK.P469Meas

/-! P769, part 4: for almost every split, given all nested lengths the disks of finitely many beads are independent critical disks. -/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint MoT
open scoped ENNReal NNReal Classical
namespace CriticalFK.P769
open S41 S44 P469
open P467 (nrm G0 Ad)

abbrev NN := Side → S42.Nest

/-! ### The law of a disk given the lengths -/

/-- The disk `j` is present, with positive lengths. -/
def Pr (j : Ad) : Set NN := {N | (N j.1 j.2).isSome ∧ cellLens j.1 (N j.1) j.2 ∈ F04.positiveQuadrant}

theorem measurable_cl (j : Ad) : Measurable fun N : NN => cellLens j.1 (N j.1) j.2 := (measurable_cellLens j.1 j.2).comp (measurable_pi_apply _)

theorem measurableSet_here (j : Ad) : MeasurableSet {N : NN | (N j.1 j.2).isSome} := by
  have h : Measurable fun N : NN => N j.1 j.2 := (measurable_pi_apply j.2).comp (measurable_pi_apply j.1)
  have h2 := P467.meas_elim (o := fun N : NN => N j.1 j.2) (c := fun _ => False) (f := fun _ => True) h measurable_const measurable_const
  refine (congrArg MeasurableSet (Set.ext fun N => ?_)).mp (measurableSet_setOfPred.2 h2)
  show (N j.1 j.2).elim False (fun _ => True) ↔ (N j.1 j.2).isSome
  cases N j.1 j.2 <;> simp

theorem measurableSet_Pr (j : Ad) : MeasurableSet (Pr j) := (measurableSet_here j).inter ((measurable_cl j) measurableSet_quadrant)

theorem measurable_nJ : Measurable fun p : ℝ × ℝ => nJ p := (Measure.measurable_map _ measurable_nv).comp (P101.measurable_J (Or.inr rfl))

theorem nJ_prob {p : ℝ × ℝ} (hp : p ∈ F04.positiveQuadrant) : IsProbabilityMeasure (nJ p) := by
  have : IsProbabilityMeasure (S05.J 2 p) := P101.J_prob P158.l44 (Or.inr rfl) (add_pos hp.1 hp.2) _
  exact (Measure.isProbabilityMeasure_map_iff measurable_nv.aemeasurable).2 this

def ka (j : Ad) : Kernel NN (Option HField) :=
  ⟨fun N => if N ∈ Pr j then (nJ ((cellLens j.1 (N j.1) j.2).2, (cellLens j.1 (N j.1) j.2).1)).map some else Measure.dirac none,
    Measurable.ite (measurableSet_Pr j) ((Measure.measurable_map _ measurable_some).comp
      (measurable_nJ.comp ((measurable_cl j).snd.prodMk (measurable_cl j).fst))) measurable_const⟩

instance (j : Ad) : IsMarkovKernel (ka j) := ⟨fun N => by
  show IsProbabilityMeasure (if N ∈ Pr j then _ else _)
  split_ifs with h
  · have := nJ_prob (p := ((cellLens j.1 (N j.1) j.2).2, (cellLens j.1 (N j.1) j.2).1)) ⟨h.2.2, h.2.1⟩
    exact (Measure.isProbabilityMeasure_map_iff measurable_some.aemeasurable).2 this
  · infer_instance⟩

theorem ka_in {j : Ad} {N : NN} (h : N ∈ Pr j) {φ : Option HField → ℝ≥0∞} (hφ : Measurable φ) :
    ∫⁻ o, φ o ∂ka j N = ∫⁻ h, φ (some h) ∂nJ ((cellLens j.1 (N j.1) j.2).2, (cellLens j.1 (N j.1) j.2).1) := by
  have e : ka j N = (nJ ((cellLens j.1 (N j.1) j.2).2, (cellLens j.1 (N j.1) j.2).1)).map some := ite_eq_left h
  rw [e, lintegral_map hφ measurable_some]

theorem ka_out {j : Ad} {N : NN} (h : N ∉ Pr j) {φ : Option HField → ℝ≥0∞} (hφ : Measurable φ) : ∫⁻ o, φ o ∂ka j N = φ none := by
  have e : ka j N = Measure.dirac none := ite_eq_right h
  rw [e, lintegral_dirac' _ hφ]

theorem cellKernel_nrm (v : ℝ) {p : ℝ × ℝ} (hp : p ∈ F04.positiveQuadrant) {φ : HField → ℝ≥0∞} (hφ : Measurable φ) :
    cellKernel v p (fun x => φ (nrm x.1)) = ∫⁻ h, φ h ∂nJ (p.2, p.1) := by
  have := P202.isProbability_gff IGBlueprint.Lib.N7_1F.hWin_adm v
  unfold cellKernel
  simp only [lintegral_const, measure_univ, mul_one]
  rw [nJ, lintegral_map hφ measurable_nv]
  exact lintegral_congr_ae ((P467.marked_lens (z := (p.2, p.1)) ⟨hp.2, hp.1⟩).mono fun d hd => by simp only [hd.1])

/-! ### Tests under `duoLaw` -/

variable {n : ℕ} {addr : Fin n → Ad}

theorem duo_tests (hC : Q14_cells) (hinj : Function.Injective addr) (hne : ∀ i, (addr i).2 ≠ []) (hok : ∀ᵐ x ∂duoLaw, Ok (Dt x))
    {g : NN → ℝ≥0∞} (hg : Measurable g) {φ : Fin n → Option HField → ℝ≥0∞} (hφ : ∀ i, Measurable (φ i)) :
    ∫⁻ x, g (Dt x).1 * ∏ i, φ i ((Dt x).2 (addr i)) ∂duoLaw = ∫⁻ x, g (Dt x).1 * ∏ i, ∫⁻ o, φ i o ∂ka (addr i) (Dt x).1 ∂duoLaw := by
  let S : Finset Ad := Finset.univ.map ⟨addr, hinj⟩
  let F : Ad → Duo → ℝ≥0∞ := fun j x => if h : ∃ i, addr i = j then φ h.choose (some (nrm x.1)) else 0
  have eF : ∀ i, F (addr i) = fun x => φ i (some (nrm x.1)) := fun i => by
    have h : ∃ k, addr k = addr i := ⟨i, rfl⟩
    have h1 : h.choose = i := hinj h.choose_spec
    funext x
    show (if h : ∃ k, addr k = addr i then _ else _) = _
    rw [dite_eq_left h, h1]
  have mF : ∀ j, Measurable (F j) ∧ DuoInvariant (F j) := fun j => by
    by_cases h : ∃ i, addr i = j
    · obtain ⟨i, rfl⟩ := h
      rw [eF i]
      exact ⟨(hφ i).comp (measurable_some.comp (P467.measurable_nrm.comp measurable_fst)), fun x a ha =>
        congrArg (fun h => φ i (some h)) (P467.nrm_dl ha)⟩
    · have e : F j = fun _ => 0 := funext fun x => dite_eq_right h
      rw [e]; exact ⟨measurable_const, fun _ _ _ => rfl⟩
  let u : Fin n → NN → ℝ≥0∞ := fun i N => if (N (addr i).1 (addr i).2).isSome then 1 else φ i none
  have mu : ∀ i, Measurable (u i) := fun i => Measurable.ite (measurableSet_here (addr i)) measurable_const measurable_const
  have H := hC S (fun j hj => by obtain ⟨i, -, rfl⟩ := Finset.mem_map.1 hj; exact hne i) F (fun N => g N * ∏ i, u i N)
    (hg.mul (Finset.measurable_fun_prod _ fun i _ => mu i)) mF
  simp only [S, Finset.prod_map, Function.Embedding.coeFn_mk, mul_assoc, ← Finset.prod_mul_distrib] at H
  refine Eq.trans (lintegral_congr_ae ?_) (H.trans (lintegral_congr_ae ?_))
  · filter_upwards [hok] with x hx
    show g (Dt x).1 * _ = g (Dt x).1 * _
    congr 1
    refine Finset.prod_congr rfl fun i _ => ?_
    have h1 := hx.occ (addr i) (hne i)
    have h2 := hx.can (addr i)
    have e : (Dt x).2 (addr i) = (cell (addr i).1 x (addr i).2).map fun v => v.duo.1 := rfl
    show _ = (if ((Dt x).1 (addr i).1 (addr i).2).isSome then 1 else φ i none) * _
    cases hc : cell (addr i).1 x (addr i).2 with
    | none =>
      rw [hc] at e
      have e : (Dt x).2 (addr i) = none := e
      rw [e] at h1 ⊢
      rw [ite_eq_right (fun h => by simpa using h1.2 h)]
      simp
    | some v =>
      rw [hc] at e
      have e : (Dt x).2 (addr i) = some v.duo.1 := e
      rw [ite_eq_left (h1.1 (by rw [e]; rfl)), one_mul, e]
      show _ = F (addr i) v.duo
      rw [eF i]
      show _ = φ i (some (nrm v.duo.1))
      rw [(h2 _ e).1]
  · filter_upwards [hok] with x hx
    show g (Dt x).1 * _ = g (Dt x).1 * _
    congr 1
    refine Finset.prod_congr rfl fun i _ => ?_
    have h1 := hx.occ (addr i) (hne i)
    have h2 := hx.len (addr i)
    have e : (Dt x).2 (addr i) = (cell (addr i).1 x (addr i).2).map fun v => v.duo.1 := rfl
    show (if ((Dt x).1 (addr i).1 (addr i).2).isSome then 1 else φ i none) * _ = _
    cases hc : cell (addr i).1 x (addr i).2 with
    | none =>
      rw [hc] at e
      have e : (Dt x).2 (addr i) = none := e
      have h3 : ¬ ((Dt x).1 (addr i).1 (addr i).2).isSome := fun h => by have := h1.2 h; rw [e] at this; simp at this
      rw [ite_eq_right h3, ka_out (fun h => h3 h.1) (hφ i)]
      simp
    | some v =>
      rw [hc] at e
      have e : (Dt x).2 (addr i) = some v.duo.1 := e
      have h3 := h1.1 (by rw [e]; rfl)
      have h4 := h2 _ e
      rw [ite_eq_left h3, one_mul, ka_in ⟨h3, h4.1⟩ (hφ i)]
      show cellKernel _ (cellLens (addr i).1 ((Dt x).1 (addr i).1) (addr i).2) (F (addr i)) = _
      rw [eF i]
      exact cellKernel_nrm _ h4.1 (φ := fun h => φ i (some h)) ((hφ i).comp measurable_some)

end CriticalFK.P769
