import Mathlib

/-! P88, part C: the common value of a measurable family of finite measures.
General: no fields and no charts. -/

noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped ENNReal Classical

namespace CriticalFK.P88

set_option linter.unusedSectionVars false
variable {G F X : Type} [MeasurableSpace G] [MeasurableSpace F] [MeasurableSpace X]

/-- Dirac masses at different measures differ. -/
theorem dirac_measure_inj {μ ν : Measure X} (h : Measure.dirac μ = (Measure.dirac ν : Measure (Measure X))) : μ = ν := by
  ext A hA
  have hS : MeasurableSet {ρ : Measure X | ρ A = ν A} := (Measure.measurable_coe hA) (measurableSet_singleton _)
  have h1 := congrArg (fun P : Measure (Measure X) => P {ρ : Measure X | ρ A = ν A}) h
  simp only [Measure.dirac_apply' _ hS] at h1
  by_contra hne
  rw [indicator_of_notMem (show μ ∉ {ρ : Measure X | ρ A = ν A} from hne),
    indicator_of_mem (show ν ∈ {ρ : Measure X | ρ A = ν A} from rfl)] at h1
  exact zero_ne_one h1

variable {m : Measure G} [IsProbabilityMeasure m]

theorem map_eq_dirac {R : G → Measure X} {ν : Measure X} (h : ∀ᵐ g ∂m, R g = ν) : m.map R = Measure.dirac ν := by
  rw [Measure.map_congr (g := fun _ => ν) h, Measure.map_const, measure_univ, one_smul]

/-- The value read off when almost all readings agree. -/
theorem choose_eq {R : G → Measure X} {ν : Measure X} (h : ∀ᵐ g ∂m, R g = ν)
    (H : ∃ ν : Measure X, m.map R = Measure.dirac ν) : H.choose = ν :=
  dirac_measure_inj (H.choose_spec.symm.trans (map_eq_dirac h))

theorem ae_value {R : G → Measure X} (hR : Measurable R) {ν : Measure X} (h : m.map R = Measure.dirac ν) {A : Set X}
    (hA : MeasurableSet A) : ∀ᵐ g ∂m, R g A = ν A := by
  have hS : MeasurableSet {ρ : Measure X | ρ A = ν A} := (Measure.measurable_coe hA) (measurableSet_singleton _)
  have h1 : ∀ᵐ ρ ∂m.map R, ρ ∈ {ρ : Measure X | ρ A = ν A} := by
    rw [h]; exact (ae_dirac_iff hS).2 rfl
  exact ae_of_ae_map hR.aemeasurable h1

variable [MeasurableSpace.CountablyGenerated X]

theorem countable_pi {Y : Type} {S : Set (Set Y)} (h : S.Countable) : (generatePiSystem S).Countable := by
  have := h.to_subtype
  let f : List S → Set Y := fun l => l.foldr (fun a b => a.1 ∩ b) univ
  refine (countable_range f).mono fun A hA => ?_
  have hf : ∀ l k, f (l ++ k) = f l ∩ f k := fun l k => by
    induction l with
    | nil => simp [f]
    | cons a l ih => simp only [f, List.cons_append, List.foldr_cons] at ih ⊢; rw [ih, inter_assoc]
  induction hA with
  | base hs => exact ⟨[⟨_, hs⟩], by simp [f]⟩
  | inter _ _ _ i1 i2 =>
    obtain ⟨l, rfl⟩ := i1
    obtain ⟨k, rfl⟩ := i2
    exact ⟨l ++ k, hf l k⟩

/-- Finite measures which agree on countably many sets are equal. -/
theorem exists_test : ∃ C : Set (Set X), C.Countable ∧ (∀ A ∈ C, MeasurableSet A) ∧
    ∀ μ ν : Measure X, IsFiniteMeasure μ → (∀ A ∈ C, μ A = ν A) → μ = ν := by
  let S := generatePiSystem (MeasurableSpace.countableGeneratingSet X)
  have hS : S.Countable := countable_pi MeasurableSpace.countable_countableGeneratingSet
  have hm : ∀ A ∈ S, MeasurableSet A := fun A hA =>
    generatePiSystem_measurableSet (fun B hB => MeasurableSpace.measurableSet_countableGeneratingSet hB) A hA
  refine ⟨insert univ S, hS.insert _, ?_, fun μ ν hμ h => ?_⟩
  · rintro A (rfl | hA)
    · exact MeasurableSet.univ
    · exact hm A hA
  · refine ext_of_generate_finite S ?_ (isPiSystem_generatePiSystem _) (fun A hA => h A (Or.inr hA)) (h _ (Or.inl rfl))
    rw [generateFrom_generatePiSystem_eq, MeasurableSpace.generateFrom_countableGeneratingSet]

theorem ae_common {R : G → Measure X} (hR : Measurable R) (hf : ∀ g, IsFiniteMeasure (R g)) {ν : Measure X}
    (h : m.map R = Measure.dirac ν) : ∀ᵐ g ∂m, R g = ν := by
  obtain ⟨C, hC, hCm, hCe⟩ := exists_test (X := X)
  filter_upwards [(ae_ball_iff hC).2 fun A hA => ae_value hR h (hCm A hA)] with g hg
  exact hCe _ _ (hf g) hg

theorem finite_common {R : G → Measure X} (hR : Measurable R) (hf : ∀ g, IsFiniteMeasure (R g)) {ν : Measure X}
    (h : m.map R = Measure.dirac ν) : IsFiniteMeasure ν := by
  obtain ⟨g, hg⟩ := (ae_common hR hf h).exists
  exact hg ▸ hf g

variable {R : G → F → Measure X}

/-- The set where the common value exists is measurable, and so is the common value. -/
theorem measurable_common (hR : Measurable fun p : G × F => R p.1 p.2) (hf : ∀ g h, IsFiniteMeasure (R g h)) :
    MeasurableSet {h | ∃ ν : Measure X, m.map (fun g => R g h) = Measure.dirac ν} ∧
    Measurable fun h => if H : ∃ ν : Measure X, m.map (fun g => R g h) = Measure.dirac ν then H.choose else 0 := by
  have hs : ∀ h, Measurable fun g => R g h := fun h => hR.comp (measurable_id.prodMk measurable_const)
  have hv : ∀ A, MeasurableSet A → Measurable fun p : G × F => R p.1 p.2 A := fun A hA => (Measure.measurable_coe hA).comp hR
  let c : Set X → F → ℝ≥0∞ := fun A h => ∫⁻ g, R g h A ∂m
  have hc : ∀ A, MeasurableSet A → Measurable (c A) := fun A hA => (hv A hA).lintegral_prod_left'
  obtain ⟨C, hC, hCm, hCe⟩ := exists_test (X := X)
  have hiff : ∀ h, (∃ ν : Measure X, m.map (fun g => R g h) = Measure.dirac ν) ↔ ∀ A ∈ C, ∀ᵐ g ∂m, R g h A = c A h := by
    intro h
    constructor
    · rintro ⟨ν, hν⟩ A hA
      have h1 := ae_value (hs h) hν (hCm A hA)
      have h2 : c A h = ν A := by
        show ∫⁻ g, R g h A ∂m = _
        rw [lintegral_congr_ae h1, lintegral_const, measure_univ, mul_one]
      rw [h2]; exact h1
    · intro H
      have h1 := (ae_ball_iff hC).2 H
      obtain ⟨g₀, hg₀⟩ := h1.exists
      exact ⟨R g₀ h, map_eq_dirac (h1.mono fun g hg => hCe _ _ (hf g h) fun A hA => (hg A hA).trans (hg₀ A hA).symm)⟩
  have hE : MeasurableSet {h | ∃ ν : Measure X, m.map (fun g => R g h) = Measure.dirac ν} := by
    simp only [hiff]
    have e : {h | ∀ A ∈ C, ∀ᵐ g ∂m, R g h A = c A h} = ⋂ A ∈ C, {h | ∀ᵐ g ∂m, R g h A = c A h} := by ext h; simp
    rw [e]
    refine MeasurableSet.biInter hC fun A hA => ?_
    have h1 : MeasurableSet {p : F × G | ¬ R p.2 p.1 A = c A p.1} :=
      (measurableSet_eq_fun ((hv A (hCm A hA)).comp measurable_swap) ((hc A (hCm A hA)).comp measurable_fst)).compl
    exact measurable_measure_prodMk_left (ν := m) h1 (measurableSet_singleton 0)
  refine ⟨hE, Measure.measurable_of_measurable_coe _ fun A hA => ?_⟩
  obtain ⟨E, hEe⟩ : ∃ E, E = {h | ∃ ν : Measure X, m.map (fun g => R g h) = Measure.dirac ν} := ⟨_, rfl⟩
  rw [← hEe] at hE
  have e : (fun h => (if H : ∃ ν : Measure X, m.map (fun g => R g h) = Measure.dirac ν then H.choose else 0 : Measure X) A) =
      fun h => if h ∈ E then c A h else 0 := by
    funext h
    by_cases H : ∃ ν : Measure X, m.map (fun g => R g h) = Measure.dirac ν
    · have H' : h ∈ E := by rw [hEe]; exact H
      rw [dite_eq_left H, ite_eq_left H']
      show _ = ∫⁻ g, R g h A ∂m
      rw [lintegral_congr_ae (ae_value (hs h) H.choose_spec hA), lintegral_const, measure_univ, mul_one]
    · have H' : h ∉ E := by rw [hEe]; exact H
      rw [dite_eq_right H, ite_eq_right H']; rfl
  rw [e]
  exact Measurable.ite hE (hc A hA) measurable_const

/-! ### Images of a measurable family of finite measures -/

theorem measurable_finite_part : Measurable fun μ : Measure X => if μ univ < ⊤ then μ else 0 :=
  Measurable.ite ((Measure.measurable_coe MeasurableSet.univ) measurableSet_Iio) measurable_id measurable_const

theorem measurable_map_family {Y T : Type} [MeasurableSpace Y] [MeasurableSpace T] {κ : T → Measure X} (hκ : Measurable κ)
    (hf : ∀ t, IsFiniteMeasure (κ t)) {φ : T → X → Y} (hφ : Measurable fun p : T × X => φ p.1 p.2) :
    Measurable fun t => (κ t).map (φ t) := by
  refine Measure.measurable_of_measurable_coe _ fun B hB => ?_
  let K : ℕ → Kernel T X := fun n => ⟨fun t => if κ t univ ≤ n then κ t else 0,
    Measurable.ite (((Measure.measurable_coe MeasurableSet.univ).comp hκ) measurableSet_Iic) hκ measurable_const⟩
  have hK : ∀ n, IsFiniteKernel (K n) := fun n => ⟨n, ENNReal.natCast_lt_top n, fun t => by
    show (if κ t univ ≤ n then κ t else 0 : Measure X) univ ≤ n
    split_ifs with h
    · exact h
    · simp⟩
  have hS : MeasurableSet {p : T × X | φ p.1 p.2 ∈ B} := hφ hB
  have h1 : ∀ n, Measurable fun t => K n t (Prod.mk t ⁻¹' {p : T × X | φ p.1 p.2 ∈ B}) := fun n =>
    have := hK n
    Kernel.measurable_kernel_prodMk_left hS
  have e : (fun t => (κ t).map (φ t) B) = fun t => ⨆ n, K n t (Prod.mk t ⁻¹' {p : T × X | φ p.1 p.2 ∈ B}) := by
    funext t
    have hm : Measurable (φ t) := hφ.comp (measurable_const.prodMk measurable_id)
    rw [Measure.map_apply hm hB]
    refine le_antisymm ?_ (iSup_le fun n => ?_)
    · obtain ⟨n, hn⟩ := ENNReal.exists_nat_gt (measure_lt_top (κ t) univ).ne
      refine le_iSup_of_le n ?_
      show _ ≤ (if κ t univ ≤ n then κ t else 0 : Measure X) _
      rw [ite_eq_left hn.le]; exact le_rfl
    · show (if κ t univ ≤ n then κ t else 0 : Measure X) _ ≤ _
      split_ifs
      · exact le_rfl
      · simp
  rw [e]
  exact Measurable.iSup h1

end CriticalFK.P88
