import CriticalFK.P1208Joint

/-! P1208: independence given the field modulo the period multiplies fresh events. -/
noncomputable section
set_option autoImplicit false
open MeasureTheory ProbabilityTheory Set Filter Topology TopologicalSpace
open IGBlueprint LQGMetric LQGMetric.MarkovZB IGBlueprint.Lib IGBlueprint.Lib.N22_1Fin
open scoped Real ENNReal InnerProductSpace
namespace CriticalFK.P1208
open S10 P1180

/-- Integration against recorded factors sees only the conditional expectation. -/
theorem int_condExp {Ω : Type} {𝒮 : MeasurableSpace Ω} [mΩ : MeasurableSpace Ω] {M : Measure Ω}
    [IsFiniteMeasure M] (h𝒮 : 𝒮 ≤ mΩ) {ξ : Ω → ℂ}
    (hξ : Integrable ξ M) {Y : Ω → ℂ} (hY : StronglyMeasurable[𝒮] Y) (hb : ∀ ω, ‖Y ω‖ ≤ 1) :
    ∫ ω, Y ω * ξ ω ∂M = ∫ ω, Y ω * (M[ξ | 𝒮]) ω ∂M := by
  have h := P1155.pull h𝒮 (Z := fun ω => ξ ω - (M[ξ | 𝒮]) ω) (hξ.sub integrable_condExp)
    (fun B hB => by
      rw [integral_sub hξ.integrableOn integrable_condExp.integrableOn,
        setIntegral_condExp h𝒮 hξ hB, sub_self]) hY hb
  have hYm : AEStronglyMeasurable Y M := (hY.mono h𝒮).aestronglyMeasurable
  have i1 : Integrable (fun ω => Y ω * ξ ω) M := hξ.bdd_mul (c := 1) hYm (ae_of_all _ hb)
  have i2 : Integrable (fun ω => Y ω * (M[ξ | 𝒮]) ω) M :=
    integrable_condExp.bdd_mul (c := 1) hYm (ae_of_all _ hb)
  rw [← sub_eq_zero, ← integral_sub i1 i2, ← h]
  exact integral_congr_ae (ae_of_all _ fun ω => (mul_sub _ _ _).symm)

theorem condExp_ind {Ω : Type} {𝒮 : MeasurableSpace Ω} [mΩ : MeasurableSpace Ω] {M : Measure Ω}
    [IsFiniteMeasure M] {E : Set Ω} (hE : MeasurableSet E) :
    M[E.indicator (fun _ => (1 : ℂ)) | 𝒮] =ᵐ[M] fun ω => (((M⟦E | 𝒮⟧) ω : ℝ) : ℂ) := by
  have h4 := (Complex.ofRealCLM).comp_condExp_comm (m := 𝒮) (μ := M)
    ((integrable_const (1 : ℝ)).indicator hE)
  have e : (E.indicator fun _ => (1 : ℂ)) = Complex.ofRealCLM ∘ (E.indicator fun _ => (1 : ℝ)) := by
    funext ω
    by_cases hω : ω ∈ E <;> simp [Function.comp, hω]
  rw [e]
  exact h4.symm

variable {Ω : Type} [mΩ : MeasurableSpace Ω] {M : Measure Ω}

/-- The conditional expectation given `J`, as a bounded function of the value of `J`. -/
theorem exists_bar [IsProbabilityMeasure M] {X : Type} [MeasurableSpace X] {J : Ω → X}
    (hJ : Measurable J) {ξ : Ω → ℂ} (hb : ∀ ω, ‖ξ ω‖ ≤ 1) :
    ∃ b : X → ℂ, Measurable b ∧ (∀ x, ‖b x‖ ≤ 1) ∧
      M[ξ | MeasurableSpace.comap J inferInstance] =ᵐ[M] fun ω => b (J ω) := by
  classical
  have h0 : StronglyMeasurable[MeasurableSpace.comap J inferInstance]
      (M[ξ | MeasurableSpace.comap J inferInstance]) := stronglyMeasurable_condExp
  obtain ⟨b, hbm, hbe⟩ := h0.exists_eq_measurable_comp
  have hset : MeasurableSet {x | ‖b x‖ ≤ 1} := measurableSet_le hbm.measurable.norm measurable_const
  refine ⟨fun x => if ‖b x‖ ≤ 1 then b x else 0,
    Measurable.ite hset hbm.measurable measurable_const, fun x => ?_, ?_⟩
  · dsimp only; split_ifs with h
    · exact h
    · simp
  · filter_upwards [ae_bdd_norm_condExp_of_ae_bdd_norm
      (m := MeasurableSpace.comap J inferInstance) (ae_of_all M hb)] with ω hω
    rw [hbe] at hω ⊢
    exact (ite_eq_left hω).symm

theorem int_bar [IsProbabilityMeasure M] {X : Type} [MeasurableSpace X] {J : Ω → X}
    (hJ : Measurable J) {ξ : Ω → ℂ} (hξ : Integrable ξ M) {b : X → ℂ} (hbm : Measurable b)
    (hbe : M[ξ | MeasurableSpace.comap J inferInstance] =ᵐ[M] fun ω => b (J ω))
    {F : X → ℂ} (hF : Measurable F) (hFb : ∀ x, ‖F x‖ ≤ 1) :
    ∫ x, F x * b x ∂(M.map J) = ∫ ω, F (J ω) * ξ ω ∂M := by
  rw [integral_map hJ.aemeasurable (f := fun x => F x * b x) (hF.mul hbm).aestronglyMeasurable,
    int_condExp hJ.comap_le hξ (Y := fun ω => F (J ω))
      (hF.comp (comap_measurable J)).stronglyMeasurable fun ω => hFb _]
  refine integral_congr_ae ?_
  filter_upwards [hbe] with ω hω
  rw [hω]

/-- A direction leaves room for a test of mass one. -/
theorem exists_unit_away (θ : Dir) : ∃ φ : PlaneTest, mass φ = 1 ∧ ∫ z, φ z * θ.1 z = 0 := by
  let W : Window := ⟨(tsupport θ.1)ᶜ, (isClosed_tsupport _).isOpen_compl⟩
  have hne : (points W).Nonempty := by
    by_contra h
    have h1 : tsupport θ.1 = univ := by
      rw [← compl_empty_iff]; exact not_nonempty_iff_eq_empty.1 h
    have h2 : IsCompact (univ : Set ℂ) := h1 ▸ θ.2.2.1.isCompact
    exact noncompact_univ ℂ h2
  obtain ⟨φ, h1, h2⟩ := P209.exists_unit_test hne
  refine ⟨φ, h1, integral_eq_zero_of_ae (ae_of_all _ fun z => ?_)⟩
  by_cases hz : z ∈ tsupport φ
  · have : θ.1 z = 0 := image_eq_zero_of_notMem_tsupport (h2 hz)
    simp [this]
  · simp [image_eq_zero_of_notMem_tsupport hz]

theorem char_of_reduce {r : ℝ} (hr : 0 < r) {χ : PlaneTest} (hχ : resonant r χ) (h : PlaneField) :
    (reduceField r h : WPField r).character χ = cis (h χ) :=
  N21_2Fin.character_reduce hr hχ h

theorem resonant_dir {r : ℝ} {χ : PlaneTest} (hχ : resonant r χ) (t : ℝ) (θ : Dir) :
    resonant r (χ + t • lap θ : PlaneTest) := by
  obtain ⟨n, hn⟩ := hχ
  refine ⟨n, ?_⟩
  have h1 : mass (χ + t • lap θ : PlaneTest) = mass χ + t * mass (lap θ) := by
    unfold mass
    rw [← integral_const_mul, ← integral_add (χ.continuous.integrable_of_hasCompactSupport
      χ.hasCompactSupport) (((lap θ).continuous.integrable_of_hasCompactSupport
      (lap θ).hasCompactSupport).const_mul t)]
    rfl
  have h2 : mass (lap θ) = 0 := N25_1Fin.mass_lap θ
  rw [h1, h2, mul_zero, add_zero, hn]

/-- A fresh weight has a conditional expectation which does not see the direction. -/
theorem dirInv_bar [IsProbabilityMeasure M] {r : ℝ} (hr : 0 < r) {K : Ω → PlaneField}
    {J : Ω → WPField r} (hJ : Measurable J) (hJK : ∀ᵐ ω ∂M, J ω = reduceField r (K ω))
    (hlaw : M.map J = wpField r) {θ : Dir} {ξ : Ω → ℂ} (hξ : Integrable ξ M)
    (h : Fresh M K θ ξ) {b : WPField r → ℂ} (hbm : Measurable b)
    (hbe : M[ξ | MeasurableSpace.comap J inferInstance] =ᵐ[M] fun ω => b (J ω)) :
    N22_1Fin.DirInv (wpField r) b (U := ⊤) θ := by
  have key : ∀ χ : PlaneTest, resonant r χ →
      ∫ x, x.character χ * b x ∂wpField r = ∫ ω, ξ ω * cis (K ω χ) ∂M := fun χ hχ => by
    rw [← hlaw, int_bar hJ hξ hbm hbe (F := fun x => x.character χ)
      (N21_2Fin.measurable_character hr hχ) fun x => (norm_character _ _).le]
    refine integral_congr_ae ?_
    filter_upwards [hJK] with ω hω
    rw [hω, char_of_reduce hr hχ, mul_comm]
  intro t χ hχ
  have e : (N22_1Fin.lapT (U := ⊤) θ : PlaneTest) = lap θ := rfl
  rw [e, key _ (resonant_dir hχ t θ), key χ hχ, h t χ]
  rfl

/-- **Fresh events which are independent given the field modulo the period multiply.** -/
theorem fresh_inter {Ω : Type} {𝒜 ℬ : MeasurableSpace Ω} [mΩ : MeasurableSpace Ω] {M : Measure Ω}
    [IsProbabilityMeasure M] {r : ℝ} (hr : 0 < r) {K K' : Ω → PlaneField}
    (hK' : Measurable K') (hlaw : M.map (fun ω => (reduceField r (K ω) : WPField r)) = wpField r)
    (hKK : ∀ᵐ ω ∂M, reduceField r (K ω) = reduceField r (K' ω))
    (h𝒜 : 𝒜 ≤ mΩ) (hℬ : ℬ ≤ mΩ) (hK : Measurable[𝒜] K)
    (hci : CondIndepEv (MeasurableSpace.comap (fun ω => (reduceField r (K ω) : WPField r))
      inferInstance) 𝒜 ℬ M)
    {E₁ E₂ : Set Ω} (hE₁ : MeasurableSet[𝒜] E₁) (hE₂ : MeasurableSet[ℬ] E₂) {θ : Dir}
    (h1 : Fresh M K θ (E₁.indicator fun _ => 1)) (h2 : Fresh M K' θ (E₂.indicator fun _ => 1)) :
    Fresh M K θ ((E₁ ∩ E₂).indicator fun _ => 1) := by
  intro t χ
  have hKm : Measurable K := hK.mono h𝒜 le_rfl
  set J : Ω → WPField r := fun ω => reduceField r (K ω) with hJdef
  have hJ𝒜 : Measurable[𝒜] J := (N21_2Fin.measurable_reduce r).comp hK
  have hJ : Measurable J := hJ𝒜.mono h𝒜 le_rfl
  have hE₁m := h𝒜 _ hE₁
  have hE₂m := hℬ _ hE₂
  obtain ⟨φ₀, hm, hz⟩ := exists_unit_away θ
  set ψ : PlaneTest := mass χ • φ₀ with hψ
  have hψ0 : ∫ z, ψ z * θ.1 z = 0 := int_smul hz _
  set χ' : PlaneTest := χ - ψ with hχ'
  have hres : resonant r χ' := by
    refine ⟨0, ?_⟩
    have : mass χ' = mass χ - mass χ * mass φ₀ := by
      unfold mass
      rw [← integral_const_mul, ← integral_sub (χ.continuous.integrable_of_hasCompactSupport
        χ.hasCompactSupport) ((φ₀.continuous.integrable_of_hasCompactSupport
        φ₀.hasCompactSupport).const_mul _)]
      rfl
    rw [this, hm]; simp
  -- the two weights
  let ξ₁ : Ω → ℂ := fun ω => E₁.indicator (fun _ => 1) ω * cis (K ω ψ)
  let ξ₂ : Ω → ℂ := E₂.indicator fun _ => 1
  have i₀ : Integrable (E₁.indicator fun _ => (1 : ℂ)) M := (integrable_const 1).indicator hE₁m
  have i₁ : Integrable ξ₁ M := P1155.mul_cis_int i₀ ((measurable_distOn_apply ψ).comp hKm)
  have i₂ : Integrable ξ₂ M := (integrable_const 1).indicator hE₂m
  have n₁ : ∀ ω, ‖ξ₁ ω‖ ≤ 1 := fun ω => by
    show ‖_ * _‖ ≤ 1
    rw [norm_mul, P1155.cis_norm, mul_one]
    by_cases hω : ω ∈ E₁ <;> simp [hω]
  have n₂ : ∀ ω, ‖ξ₂ ω‖ ≤ 1 := fun ω => by
    show ‖E₂.indicator _ ω‖ ≤ 1
    by_cases hω : ω ∈ E₂ <;> simp [hω]
  have m₁ : Measurable[𝒜] ξ₁ := by
    refine Measurable.mul (Measurable.indicator (@measurable_const _ _ _ 𝒜 _) hE₁) ?_
    exact P1155.cis_meas.comp ((measurable_distOn_apply ψ).comp hK)
  obtain ⟨b₁, bm₁, bb₁, be₁⟩ := exists_bar (M := M) hJ n₁
  obtain ⟨b₂, bm₂, bb₂, be₂⟩ := exists_bar (M := M) hJ n₂
  have d₁ := dirInv_bar hr hJ (ae_of_all _ fun _ => rfl) hlaw i₁ (h1.cis_mul hψ0) bm₁ be₁
  have d₂ := dirInv_bar hr hJ hKK hlaw i₂ h2 bm₂ be₂
  have d := dirInv_mul (U := ⊤) hr θ bm₁ bm₂ bb₁ bb₂ d₁ d₂
  -- the conditional expectation of `ξ₂` given the first side
  have hce : M[ξ₂ | 𝒜] =ᵐ[M] fun ω => b₂ (J ω) := by
    have hsup : 𝒜 ⊔ MeasurableSpace.comap J inferInstance = 𝒜 := sup_eq_left.2 hJ𝒜.comap_le
    have h3 := condExp_sup_eq_of_condIndepEv hJ.comap_le h𝒜 hℬ hci hE₂
    rw [hsup] at h3
    filter_upwards [condExp_ind (𝒮 := 𝒜) hE₂m,
      condExp_ind (𝒮 := MeasurableSpace.comap J inferInstance) hE₂m, h3, be₂] with ω a1 a2 a3 a4
    rw [a1, a3, ← a2, a4]
  have key : ∀ χ₁ : PlaneTest, resonant r χ₁ →
      ∫ x, x.character χ₁ * (b₁ x * b₂ x) ∂wpField r =
        ∫ ω, (E₁ ∩ E₂).indicator (fun _ => 1) ω * cis (K ω (χ₁ + ψ)) ∂M := fun χ₁ hχ₁ => by
    have hF : Measurable fun x : WPField r => x.character χ₁ * b₂ x :=
      (N21_2Fin.measurable_character hr hχ₁).mul bm₂
    have hF1 : ∀ x : WPField r, ‖x.character χ₁ * b₂ x‖ ≤ 1 := fun x => by
      rw [norm_mul, norm_character, one_mul]; exact bb₂ x
    have s1 : ∫ x, x.character χ₁ * (b₁ x * b₂ x) ∂wpField r =
        ∫ x, (x.character χ₁ * b₂ x) * b₁ x ∂(M.map J) := by
      rw [hlaw]; exact integral_congr_ae (ae_of_all _ fun x => by ring)
    rw [s1, int_bar hJ i₁ bm₁ be₁ hF hF1]
    have hY : Measurable[𝒜] fun ω => (J ω).character χ₁ * ξ₁ ω :=
      ((N21_2Fin.measurable_character hr hχ₁).comp hJ𝒜).mul m₁
    have s2 := int_condExp h𝒜 i₂ hY.stronglyMeasurable fun ω => by
      rw [norm_mul, norm_character, one_mul]; exact n₁ ω
    refine Eq.trans (integral_congr_ae ?_) (s2.symm.trans (integral_congr_ae ?_))
    · filter_upwards [hce] with ω hω
      rw [hω]; ring
    · refine ae_of_all _ fun ω => ?_
      show (reduceField r (K ω) : WPField r).character χ₁ *
        (E₁.indicator (fun _ => 1) ω * cis (K ω ψ)) * E₂.indicator (fun _ => 1) ω =
          (E₁ ∩ E₂).indicator (fun _ => 1) ω * cis (K ω (χ₁ + ψ))
      rw [char_of_reduce hr hχ₁, map_add, P1155.cis_add]
      by_cases h5 : ω ∈ E₁ <;> by_cases h6 : ω ∈ E₂ <;> simp [h5, h6]
  have e1 : χ' + ψ = χ := sub_add_cancel _ _
  have e2 : (χ' + t • lap θ) + ψ = χ + t • lap θ := by rw [add_right_comm, e1]
  have f := d t χ' hres
  have e3 : (N22_1Fin.lapT (U := ⊤) θ : PlaneTest) = lap θ := rfl
  rw [e3, key _ (resonant_dir hres t θ), key χ' hres, e1, e2] at f
  rw [f, ← e1, fac_add hψ0]
  rfl

end CriticalFK.P1208
