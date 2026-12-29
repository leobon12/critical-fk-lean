import CriticalFK.P1208Core
import CriticalFK.P1208Defs
import CriticalFK.P201Window

/-! P1208: the experiment has fresh directions in the intersection of the two sides. -/
noncomputable section
set_option autoImplicit false
open MeasureTheory ProbabilityTheory Set Filter Topology TopologicalSpace
open IGBlueprint LQGMetric LQGMetric.MarkovZB IGBlueprint.Lib
open scoped Real ENNReal InnerProductSpace
namespace CriticalFK.P1208
open S10 P1180 P801 P1065

/-- The integer shift read from the two lifts at one test of mass one. -/
def sh (r : ℝ) (φ₀ : PlaneTest) {Ω : Type} (K K' : Ω → PlaneField) (ω : Ω) : ℤ :=
  round ((K ω φ₀ - K' ω φ₀) / r)

theorem sh_eq {r : ℝ} (hr : 0 < r) {φ₀ : PlaneTest} (hm : mass φ₀ = 1) {Ω : Type}
    {K K' : Ω → PlaneField} {ω : Ω} {n : ℤ} (h : K ω = shift (K' ω) ((n : ℝ) * r)) :
    sh r φ₀ K K' ω = n := by
  have : (K ω φ₀ - K' ω φ₀) / r = n := by
    rw [h, N25_2Pin.shift_apply, hm]; field_simp; ring
  rw [sh, this, round_intCast]

theorem meas_sh {Ω : Type} (r : ℝ) (φ₀ : PlaneTest) (K K' : Ω → PlaneField) :
    Measurable[MeasurableSpace.comap (fun ω => K ω φ₀) inferInstance ⊔
      MeasurableSpace.comap (fun ω => K' ω φ₀) inferInstance] (sh r φ₀ K K') := by
  let m : MeasurableSpace Ω := MeasurableSpace.comap (fun ω => K ω φ₀) inferInstance ⊔
      MeasurableSpace.comap (fun ω => K' ω φ₀) inferInstance
  have h1 : Measurable fun ω => K ω φ₀ := (comap_measurable _).mono le_sup_left le_rfl
  have h2 : Measurable fun ω => K' ω φ₀ := (comap_measurable _).mono le_sup_right le_rfl
  have h3 : Measurable fun ω => ⌊(K ω φ₀ - K' ω φ₀) / r + 1 / 2⌋ :=
    Int.measurable_floor.comp (((h1.sub h2).div_const r).add_const _)
  have e : sh r φ₀ K K' = fun ω => ⌊(K ω φ₀ - K' ω φ₀) / r + 1 / 2⌋ := funext fun ω => round_eq _
  rw [e]; exact h3

theorem fresh_congr {Ω : Type} [mΩ : MeasurableSpace Ω] {P : Measure Ω} {K : Ω → PlaneField}
    {θ : Dir} {ξ ξ' : Ω → ℂ} (h : ξ =ᵐ[P] ξ') (hf : Fresh P K θ ξ) : Fresh P K θ ξ' := by
  intro t χ
  have e : ∀ φ : PlaneTest, ∫ ω, ξ' ω * cis (K ω φ) ∂P = ∫ ω, ξ ω * cis (K ω φ) ∂P := fun φ =>
    integral_congr_ae (h.mono fun ω hω => by simp only [hω])
  rw [e, e]; exact hf t χ

theorem freshOn_two {Ω : Type} {base child 𝒪 : MeasurableSpace Ω} [mΩ : MeasurableSpace Ω]
    {M : Measure Ω} [IsProbabilityMeasure M] {r : ℝ} (hr : 0 < r) {K K' g₁ g₂ : Ω → PlaneField}
    {U V : Ω → Window} {G A : Set Ω} {n : Ω → ℤ} {c₁ c₂ : Ω → ℝ} (h0 : M A ≠ 0)
    (hA : MeasurableSet[base] A) (hbase : base ≤ child) (hchild : child ≤ mΩ)
    (hn : Measurable n)
    (hlaw : M.map (fun ω => (reduceField r (K ω) : WPField r)) = wpField r)
    (hlift : ∀ᵐ ω ∂M, K ω = shift (K' ω) ((n ω : ℝ) * r))
    (F₁ : FullRecord base (ProbabilityTheory.cond M A) ⊤ K g₁ U)
    (F₂ : FullRecordOn 𝒪 M ⊤ G K' g₂ V)
    (m₁ : ∀ᵐ ω ∂ProbabilityTheory.cond M A, ZBAdmissible (U ω) ∧
      ∀ φ : PlaneTest, tsupport φ ⊆ points (U ω) → g₁ ω φ = c₁ ω * mass φ)
    (m₂ : ∀ᵐ ω ∂M, ω ∈ G → ZBAdmissible (V ω) ∧
      ∀ φ : PlaneTest, tsupport φ ⊆ points (V ω) → g₂ ω φ = c₂ ω * mass φ)
    (hci : CondIndepEv (MeasurableSpace.comap (fun ω => (reduceField r (K ω) : WPField r))
      inferInstance) (child ⊔ MeasurableSpace.comap K inferInstance)
      (𝒪 ⊔ MeasurableSpace.comap K' inferInstance) M) :
    FreshOn ((base ⊔ 𝒪) ⊔ MeasurableSpace.comap n inferInstance) (ProbabilityTheory.cond M A) K G
      (fun ω => U ω ⊓ V ω) := by
  have hb0 : base ≤ mΩ := hbase.trans hchild
  have h𝒥 : (base ⊔ 𝒪) ⊔ MeasurableSpace.comap n inferInstance ≤ mΩ :=
    sup_le (sup_le hb0 F₂.le) hn.comap_le
  have hAm := hb0 _ hA
  have hPA : ∀ᵐ ω ∂ProbabilityTheory.cond M A, ω ∈ A := ae_cond_mem hAm
  have : IsProbabilityMeasure (ProbabilityTheory.cond M A) := cond_isProbabilityMeasure h0
  have h𝒜 : child ⊔ MeasurableSpace.comap K inferInstance ≤ mΩ := sup_le hchild F₁.hm.comap_le
  have hℬ : 𝒪 ⊔ MeasurableSpace.comap K' inferInstance ≤ mΩ := sup_le F₂.le F₂.hm.comap_le
  refine ⟨h𝒥, F₁.hm, ?_, ?_, ?_, ?_⟩
  · exact ((le_sup_right : 𝒪 ≤ base ⊔ 𝒪).trans le_sup_left) _ F₂.success
  · have h1 : Measurable[(base ⊔ 𝒪) ⊔ MeasurableSpace.comap n inferInstance] fun ω => (U ω, V ω) :=
      Measurable.prodMk (F₁.om.mono (le_sup_left.trans le_sup_left) le_rfl)
        (F₂.om.mono (le_sup_right.trans le_sup_left) le_rfl)
    exact P201.meas_inf.comp h1
  · filter_upwards [m₁] with ω h1 _
    exact N26_1Fin.adm_mono h1.1 inf_le_left
  intro θ S hS hSG hSW
  let Q : Set Window := {B | tsupport θ.1 ⊆ points B}
  have hQ : MeasurableSet Q := P211.meas_sub_window θ.2.2.1.isCompact
  let D₁ : Set Ω := A ∩ U ⁻¹' Q
  let D₂ : Set Ω := G ∩ V ⁻¹' Q
  have hD₁ : MeasurableSet[base] D₁ := hA.inter (F₁.om hQ)
  have hD₂ : MeasurableSet[𝒪] D₂ := F₂.success.inter (F₂.om hQ)
  have hD : MeasurableSet (D₁ ∩ D₂) := (hb0 _ hD₁).inter (F₂.le _ hD₂)
  have hSm := h𝒥 _ hS
  have hSA : S ∩ (D₁ ∩ D₂) = S ∩ A := by
    ext ω
    refine ⟨fun h => ⟨h.1, h.2.1.1⟩, fun h => ⟨h.1, ⟨h.2, ?_⟩, hSG h.1, ?_⟩⟩
    · exact fun z hz => (hSW ω h.1 hz).1
    · exact fun z hz => (hSW ω h.1 hz).2
  have hcong : ((S ∩ A).indicator fun _ => (1 : ℂ)) =ᵐ[ProbabilityTheory.cond M A]
      S.indicator fun _ => 1 := by
    filter_upwards [hPA] with ω hω
    by_cases h : ω ∈ S
    · rw [indicator_of_mem h, indicator_of_mem (show ω ∈ S ∩ A from ⟨h, hω⟩)]
    · rw [indicator_of_notMem h, indicator_of_notMem fun h' => h h'.1]
  refine fresh_congr hcong ((fresh_cond (hSm.inter hAm) inter_subset_right h0).2 ?_)
  -- now under `M`
  have hd : ∀ t χ, Integrable (defect K θ t χ) M := fun t χ => by
    simpa using defect_int F₁.hm (integrable_const (1 : ℂ)) θ t χ
  rw [fresh_iff F₁.hm ((integrable_const (1 : ℂ)).indicator (hSm.inter hAm))]
  intro t χ
  obtain ⟨φ₀, hm, hz⟩ := exists_unit_away θ
  have hs' := meas_sh r φ₀ K K'
  have key := zero_sup (M := M) (sup_le hb0 F₂.le) hn.comap_le ((hd t χ).indicator hD)
    (fun b N' hb hN' => ?_) S hS
  · rw [setIntegral_indicator hD, hSA, ← integral_indicator (hSm.inter hAm)] at key
    rw [← key]
    refine integral_congr_ae (ae_of_all _ fun ω => ?_)
    by_cases h : ω ∈ S ∩ A <;> simp only [indicator_of_mem, indicator_of_notMem, h, one_mul,
      zero_mul, not_false_eq_true]
  · obtain ⟨N, hN, rfl⟩ := hN'
    have hNm : MeasurableSet (n ⁻¹' N) := hn hN
    have k2 := zero_sup (M := M) hb0 F₂.le (((hd t χ).indicator hD).indicator hNm)
      (fun E₁ E₂ hE₁ hE₂ => ?_) b hb
    · rwa [setIntegral_indicator hNm] at k2
    · rw [setIntegral_indicator hNm, setIntegral_indicator hD]
      have e1 : ((E₁ ∩ E₂) ∩ n ⁻¹' N) ∩ (D₁ ∩ D₂) = ((E₁ ∩ D₁) ∩ (E₂ ∩ D₂)) ∩ n ⁻¹' N := by
        ext ω; simp only [mem_inter_iff]; tauto
      have e2 : (((E₁ ∩ D₁) ∩ (E₂ ∩ D₂)) ∩ n ⁻¹' N : Set Ω) =ᵐ[M]
          (((E₁ ∩ D₁) ∩ (E₂ ∩ D₂)) ∩ sh r φ₀ K K' ⁻¹' N : Set Ω) := by
        filter_upwards [hlift] with ω hω
        have h5 := sh_eq hr hm hω
        refine propext (and_congr_right fun _ => ?_)
        show n ω ∈ N ↔ sh r φ₀ K K' ω ∈ N
        rw [h5]
      rw [e1, setIntegral_congr_set e2]
      have hE₁' : MeasurableSet[base] (E₁ ∩ D₁) := hE₁.inter hD₁
      have hE₂' : MeasurableSet[𝒪] (E₂ ∩ D₂) := hE₂.inter hD₂
      have f1 : Fresh M K θ ((E₁ ∩ D₁).indicator fun _ => 1) := by
        refine (fresh_cond (hb0 _ hE₁') (fun ω h => h.2.1) h0).1 ?_
        refine fresh_of_record (c := c₁) (hb0 _ hE₁') (fun φ => F₁.cond _ hE₁' φ) ?_
        filter_upwards [m₁] with ω h hω
        exact ⟨h.1, hω.2.2, h.2⟩
      have f2 : Fresh M K' θ ((E₂ ∩ D₂).indicator fun _ => 1) := by
        refine fresh_of_record (c := c₂) (F₂.le _ hE₂')
          (fun φ => F₂.cond _ hE₂' (fun ω h => h.2.1) φ) ?_
        filter_upwards [m₂] with ω h hω
        exact ⟨(h hω.2.1).1, hω.2.2, (h hω.2.1).2⟩
      refine fresh_core hr hlaw ?_ h𝒜 hℬ
        ((comap_measurable K).mono le_sup_right le_rfl)
        ((comap_measurable K').mono le_sup_right le_rfl) hci
        ((hbase.trans le_sup_left) _ hE₁') ((le_sup_left : 𝒪 ≤ _) _ hE₂') f1 f2 hz t χ (hs' hN)
      filter_upwards [hlift] with ω hω
      rw [hω]
      exact N28_4Fin.reduce_shift_int r (K' ω) (n ω)

end CriticalFK.P1208
