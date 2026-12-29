import CriticalFK.P1316Records
import CriticalFK.P1316End

/-! P1316: union record, reduced to two independent scalar/Fourier lemmas.
Supporting proofs are in `P1316Kernel`, `P1316Records`, and `P1316End`. -/
noncomputable section
set_option autoImplicit false
open Set Filter Topology MeasureTheory ProbabilityTheory IGBlueprint
open LQGMetric LQGMetric.MarkovZB IGBlueprint.Lib
open scoped Classical ENNReal
namespace CriticalFK.P1316
open S10 P801 P1065 P1180 P1208

/-- SCALAR MULTIPLICATION. Use Fourier uniqueness (`P1208.kill_one`) to show that the
conditional expectation of `1_E` given `J ⊔ comap X` equals that given `J`, when the
scalar characters of both `univ` and `E` have the same factor. Do this for `E` and `F`;
their conditional independence gives the product of the two `J`-measurable conditional
probabilities. Pull that bounded product through the character identity for `univ`
(`P1155.pull`, `P1208.int_condExp`, `P1208.condExp_ind`). -/
def Gap1 : Prop := ∀ (Ω : Type) (J mΩ : MeasurableSpace Ω) (P : Measure Ω),
  IsProbabilityMeasure P → ∀ (X : Ω → ℝ) (c : ℝ → ℂ)
    (E F : Set Ω), J ≤ mΩ → Measurable X → MeasurableSet E → MeasurableSet F →
    ScalarChars J P X c Set.univ → ScalarChars J P X c E → ScalarChars J P X c F →
    P⟦E ∩ F | J ⊔ MeasurableSpace.comap X inferInstance⟧ =ᵐ[P]
      P⟦E | J ⊔ MeasurableSpace.comap X inferInstance⟧ *
        P⟦F | J ⊔ MeasurableSpace.comap X inferInstance⟧ →
    ScalarChars J P X c (E ∩ F)

/-- DIRECTIONAL FOURIER DECOMPOSITION. Subtract
`((∫ φ θ) / gradEnergy θ) • lap θ` from each test: the remainder is transverse and
the field is reconstructed from it and `K (lap θ)`. For zero energy, `θ = 0`.
Extend the fresh identity on base events to transverse events by `P1155.kill` and
`P1208.zero_sup`; the reverse direction is the same linear decomposition of a test.
Use `P1208.green_add_lap`, `N25_1Fin.norm_gd_sq` and `inner_pr_gd` for the pairing.
This has no conditional independence input. -/
def Gap2 : Prop := ∀ (Ω : Type) (base mΩ : MeasurableSpace Ω) (P : Measure Ω),
  IsProbabilityMeasure P → ∀ (K : Ω → PlaneField) (θ : Dir),
    base ≤ mΩ → Measurable K →
    (base ⊔ transverse K θ) ⊔ MeasurableSpace.comap (fun ω => K ω (lap θ)) inferInstance =
      MeasurableSpace.comap K inferInstance ⊔ base ∧
    ∀ E : Set Ω, MeasurableSet E →
      ((∀ B, MeasurableSet[base] B → Fresh P K θ ((B ∩ E).indicator fun _ => 1)) ↔
        ScalarChars (base ⊔ transverse K θ) P (fun ω => K ω (lap θ))
          (fun t => fac θ t 0) E)

/-- The two independent analytic pieces give multiplication of fresh weights. -/
theorem fresh_inter_plan (h1 : Gap1) (h2 : Gap2)
    {Ω : Type} {base : MeasurableSpace Ω} [mΩ : MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {K : Ω → PlaneField} {θ : Dir} {E F : Set Ω}
    (hb : base ≤ mΩ) (hK : Measurable K) (hE : MeasurableSet E) (hF : MeasurableSet F)
    (h0 : ∀ B, MeasurableSet[base] B → Fresh P K θ (B.indicator fun _ => 1))
    (he : ∀ B, MeasurableSet[base] B → Fresh P K θ ((B ∩ E).indicator fun _ => 1))
    (hf : ∀ B, MeasurableSet[base] B → Fresh P K θ ((B ∩ F).indicator fun _ => 1))
    (hi : P⟦E ∩ F | MeasurableSpace.comap K inferInstance ⊔ base⟧ =ᵐ[P]
      P⟦E | MeasurableSpace.comap K inferInstance ⊔ base⟧ *
        P⟦F | MeasurableSpace.comap K inferInstance ⊔ base⟧) :
    Fresh P K θ ((E ∩ F).indicator fun _ => 1) := by
  obtain ⟨heq, hc⟩ := h2 Ω base mΩ P inferInstance K θ hb hK
  have hu : ScalarChars (base ⊔ transverse K θ) P (fun ω => K ω (lap θ))
      (fun t => fac θ t 0) Set.univ := (hc _ MeasurableSet.univ).1 (by simpa using h0)
  have hh := h1 Ω (base ⊔ transverse K θ) mΩ P inferInstance
    (fun ω => K ω (lap θ)) (fun t => fac θ t 0) E F
    (sup_le hb (transverse_le hK θ)) ((measurable_distOn_apply _).comp hK) hE hF
    hu ((hc E hE).1 he) ((hc F hF).1 hf) (by rwa [heq])
  simpa using (hc (E ∩ F) (hE.inter hF)).2 hh Set.univ MeasurableSet.univ

theorem fresh_null {Ω : Type} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {K : Ω → PlaneField} {θ : Dir} {E : Set Ω} (hE : P E = 0) :
    Fresh P K θ (E.indicator fun _ => 1) := by
  have hn : ∀ᵐ ω ∂P, ω ∉ E := by simpa only [ae_iff, not_not, ofPred_mem_eq] using hE
  refine fresh_congr (ξ := fun _ => 0) ?_ (fun t χ => by simp)
  filter_upwards [hn] with ω hω
  simp [hω]

theorem localized_inter_plan (h1 : Gap1) (h2 : Gap2)
    {d : Overlap} {P : Measure d.Ω} {ℛ : MeasurableSpace d.Ω}
    {g : d.Ω → PlaneField} {v : d.Ω → ℂ → ℝ} (H : IsMeeting d P ℛ g v)
    {θ : Dir} {D E F : Set d.Ω} (hD : MeasurableSet[d.base] D)
    (hsD : ∀ ω ∈ D, tsupport θ.1 ⊆ points (d.U ω))
    (hE : MeasurableSet[d.child] E) (hF : MeasurableSet[ℛ] F)
    (hED : E ⊆ D) (hFD : F ⊆ D) (hFG : F ⊆ d.G)
    (hsE : ∀ ω ∈ E, tsupport θ.1 ⊆ points (d.childOpen ω))
    (hsF : ∀ ω ∈ F, tsupport θ.1 ⊆ points (d.U ω ⊓ d.V ω)) :
    Fresh (mΩ := d.mΩ) P d.K θ ((E ∩ F).indicator fun _ => 1) := by
  let : MeasurableSpace d.Ω := d.mΩ
  have := H.isBase.probability
  have hb := H.isBase.full_base.le
  have he := H.isBase.full_child.le
  have hf := H.full.le
  have hd := hb _ hD
  have hEm := he _ hE
  have hFm := hf _ hF
  by_cases hzero : P D = 0
  · exact fresh_null (measure_mono_null (inter_subset_left.trans hED) hzero)
  have : IsProbabilityMeasure (ProbabilityTheory.cond P D) := cond_isProbabilityMeasure hzero
  have h0 : ∀ B, MeasurableSet[d.base] B →
      Fresh (ProbabilityTheory.cond P D) d.K θ (B.indicator fun _ => 1) := by
    intro B hB
    have hh := (fresh_cond ((hb _ hB).inter hd) inter_subset_right hzero).2
      (base_fresh H.isBase (hB.inter hD) (fun ω hω => hsD ω hω.2))
    refine fresh_congr ?_ hh
    filter_upwards [ae_cond_mem hd] with ω hω
    by_cases hBω : ω ∈ B <;> simp [hBω, hω]
  have hEe : ∀ B, MeasurableSet[d.base] B →
      Fresh (ProbabilityTheory.cond P D) d.K θ ((B ∩ E).indicator fun _ => 1) := by
    intro B hB
    refine (fresh_cond ((hb _ hB).inter hEm) (inter_subset_right.trans hED) hzero).2 ?_
    exact child_fresh H.isBase ((H.isBase.base_le _ hB).inter hE)
      (fun ω hω => hsE ω hω.2)
  have hFf : ∀ B, MeasurableSet[d.base] B →
      Fresh (ProbabilityTheory.cond P D) d.K θ ((B ∩ F).indicator fun _ => 1) := by
    intro B hB
    refine (fresh_cond ((hb _ hB).inter hFm) (inter_subset_right.trans hFD) hzero).2 ?_
    exact meeting_fresh H ((H.base_le _ hB).inter hF) (inter_subset_right.trans hFG)
      (fun ω hω => hsF ω hω.2)
  have hci := ci_cond (sup_le H.full.hm.comap_le hb) he hf H.independent
    ((le_sup_right : d.base ≤ MeasurableSpace.comap d.K inferInstance ⊔ d.base) _ hD)
  exact (fresh_cond (hEm.inter hFm) (inter_subset_left.trans hED) hzero).1
    (fresh_inter_plan h1 h2 hb H.full.hm hEm hFm h0 hEe hFf (hci E F hE hF))

theorem union_fresh_plan (h1 : Gap1) (h2 : Gap2)
    {d : Overlap} {P : Measure d.Ω} {ℛ : MeasurableSpace d.Ω}
    {g : d.Ω → PlaneField} {v : d.Ω → ℂ → ℝ} (H : IsMeeting d P ℛ g v) :
    FreshOn (mΩ := d.mΩ) (d.child ⊔ ℛ) P d.K d.G
      (fun ω => d.childOpen ω ⊓ d.V ω) := by
  let : MeasurableSpace d.Ω := d.mΩ
  have := H.isBase.probability
  have hb := H.isBase.full_base.le
  have he := H.isBase.full_child.le
  have hf := H.full.le
  have hJ : d.child ⊔ ℛ ≤ d.mΩ := sup_le he hf
  have mV : Measurable[ℛ] d.V := (P206.measurable_sideWindow d.oside).comp H.measurable_other
  refine ⟨hJ, H.full.hm, (le_sup_right : ℛ ≤ d.child ⊔ ℛ) _ H.full.success, ?_, ?_, ?_⟩
  · exact P201.meas_inf.comp ((H.isBase.full_child.om.mono le_sup_left le_rfl).prodMk
      (mV.mono le_sup_right le_rfl))
  · filter_upwards [base_admissible H.isBase, child_le_base H.isBase] with ω ha hl _
    exact N26_1Fin.adm_mono ha (inf_le_left.trans hl)
  intro θ S hS hSG hSW
  let Q : Set Window := {W | tsupport θ.1 ⊆ points W}
  have hQ : MeasurableSet Q := P211.meas_sub_window θ.2.2.1.isCompact
  let D : Set d.Ω := d.U ⁻¹' Q
  let D₁ : Set d.Ω := D ∩ d.childOpen ⁻¹' Q
  let D₂ : Set d.Ω := d.G ∩ (fun ω => d.U ω ⊓ d.V ω) ⁻¹' Q
  have hD : MeasurableSet[d.base] D := H.isBase.full_base.om hQ
  have hD₁ : MeasurableSet[d.child] D₁ :=
    (H.isBase.base_le _ hD).inter (H.isBase.full_child.om hQ)
  have hD₂ : MeasurableSet[ℛ] D₂ := H.full.success.inter (H.full.om hQ)
  have hDm : MeasurableSet (D₁ ∩ D₂) := (he _ hD₁).inter (hf _ hD₂)
  have hSm := hJ _ hS
  have hcong : ((S ∩ (D₁ ∩ D₂)).indicator fun _ => (1 : ℂ)) =ᵐ[P]
      S.indicator fun _ => 1 := by
    filter_upwards [child_le_base H.isBase] with ω hl
    by_cases hω : ω ∈ S
    · have hc : tsupport θ.1 ⊆ points (d.childOpen ω) := fun z hz => (hSW ω hω hz).1
      have hu : tsupport θ.1 ⊆ points (d.U ω) := hc.trans hl
      have hv : tsupport θ.1 ⊆ points (d.U ω ⊓ d.V ω) := fun z hz =>
        ⟨hu hz, (hSW ω hω hz).2⟩
      have hωD : ω ∈ D₁ ∩ D₂ := ⟨⟨hu, hc⟩, hSG hω, hv⟩
      simp [hω, hωD]
    · simp [hω]
  refine fresh_congr hcong ?_
  have hK := H.full.hm
  rw [fresh_iff hK ((integrable_const (1 : ℂ)).indicator (hSm.inter hDm))]
  intro t χ
  have hi : Integrable (defect d.K θ t χ) P := by
    simpa using defect_int hK (integrable_const (1 : ℂ)) θ t χ
  have hz := zero_sup he hf (hi.indicator hDm) (fun E F hE hF => ?_) S hS
  · rw [setIntegral_indicator hDm, ← integral_indicator (hSm.inter hDm)] at hz
    rw [← hz]
    refine integral_congr_ae (ae_of_all _ fun ω => ?_)
    by_cases hω : ω ∈ S ∩ (D₁ ∩ D₂) <;> simp [hω]
  · rw [setIntegral_indicator hDm]
    have hiE : MeasurableSet[d.child] (E ∩ D₁) := hE.inter hD₁
    have hiF : MeasurableSet[ℛ] (F ∩ D₂) := hF.inter hD₂
    have fr := localized_inter_plan h1 h2 H hD (fun _ hω => hω) hiE hiF
      (fun _ hω => hω.2.1) (fun ω hω z hz => (hω.2.2 hz).1)
      (fun _ hω => hω.2.1) (fun _ hω => hω.2.2) (fun _ hω => hω.2.2)
    have hh := (fresh_iff hK ((integrable_const (1 : ℂ)).indicator
      ((he _ hiE).inter (hf _ hiF))) θ).1 fr t χ
    have heq : (E ∩ F) ∩ (D₁ ∩ D₂) = (E ∩ D₁) ∩ (F ∩ D₂) := by
      ext ω; simp only [mem_inter_iff]; tauto
    rw [heq, ← integral_indicator ((he _ hiE).inter (hf _ hiF)), ← hh]
    refine integral_congr_ae (ae_of_all _ fun ω => ?_)
    by_cases hω : ω ∈ (E ∩ D₁) ∩ (F ∩ D₂) <;> simp [hω]


/-- Assembly of the requested union record from the two independent analytic pieces. -/
theorem Gap1_plan (h1 : Gap1) (h2 : Gap2) : CriticalFK.P1246.Gap1 := by
  intro d P ℛ g v H
  exact union_of_fresh H (union_fresh_plan h1 h2 H)

#print axioms Gap1_plan

end CriticalFK.P1316
