import CriticalFK.P51Geometry
import CriticalFK.P51Gaussian
import CriticalFK.P53PinnedLaws
import CriticalFK.P50Pins

noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped ENNReal NNReal Classical
namespace CriticalFK.P51
open S01

theorem invariant_slab_reader {P : Measure CylinderField} (H : FiniteSlabAC P)
    {A : Window} (hc : IsCompact (closure (points A)))
    (hA : closure (points A) ⊆ points deletedPlane) (hne : (points A).Nonempty)
    {Y : Type} [MeasurableSpace Y] {F : Fld A → Y} (hm : Measurable F)
    (hs : ∀ h c, F (shift h c) = F h) :
    P.map (fun h => F (restrictField A h)) ≪
      wholePlaneLaw.map (fun h => F (restrictField A h)) := by
  have h := (H.2 1 (fun _ => A) (fun _ => unitTest A)
    (fun _ => ⟨hc, hA, Lib.N25_2Pin.mass_unitTest hne⟩)).2
  have he := h.map (show Measurable (fun x : Fin 1 → Fld A => F (x 0)) from
    hm.comp (measurable_pi_apply 0))
  have hm0 : Measurable (fun x : Fin 1 → Fld A => F (x 0)) := hm.comp (measurable_pi_apply 0)
  rw [Measure.map_map hm0
    (P50.measurable_jointPin (fun _ : Fin 1 => A) (fun _ => unitTest A) (fun _ => subset_closure.trans hA)),
    Measure.map_map hm0
      (P50.measurable_jointPin (fun _ : Fin 1 => A) (fun _ => unitTest A) (fun _ => le_top))] at he
  simpa only [Function.comp_def, jointPin, pin, hs] using he

theorem localAC_pin {A : Window} {P : Measure (Fld A)} (H : LocalAC A P)
    (ρ : Test A) : LocalAC A (P.map (pin ρ)) := by
  obtain ⟨V, σ, hc, hv⟩ := H
  refine ⟨V, σ, hc, fun n hn => ?_⟩
  obtain ⟨h, hm⟩ := hv n hn
  refine ⟨⟨h.1, h.2.1, ?_⟩, hm⟩
  rw [Measure.map_map hm (P50.measurable_pin ρ)]
  simpa only [Function.comp_def, P54.pin_restrict_pin h.1 ρ (σ n) h.2.1] using h.2.2

theorem map_pi_option {ι : Type} [Fintype ι] {Y : Option ι → Type}
    [∀ i, MeasurableSpace (Y i)] (P : ∀ i, Measure (Y i))
    [∀ i, SigmaFinite (P i)] :
    (Measure.pi P).map (fun x => (x none, fun i => x (some i))) =
      (P none).prod (Measure.pi (fun i => P (some i))) := by
  let e := MeasurableEquiv.piOptionEquivProd Y
  rw [← Measure.pi_map_piOptionEquivProd P]
  rw [Measure.map_map ((measurable_pi_apply none).prodMk
    (measurable_pi_iff.mpr fun i => measurable_pi_apply (some i))) e.symm.measurable]
  change ((Measure.pi fun i => P (some i)).prod (P none)).map Prod.swap = _
  exact Measure.prod_swap

theorem separated_pinned_law {k m : ℕ} (hk : 1 ≤ k)
    {U : Fin k → Set ℂ} {D : Fin k → Window} {V : Fin m → Window}
    (hs : SeparatedPatches U D V) (hne : ∀ i, (points (D i)).Nonempty)
    (ρ : ∀ j, Test (V j)) (hρ : ∀ j, (∫ z : ℂ, ρ j z) = 1)
    {P : Measure CylinderField} (H : FiniteSlabAC P) :
    ∃ (R : Measure (∀ j, Fld (V j))) (Q : ∀ i, Measure (Fld (D i))),
      IsProbabilityMeasure R ∧ (∀ i, IsProbabilityMeasure (Q i)) ∧
      (∀ i, LocalAC (D i) (Q i)) ∧ R ≪ observationReference V ρ ∧
      P.map (fun h => (jointPin V ρ h,
        fun i => pin (unitTest (D i)) (restrictField (D i) h))) ≪ R.prod (Measure.pi Q) := by
  let A : Option (Fin k) → Window := fun i => i.elim (⨆ j, V j) D
  obtain ⟨hc, ha, hd⟩ := separated_family hs
  change (∀ i, IsCompact (closure (points (A i)))) at hc
  change (∀ i, closure (points (A i)) ⊆ points deletedPlane) at ha
  obtain ⟨W, hW, hb, hdis⟩ := disjoint_buffers A hc hd
  have hAW (i) : A i ≤ W i := subset_closure.trans (hW i).2
  have hDA (i : Fin k) : D i ≤ ⨆ j, A j := le_iSup A (some i)
  have hV (j) : V j ≤ A none := le_iSup V j
  let i₀ : Fin k := ⟨0, hk⟩
  have hAn : (points (⨆ i, A i)).Nonempty := (hne i₀).mono (hDA i₀)
  have hWn : (points (⨆ i, W i)).Nonempty := hAn.mono (show (⨆ i, A i) ≤ ⨆ i, W i from iSup_mono hAW)
  let Y : Option (Fin k) → Type := fun i => i.elim (∀ j, Fld (V j)) (fun i => Fld (D i))
  letI (i : Option (Fin k)) : MeasurableSpace (Y i) := by cases i <;> dsimp [Y] <;> infer_instance
  let F : ∀ i, Fld (A i) → Y i := fun i => match i with
    | none => jointPin V ρ
    | some i => pin (unitTest (D i))
  have hF : ∀ i, Measurable (F i) := by
    intro i
    cases i with
    | none => exact P50.measurable_jointPin V ρ hV
    | some i => exact P50.measurable_pin _
  have hFs : ∀ i h c, F i (shift h c) = F i h := by
    intro i h c
    cases i with
    | none => exact P50.jointPin_shift V ρ hV hρ h c
    | some i => exact P50.pin_shift _ (Lib.N25_2Pin.mass_unitTest (hne i)) h c
  let T (i) : Measure (Y i) := (gffLaw (W i) 0).map
    (fun h => F i (restrictField (A i) h))
  letI : ∀ i, IsProbabilityMeasure (gffLaw (W i) 0) := fun i =>
    Lib.N25_2.isProbabilityMeasure_gffLaw
      (LQGMetric.zbAdmissible_of_isBounded (hb.subset (le_iSup W i))) locallyIntegrableOn_zero
  have hT (i) : Measurable (fun h : Fld (W i) => F i (restrictField (A i) h)) :=
    (hF i).comp (Lib.N2_3R.measurable_restrictField (hAW i))
  letI : ∀ i, IsProbabilityMeasure (T i) := fun i =>
    (Measure.isProbabilityMeasure_map_iff (hT i).aemeasurable).mpr inferInstance
  letI := P53.wholePlane_probability
  have he := invariant_joint_equiv_product W A hb hWn hdis
    (insideCompactly_union A W hW) hAW P40.wholePlaneLaw_normalized.1 F hF hFs
  simp only [id_eq, ← Lib.N25_2.restrictField_eq le_top,
    ← Lib.N25_2.restrictField_eq (hAW _)] at he
  change Equivalent (wholePlaneLaw.map (fun h i => F i (restrictField (A i) h)))
    (Measure.pi T) at he
  let J {B : Window} (hB : ∀ i, A i ≤ B) (h : Fld B) : ∀ i, Y i :=
    fun i => F i (restrictField (A i) h)
  have hJ {B : Window} (hB : ∀ i, A i ≤ B) : Measurable (J hB) :=
    measurable_pi_iff.mpr fun i => (hF i).comp (Lib.N2_3R.measurable_restrictField (hB i))
  have hJs (h : Fld (⨆ i, A i)) c : J (le_iSup A) (shift h c) = J (le_iSup A) h := by
    funext i
    dsimp [J]
    rw [P50.restrict_shift (le_iSup A i), hFs]
  have hp := invariant_slab_reader H (compact_union_windows A hc)
    (by rw [closure_union_windows]; exact iUnion_subset ha) hAn (hJ (le_iSup A)) hJs
  have hrest {B : Window} (hh : (⨆ i, A i) ≤ B) (h : Fld B) :
      J (le_iSup A) (restrictField (⨆ i, A i) h) = J (fun i => (le_iSup A i).trans hh) h := by
    funext i
    exact congrArg (F i) (MoT.S03S2.rest_rest (le_iSup A i) hh h)
  simp only [hrest (iSup_le fun i => subset_closure.trans (ha i)), hrest le_top] at hp
  have hp' := hp.trans he.1
  let split (x : ∀ i, Y i) := (x none, fun i => x (some i))
  have hsplit : Measurable split := (measurable_pi_apply none).prodMk
    (measurable_pi_iff.mpr fun i => measurable_pi_apply (some i))
  have hr {B : Window} (hB : ∀ i, A i ≤ B) (h : Fld B) :
      split (J hB h) = (jointPin V ρ h,
        fun i => pin (unitTest (D i)) (restrictField (D i) h)) := by
    apply Prod.ext
    · funext j
      exact congrArg (pin (ρ j)) (MoT.S03S2.rest_rest (hV j) (hB none) h)
    · rfl
  have hp'' := hp'.map hsplit
  rw [Measure.map_map hsplit (hJ (fun i => subset_closure.trans (ha i))), map_pi_option T] at hp''
  simp only [Function.comp_def] at hp''
  simp_rw [hr (fun i => subset_closure.trans (ha i))] at hp''
  have he' := he.2.map hsplit
  rw [map_pi_option T, Measure.map_map hsplit (hJ (fun _ => le_top))] at he'
  simp only [Function.comp_def, hr] at he'
  change (T none).prod (Measure.pi (fun i => T (some i))) ≪
    wholePlaneLaw.map (fun h => (jointPin V ρ h, fun i => pin (unitTest (D i))
      (restrictField (D i) h))) at he'
  have hmFull : Measurable (fun h : PlaneField => (jointPin V ρ h,
      fun i => pin (unitTest (D i)) (restrictField (D i) h))) :=
    (P50.measurable_jointPin V ρ (fun _ => le_top)).prodMk
      (measurable_pi_iff.mpr fun i => P50.measurable_pin_restrict (show D i ≤ ⊤ from le_top) (unitTest (D i)))
  have hf := he'.map measurable_fst
  rw [Measure.map_fst_prod, measure_univ, one_smul] at hf
  erw [Measure.map_map measurable_fst hmFull] at hf
  refine ⟨T none, fun i => T (some i), (inferInstance : ∀ i, IsProbabilityMeasure (T i)) none,
    fun i => (inferInstance : ∀ i, IsProbabilityMeasure (T i)) (some i), ?_, hf, hp''⟩
  intro i
  have hg : Greenian (W (some i)) := ⟨(hne i).mono (hAW (some i)),
    LQGMetric.zbAdmissible_of_isBounded (hb.subset (le_iSup W (some i)))⟩
  have hl := localAC_pin (P54.localAC_restrict (P53.gff_localAC hg)
    (D i) (hAW (some i))) (unitTest (D i))
  have hmR : Measurable (restrictField (D i) : Fld (W (some i)) → Fld (D i)) :=
    Lib.N2_3R.measurable_restrictField (hAW (some i))
  rw [Measure.map_map (P50.measurable_pin (unitTest (D i))) hmR] at hl
  exact hl

end CriticalFK.P51
