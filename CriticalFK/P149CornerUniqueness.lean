import CriticalFK.P145Polarity
import Mathlib.MeasureTheory.Measure.Typeclasses.Finite

/-! Surviving-prefix laws determine a path law when the path is zero from
its recorded lifetime onward. No topology on the full function space is
used: the proof identifies the coordinate sigma algebra by a pi system. -/

noncomputable section
open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal Classical
namespace CriticalFK.P149
open S07

def survivingCylinder (G : Set CornerPath) (t : ℝ≥0) (A : Set RawPath) : Set G :=
  {v | (t : ℝ≥0∞) < v.val.1 ∧ P145.stopPath t v.val.2 ∈ A}

def survivingCylinders (G : Set CornerPath) : Set (Set G) :=
  {B | ∃ t A, MeasurableSet A ∧ B = survivingCylinder G t A}

theorem measurable_survivingCylinder (G : Set CornerPath) (t : ℝ≥0)
    {A : Set RawPath} (hA : MeasurableSet A) :
    MeasurableSet (survivingCylinder G t A) :=
  (measurableSet_lt measurable_const measurable_subtype_coe.fst).inter
    (((P145.measurable_stopPath t).comp measurable_subtype_coe.snd) hA)

theorem stopPath_stopPath {s t : ℝ≥0} (hst : s ≤ t) (w : RawPath) :
    P145.stopPath s (P145.stopPath t w) = P145.stopPath s w := by
  apply Subtype.ext
  funext r
  change w.val (min (min r s) t) = w.val (min r s)
  rw [min_eq_left ((min_le_right _ _).trans hst)]

theorem survivingCylinder_inter {G : Set CornerPath} {s t : ℝ≥0}
    (hst : s ≤ t) (A B : Set RawPath) :
    survivingCylinder G s A ∩ survivingCylinder G t B =
      survivingCylinder G t ((P145.stopPath s) ⁻¹' A ∩ B) := by
  ext v
  simp only [survivingCylinder, mem_inter_iff, mem_setOf_eq, mem_preimage,
    stopPath_stopPath hst]
  constructor
  · rintro ⟨⟨_, hA⟩, ht, hB⟩
    exact ⟨ht, hA, hB⟩
  · rintro ⟨ht, hA, hB⟩
    exact ⟨⟨(ENNReal.coe_le_coe.2 hst).trans_lt ht, hA⟩, ht, hB⟩

theorem survivingCylinders_pi (G : Set CornerPath) :
    IsPiSystem (survivingCylinders G) := by
  rintro A ⟨s, A, hA, rfl⟩ B ⟨t, B, hB, rfl⟩ _
  rcases le_total s t with hst | hts
  · exact ⟨t, _, ((P145.measurable_stopPath s) hA).inter hB,
      survivingCylinder_inter hst A B⟩
  · exact ⟨s, _, ((P145.measurable_stopPath t) hB).inter hA,
      (inter_comm _ _).trans (survivingCylinder_inter hts B A)⟩

theorem survivingCylinders_generate (G : Set CornerPath)
    (hdead : ∀ v ∈ G, ∀ t : ℝ≥0, v.1 ≤ (t : ℝ≥0∞) → v.2.val t = 0) :
    (inferInstance : MeasurableSpace G) =
      MeasurableSpace.generateFrom (survivingCylinders G) := by
  apply le_antisymm
  · let m := MeasurableSpace.generateFrom (survivingCylinders G)
    have hgen (t : ℝ≥0) (A : Set RawPath) (hA : MeasurableSet A) :
        MeasurableSet[m] (survivingCylinder G t A) :=
      MeasurableSpace.measurableSet_generateFrom ⟨t, A, hA, rfl⟩
    have hsurv (t : ℝ≥0) : MeasurableSet[m] {v : G | (t : ℝ≥0∞) < v.val.1} := by
      simpa only [survivingCylinder, mem_univ, and_true] using hgen t univ .univ
    have htime : @Measurable G ℝ≥0∞ m _ (fun v => v.val.1) := by
      apply measurable_of_Ioi
      intro r
      rcases eq_or_ne r ⊤ with rfl | hr
      · simp
      · change MeasurableSet[m] {v : G | r < v.val.1}
        simpa only [ENNReal.coe_toNNReal hr] using hsurv r.toNNReal
    have hval (t : ℝ≥0) : @Measurable G (ℝ × ℝ) m _ (fun v => v.val.2.val t) := by
      intro B hB
      have he : (fun v : G => v.val.2.val t) ⁻¹' B =
          survivingCylinder G t ((fun w : RawPath => w.val t) ⁻¹' B) ∪
            (if (0 : ℝ × ℝ) ∈ B then {v : G | (t : ℝ≥0∞) < v.val.1}ᶜ else ∅) := by
        ext v
        by_cases ht : (t : ℝ≥0∞) < v.val.1
        · simp [survivingCylinder, ht, P145.stopPath, F04.stoppedPrefix]
        · have hv := hdead v.val v.property t (le_of_not_gt ht)
          simp [survivingCylinder, ht, hv]
      rw [he]
      refine (hgen t _ (((measurable_pi_apply t).comp measurable_subtype_coe) hB)).union ?_
      split_ifs
      · exact (hsurv t).compl
      · exact .empty
    have hmap : @Measurable G CornerPath m _ Subtype.val :=
      htime.prodMk (Measurable.subtype_mk (Measurable.of_eval hval))
    exact hmap.comap_le
  · apply MeasurableSpace.generateFrom_le
    rintro A ⟨t, A, hA, rfl⟩
    exact measurable_survivingCylinder G t hA

theorem full_measurable_subset {X : Type*} [MeasurableSpace X]
    {μ : Measure X} {p : X → Prop} (h : ∀ᵐ x ∂μ, p x) :
    ∃ G : Set X, MeasurableSet G ∧ (∀ᵐ x ∂μ, x ∈ G) ∧ ∀ x ∈ G, p x := by
  obtain ⟨N, hsub, hN, hN0⟩ := exists_measurable_superset_of_null (ae_iff.1 h)
  exact ⟨Nᶜ, hN.compl, measure_eq_zero_iff_ae_notMem.1 hN0,
    fun x hx => by by_contra hp; exact hx (hsub hp)⟩

/-- Uniqueness includes the lifetime coordinate, not just the path marginal. -/
theorem cornerTransform_unique {P : Measure RawPath} {z : ℝ × ℝ}
    {Q R : Measure CornerPath} (hQ : IsCornerTransform P z Q)
    (hR : IsCornerTransform P z R) : Q = R := by
  letI := hQ.1
  letI := hR.1
  obtain ⟨GQ, hGQ, hq, hqdead⟩ := full_measurable_subset
    (hQ.2.2.1.mono fun v hv => hv.2.2.2.2)
  obtain ⟨GR, hGR, hr, hrdead⟩ := full_measurable_subset
    (hR.2.2.1.mono fun v hv => hv.2.2.2.2)
  let G := GQ ∪ GR
  have hG : MeasurableSet G := hGQ.union hGR
  have hQG : ∀ᵐ v ∂Q, v ∈ G := hq.mono fun _ hv => Or.inl hv
  have hRG : ∀ᵐ v ∂ R, v ∈ G := hr.mono fun _ hv => Or.inr hv
  have hdead : ∀ v ∈ G, ∀ t : ℝ≥0, v.1 ≤ (t : ℝ≥0∞) → v.2.val t = 0 := by
    intro v hv
    exact hv.elim (hqdead v) (hrdead v)
  let Q' : Measure G := Q.comap Subtype.val
  let R' : Measure G := R.comap Subtype.val
  have hmapQ : Q'.map Subtype.val = Q := by
    rw [(MeasurableEmbedding.subtype_coe hG).map_comap, Subtype.range_coe]
    exact Measure.restrict_eq_self_of_ae_mem hQG
  have hmapR : R'.map Subtype.val = R := by
    rw [(MeasurableEmbedding.subtype_coe hG).map_comap, Subtype.range_coe]
    exact Measure.restrict_eq_self_of_ae_mem hRG
  have hQuniv : Q' univ = 1 := by
    have := congrArg (fun μ : Measure CornerPath => μ univ) hmapQ
    simpa only [Measure.map_apply measurable_subtype_coe MeasurableSet.univ,
      preimage_univ, measure_univ] using this
  haveI : IsProbabilityMeasure Q' := ⟨hQuniv⟩
  have he : Q' = R' := by
    apply ext_of_generate_finite (survivingCylinders G)
      (survivingCylinders_generate G hdead) (survivingCylinders_pi G)
    · rintro B ⟨t, A, hA, rfl⟩
      have hm : Measurable (fun v : CornerPath => P145.stopPath t v.2) :=
        (P145.measurable_stopPath t).comp measurable_snd
      have hB : MeasurableSet {v : CornerPath | (t : ℝ≥0∞) < v.1 ∧
          P145.stopPath t v.2 ∈ A} :=
        (measurableSet_lt measurable_const measurable_fst).inter (hm hA)
      change Q' (Subtype.val ⁻¹' {v : CornerPath | (t : ℝ≥0∞) < v.1 ∧
          P145.stopPath t v.2 ∈ A}) =
        R' (Subtype.val ⁻¹' {v : CornerPath | (t : ℝ≥0∞) < v.1 ∧
          P145.stopPath t v.2 ∈ A})
      rw [← Measure.map_apply measurable_subtype_coe hB,
        ← Measure.map_apply measurable_subtype_coe hB, hmapQ, hmapR]
      have hp := (P145.corner_prefix_cadlag hQ t).trans
        (P145.corner_prefix_cadlag hR t).symm
      have hh := congrArg (fun μ : Measure RawPath => μ A) hp
      simp only [Measure.map_apply hm hA, Measure.restrict_apply (hm hA)] at hh
      have hset : (fun v : CornerPath => P145.stopPath t v.2) ⁻¹' A ∩
          {v | (t : ℝ≥0∞) < v.1} =
          {v | (t : ℝ≥0∞) < v.1 ∧ P145.stopPath t v.2 ∈ A} := by
        ext v
        exact and_comm
      rwa [hset] at hh
    · have hh := congrArg (fun μ : Measure CornerPath => μ univ) hmapR
      simpa only [Measure.map_apply measurable_subtype_coe MeasurableSet.univ,
        preimage_univ, measure_univ] using hh.symm
  rw [← hmapQ, ← hmapR, he]

end CriticalFK.P149
