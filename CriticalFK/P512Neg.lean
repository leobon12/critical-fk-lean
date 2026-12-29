import CriticalFK.F04RawUniqueness
import CriticalFK.P34Cauchy
import CriticalFK.P576Limit

/-! P512: the law of the raw Cauchy path is symmetric. -/
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Classical
namespace CriticalFK.P512
open S08 P574 P576

lemma levy_neg {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {X : ℝ≥0 → Ω → ℝ}
    (h : MoT.Lev.IsLevy X P) : MoT.Lev.IsLevy (fun t ω => -X t ω) P where
  meas t := (h.meas t).neg
  zero := h.zero.mono fun ω hω => by rw [hω, neg_zero]
  indep := by
    have := h.indep
    intro n t ht
    have h1 := (this n t ht).comp (fun _ => fun x : ℝ => -x) (fun _ => measurable_neg)
    refine h1.congr fun i => Eventually.of_forall fun ω => ?_
    simp only [Function.comp]; ring
  stat s t hst := by
    have h1 := (h.stat s t hst).comp measurable_neg
    refine ⟨((h.meas t).neg.sub (h.meas s).neg), (h.meas (t-s)).neg, ?_⟩
    have e : (fun ω => -X t ω - -X s ω) = Neg.neg ∘ fun ω => X t ω - X s ω := by
      funext ω; simp only [Function.comp]; ring
    rw [e]; exact h1.map_eq
  cadlag := h.cadlag.mono fun ω hω => hω.continuous_comp continuous_neg

lemma cauchy_path_neg {P : Measure F04.CadlagPath} (hP : F04.IsCauchyPairLaw P) :
    P.map (fun w t => -(w.val t)) = P.map fun w t => w.val t := by
  have := hP.1
  let L : F04.CadlagPath → ℝ≥0 → ℝ := fun w t => (w.val t).1
  let R : F04.CadlagPath → ℝ≥0 → ℝ := fun w t => (w.val t).2
  let N : (ℝ≥0 → ℝ) → (ℝ≥0 → ℝ) := fun f t => -f t
  have hN : Measurable N := measurable_pi_iff.mpr fun t => (measurable_pi_apply t).neg
  have hmL : Measurable L := Measurable.of_eval fun t =>
    ((measurable_pi_apply t).comp measurable_subtype_coe).fst
  have hmR : Measurable R := Measurable.of_eval fun t =>
    ((measurable_pi_apply t).comp measurable_subtype_coe).snd
  have key : ∀ (X : ℝ≥0 → F04.CadlagPath → ℝ), MoT.Lev.IsLevy X P →
      (∀ t, HasLaw (X t) (cauchyMeasure 0 (F04.cauchyTimeScale t)) P) →
      P.map (fun w t => -X t w) = P.map fun w t => X t w := by
    intro X hX hl
    apply (MoT.Pf.S27_F1.identDistrib_of_isLevy (levy_neg hX) hX _).map_eq
    intro t
    refine ⟨(hl t).aemeasurable.neg, (hl t).aemeasurable, ?_⟩
    have h1 : P.map (fun w => -X t w) = (P.map (X t)).map fun x => -x :=
      (AEMeasurable.map_map_of_aemeasurable measurable_neg.aemeasurable (hl t).aemeasurable).symm
    rw [h1, (hl t).map_eq, P34.cauchy_neg]
  have hl : P.map (N ∘ L) = P.map L := key _ hP.2.1 hP.2.2.2.2.1
  have hr : P.map (N ∘ R) = P.map R := key _ hP.2.2.1 hP.2.2.2.2.2
  have hi : IndepFun L R P := hP.2.2.2.1
  have hp : P.map (fun w => ((N ∘ L) w, (N ∘ R) w)) = P.map (fun w => (L w, R w)) := by
    rw [(indepFun_iff_map_prod_eq_prod_map_map hmL.aemeasurable hmR.aemeasurable).mp hi,
      (indepFun_iff_map_prod_eq_prod_map_map (hN.comp hmL).aemeasurable
        (hN.comp hmR).aemeasurable).mp (hi.comp hN hN), hl, hr]
  let merge : (ℝ≥0 → ℝ) × (ℝ≥0 → ℝ) → F04.CoordinatePath := fun p t => (p.1 t, p.2 t)
  have hm : Measurable merge := Measurable.of_eval fun t =>
    ((measurable_pi_apply t).comp measurable_fst).prodMk
      ((measurable_pi_apply t).comp measurable_snd)
  have h := congrArg (Measure.map merge) hp
  rw [Measure.map_map hm ((hN.comp hmL).prodMk (hN.comp hmR)),
    Measure.map_map hm (hmL.prodMk hmR)] at h
  exact h

/-- The reflected path. -/
def flip (x : VectorPath) : VectorPath :=
  ⟨fun t => -x t, x.cadlag.continuous_comp continuous_neg⟩

lemma flip_apply (x : VectorPath) (t : ℝ≥0) : flip x t = -x t := rfl

lemma measurable_flip : Measurable flip :=
  GMCTilings.CadlagPath.measurable_of_forall_eval fun t =>
    (GMCTilings.CadlagPath.measurable_eval t).neg

lemma flip_flip (x : VectorPath) : flip (flip x) = x :=
  path_ext fun t => by rw [flip_apply, flip_apply, neg_neg]

lemma cut_flip (κ : ℕ) (x : VectorPath) : cut κ (flip x) = flip (cut κ x) :=
  path_ext fun t => by rw [flip_apply, cut_apply, cut_apply, flip_apply, smul_neg]

lemma rawVector_flip : rawVectorLaw.map flip = rawVectorLaw := by
  have hc := cauchy_path_neg P162.rawCauchy_spec
  let nn : F04.CadlagPath → F04.CadlagPath := fun w =>
    ⟨fun t => -w.val t, w.property.continuous_comp continuous_neg⟩
  have hnn : Measurable nn := Measurable.subtype_mk (measurable_pi_iff.mpr fun t =>
    ((measurable_pi_apply t).comp measurable_subtype_coe).neg)
  have h1 : S07.rawCauchyLaw.map nn = S07.rawCauchyLaw := by
    apply Measure.ext
    intro A hA
    change MeasurableSet[MeasurableSpace.comap (fun w : F04.CadlagPath => w.val) inferInstance] A at hA
    obtain ⟨B, hB, rfl⟩ := hA
    rw [← Measure.map_apply measurable_subtype_coe hB, Measure.map_map measurable_subtype_coe hnn,
      ← Measure.map_apply measurable_subtype_coe hB]
    exact congrArg (fun m => m B) hc
  unfold rawVectorLaw
  rw [Measure.map_map measurable_flip P162.measurable_vectorVersion]
  conv_rhs => rw [← h1, Measure.map_map P162.measurable_vectorVersion hnn]
  congr 1
  funext w
  refine path_ext fun t => ?_
  rw [Function.comp_apply, Function.comp_apply, flip_apply, P162.vector_eq_pair,
    P162.vector_eq_pair (vectorVersion (nn w)), P162.vectorVersion_eval, P162.vectorVersion_eval]
  ext i
  fin_cases i <;> simp [P162.pairVector, nn]

/-- The cut Cauchy path is symmetric. -/
lemma limLaw_flip (κ : ℕ) : (limLaw κ).map flip = limLaw κ := by
  unfold limLaw
  have h1 : Measurable (cut κ : VectorPath → VectorPath) := (continuous_cut κ).measurable
  rw [Measure.map_map measurable_flip h1]
  conv_rhs => rw [← rawVector_flip, Measure.map_map h1 measurable_flip]
  congr 1
  funext x
  exact (cut_flip κ x).symm

end CriticalFK.P512
