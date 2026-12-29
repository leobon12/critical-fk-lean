import CriticalFK.P474NullCadlag
import CriticalFK.P475Repair

/-! The almost-everywhere càdlàg representative is universally measurable.
Countable rational codes give a single measurable version of the whole path. -/
noncomputable section
open Set Filter Topology MeasureTheory
open scoped ENNReal NNReal Classical
namespace CriticalFK.P474

abbrev PathCode := ℚ → ℝ × ℝ

def pathCode (z : S05.LengthPath) : PathCode := fun q => z.val (q : ℝ).toNNReal

def scalarDecode (y : ℚ → ℝ) : MoT.Lev.CadPath ℝ :=
  if h : y ∈ MoT.Full.good then
    ⟨fun t => MoT.Full.fromRat y t, MoT.Full.cadlag_half (MoT.Full.fromRat_cadlag h)⟩
  else ⟨fun _ => 0, continuous_const.isCadlag⟩

def decodePath (y : PathCode) : S05.LengthPath :=
  ⟨fun t => ((scalarDecode (fun q => (y q).1)).val t,
      (scalarDecode (fun q => (y q).2)).val t),
    (scalarDecode (fun q => (y q).1)).property.continuous_comp₂
      (scalarDecode (fun q => (y q).2)).property continuous_id⟩

theorem measurable_pathCode : Measurable pathCode :=
  measurable_pi_iff.2 fun _ => (measurable_pi_apply _).comp measurable_subtype_coe

theorem measurable_scalarDecode : Measurable scalarDecode := by
  refine Measurable.subtype_mk (measurable_pi_iff.2 fun t => ?_)
  have he : (fun y => (scalarDecode y).val t) =
      fun y => if y ∈ MoT.Full.good then MoT.Full.fromRat y t else 0 := by
    funext y; simp only [scalarDecode]; split_ifs <;> rfl
  change Measurable fun y => (scalarDecode y).val t
  rw [he]
  exact Measurable.ite MoT.Full.measurableSet_good
    (MoT.Full.measurable_fromRat _) measurable_const

theorem measurable_decodePath : Measurable decodePath := by
  refine Measurable.subtype_mk (measurable_pi_iff.2 fun t => ?_)
  exact (((measurable_pi_apply t).comp measurable_subtype_coe).comp
      (measurable_scalarDecode.comp (measurable_pi_iff.2 fun q =>
        (measurable_pi_apply q).fst))).prodMk
    (((measurable_pi_apply t).comp measurable_subtype_coe).comp
      (measurable_scalarDecode.comp (measurable_pi_iff.2 fun q =>
        (measurable_pi_apply q).snd)))

theorem scalarDecode_code {f : ℝ≥0 → ℝ} (hf : IsCadlag f) (t : ℝ≥0) :
    (scalarDecode (fun q : ℚ => f (q : ℝ).toNNReal)).val t = f t := by
  have hl := MoT.Full.cadlag_line hf
  simp only [scalarDecode, dite_eq_left (MoT.Full.good_of_cadlag hl)]
  rw [MoT.Full.fromRat_eq hl]
  exact congrArg f Real.toNNReal_coe

theorem decodePath_code (z : S05.LengthPath) : decodePath (pathCode z) = z := by
  apply Subtype.ext
  funext t
  exact Prod.ext
    (scalarDecode_code (z.property.continuous_comp continuous_fst) t)
    (scalarDecode_code (z.property.continuous_comp continuous_snd) t)

def AERep (f : ℝ≥0 → S05.Split) (z : S05.LengthPath) : Prop :=
  ∀ᵐ t : ℝ, 0 < t → z.val t.toNNReal = f t.toNNReal

def aePath (f : ℝ≥0 → S05.Split) : S05.LengthPath :=
  if h : ∃ z, AERep f z then h.choose else S05.constantLengths 0

theorem aeRep_unique {f : ℝ≥0 → S05.Split} {z w : S05.LengthPath}
    (hz : AERep f z) (hw : AERep f w) : z = w := by
  apply Subtype.ext
  apply P475.eq_of_ae z.property w.property
  filter_upwards [hz, hw] with t ht ht' hpos using (ht hpos).trans (ht' hpos).symm

theorem aePath_of {f : ℝ≥0 → S05.Split} {z : S05.LengthPath}
    (hz : AERep f z) : aePath f = z := by
  have h : ∃ w, AERep f w := ⟨z, hz⟩
  rw [aePath, dite_eq_left h]
  exact aeRep_unique h.choose_spec hz

theorem aeRep_code_exists (f : ℝ≥0 → S05.Split) :
    (∃ z, AERep f z) ↔ ∃ y : PathCode, AERep f (decodePath y) := by
  constructor
  · rintro ⟨z, hz⟩
    exact ⟨pathCode z, by rwa [decodePath_code]⟩
  · rintro ⟨y, hy⟩; exact ⟨decodePath y, hy⟩

theorem measurableSet_aeRep {X : Type} [MeasurableSpace X]
    {F : X → ℝ≥0 → S05.Split} (hF : Measurable (Function.uncurry F)) :
    MeasurableSet {p : X × PathCode | AERep (F p.1) (decodePath p.2)} := by
  have hEval : Measurable fun p : (X × PathCode) × ℝ =>
      (decodePath p.1.2).val p.2.toNNReal :=
    MoT.Lev.measurable_cadEval.comp
      ((measurable_decodePath.comp measurable_fst.snd).prodMk
        measurable_snd.real_toNNReal)
  have hRaw : Measurable fun p : (X × PathCode) × ℝ => F p.1.1 p.2.toNNReal :=
    hF.comp (measurable_fst.fst.prodMk measurable_snd.real_toNNReal)
  have hE : MeasurableSet {p : (X × PathCode) × ℝ |
      ¬ (0 < p.2 → (decodePath p.1.2).val p.2.toNNReal = F p.1.1 p.2.toNNReal)} := by
    convert
      ((measurableSet_lt (measurable_const (a := (0 : ℝ))) measurable_snd).compl.union
        (measurableSet_eq_fun hEval hRaw)).compl using 1
    ext p
    simp only [mem_compl_iff, mem_union, mem_ofPred_eq, imp_iff_not_or]
  have hm := measurable_measure_prodMk_left (ν := volume) hE
  convert hm (measurableSet_singleton 0) using 1
  ext p
  exact ae_iff.symm

theorem aemeasurable_aePath {X : Type} [MeasurableSpace X]
    (μ : Measure X) [SFinite μ] {F : X → ℝ≥0 → S05.Split}
    (hF : Measurable (Function.uncurry F)) :
    AEMeasurable (fun x => aePath (F x)) μ := by
  have hE := measurableSet_aeRep hF
  have hExists : NullMeasurableSet {x | ∃ y : PathCode, AERep (F x) (decodePath y)} μ :=
    MoT.Pf.S18_N7m.nullMeasurableSet_proj μ hE
  have hval (t : ℝ≥0) : AEMeasurable (fun x => (aePath (F x)).val t) μ := by
    have hnull : NullMeasurable (fun x => (aePath (F x)).val t) μ := by
      intro B hB
      have hB' : MeasurableSet {p : X × PathCode |
          AERep (F p.1) (decodePath p.2) ∧ (decodePath p.2).val t ∈ B} :=
        hE.inter ((((measurable_pi_apply t).comp measurable_subtype_coe).comp
          (measurable_decodePath.comp measurable_snd)) hB)
      have hproj := MoT.Pf.S18_N7m.nullMeasurableSet_proj μ hB'
      have he : (fun x => (aePath (F x)).val t) ⁻¹' B =
          {x | ∃ y : PathCode, AERep (F x) (decodePath y) ∧ (decodePath y).val t ∈ B} ∪
          ({x | ∃ y : PathCode, AERep (F x) (decodePath y)}ᶜ ∩ {x | (0 : S05.Split) ∈ B}) := by
        ext x
        by_cases hx : ∃ z, AERep (F x) z
        · obtain ⟨z, hz⟩ := hx
          have hy : ∃ y : PathCode, AERep (F x) (decodePath y) :=
            (aeRep_code_exists _).1 ⟨z, hz⟩
          simp only [mem_preimage, aePath_of hz, mem_union, mem_ofPred_eq,
            mem_inter_iff, mem_compl_iff, hy, not_true_eq_false, false_and, or_false]
          constructor
          · intro hb; exact ⟨pathCode z, by rwa [decodePath_code], by rwa [decodePath_code]⟩
          · rintro ⟨y, hy, hb⟩; rwa [aeRep_unique hy hz] at hb
        · have hy := mt (aeRep_code_exists (F x)).2 hx
          simp only [mem_preimage, aePath, dite_eq_right hx, mem_union, mem_ofPred_eq,
            mem_inter_iff, mem_compl_iff, hy, not_false_eq_true, true_and]
          change ((0 : S05.Split) ∈ B) ↔ _
          exact ⟨Or.inr, fun h => h.elim (fun ⟨y, hy', _⟩ => (hy ⟨y, hy'⟩).elim) id⟩
      change NullMeasurableSet _ μ
      rw [he]
      exact hproj.union (hExists.compl.inter (.const _))
    exact hnull.aemeasurable
  have hc : AEMeasurable (fun x => pathCode (aePath (F x))) μ :=
    aemeasurable_pi_iff.2 fun q => hval (q : ℝ).toNNReal
  convert measurable_decodePath.comp_aemeasurable hc using 1
  funext x
  exact (decodePath_code _).symm

end CriticalFK.P474
