import CriticalFK.P907Numbers
import CriticalFK.P910Law
import CriticalFK.P910Regular
import CriticalFK.P163MarkSystem
import CriticalFK.P488Space
import CriticalFK.P192Push

/-! P907: the joint law of the numbers and of the path at the root of a limit fan: given ALL numbers the path is a corner path from
(target, 1 - target). -/
noncomputable section
open Set Filter Topology MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Classical
namespace CriticalFK.P907
open S48 S07

abbrev Row := ℕ → ℝ
def rowLaw : Measure Row := Measure.infinitePi fun _ : ℕ => I01.seedLaw
instance : IsProbabilityMeasure I01.seedLaw := P657.seed_probability
instance : IsProbabilityMeasure rowLaw := by unfold rowLaw; infer_instance

/-- The target as a function of the row. -/
def aimV (s : Option (ℝ × ℝ)) (v : Row) : ℝ := P910.aimM (P912.toCoord (startRim s), fun _ => v)

theorem aimV_measurable (s : Option (ℝ × ℝ)) : Measurable (aimV s) :=
  P910.aimM_measurable.comp (measurable_const.prodMk (Measurable.of_eval fun _ => measurable_id))

theorem start_birth (s : Option (ℝ × ℝ)) : (startRim s).birth = [] := by cases s <;> rfl
theorem start_own (s : Option (ℝ × ℝ)) (u : ℝ) : (startRim s).own u = u := by cases s <;> simp [startRim, Rim.whole, Rim.own]

theorem aimV_first {s : Option (ℝ × ℝ)} {v : Row} {u : ℝ} (h : (startRim s).First (fun j => v (j + 1)) u) : aimV s v = u := by
  have h1 := P910.own_eq (R := startRim s) (m := fun _ => v) (u := u) h
  rw [start_own] at h1
  exact h1.symm

theorem aimM_row (s : Option (ℝ × ℝ)) (m : P660.Marks) : P910.aimM (P912.toCoord (startRim s), m) = aimV s (m []) := by
  cases s <;> rfl

def begin (t : ℝ) : ℝ × ℝ := (t, 1 - t)
theorem begin_measurable : Measurable begin := measurable_id.prodMk (measurable_const.sub measurable_id)

variable {Ω Z : Type} [MeasurableSpace Ω] [MeasurableSpace Z] {T : TreeSpace Ω}

theorem corner_law : S07.L5_1 := P149.L5_1_of

/-- The redraw, read through the path. -/
theorem avg_corner (hT : IsDiskTree T) (hF : TargetFree T) {κ : Kernel (LoopDisk × ℝ) Ω} (hκ : IsRedraw T κ) {E : Set CornerPath}
    (hE : MeasurableSet E) : ∀ᵐ t ∂P910.unitTime, P910.avg κ (T.path ⁻¹' E) t = P163.positiveCorner (begin t) E := by
  have hk : Measurable fun t : ℝ => P163.positiveCorner (begin t) := (P163.measurable_positiveCorner corner_law).comp begin_measurable
  have hB : MeasurableSet (T.path ⁻¹' E) := hT.2.2.1 hE
  refine ae_eq_of_forall_setLIntegral_eq_of_sigmaFinite (P910.avg_measurable hT hB) ((Measure.measurable_coe hE).comp hk) fun C hC _ => ?_
  rw [P910.avg_int hT hF hκ hB hC]
  have hS : MeasurableSet ({v : CornerPath | sidePath v .left 0 ∈ C} ∩ E) := ((P142.measurable_side .left 0) hC).inter hE
  have e : P910.aim T ⁻¹' C ∩ T.path ⁻¹' E = T.path ⁻¹' ({v : CornerPath | sidePath v .left 0 ∈ C} ∩ E) := rfl
  have hs : Measurable fun u : ℝ => cornerLaw (1 * u, 1 * (1 - u)) := (P165.measurable_cornerLaw corner_law).comp (by fun_prop)
  rw [e, (P488.path_law hT).measure_preimage hS.nullMeasurableSet, uniformSplitLaw, Measure.bind_apply hS hs.aemeasurable,
    ← lintegral_indicator hC]
  refine setLIntegral_congr_fun measurableSet_Ioo fun t ht => ?_
  have hq : begin t ∈ F04.positiveQuadrant := ⟨ht.1, sub_pos.2 ht.2⟩
  have h0 : ∀ᵐ v ∂cornerLaw (begin t), sidePath v .left 0 = t := by
    filter_upwards [(corner_law.2 _ hq).1.2.2.1] with v hv
    change (v.2.val 0).1 = t
    rw [hv.1]; rfl
  simp only [one_mul]
  change cornerLaw (begin t) _ = _
  by_cases hc : t ∈ C
  · rw [indicator_of_mem hc, P163.positiveCorner_eq hq]
    refine measure_congr ?_
    filter_upwards [h0] with v hv
    refine propext ⟨fun h => h.2, fun h => ⟨?_, h⟩⟩
    change sidePath v .left 0 ∈ C
    rw [hv]; exact hc
  · rw [indicator_of_notMem hc]
    refine measure_mono_null (t := {v | ¬ sidePath v .left 0 = t}) (fun v hv h => hc ?_) h0
    rw [← h]; exact hv.1

variable {Φ : FanSpace T Z}

theorem marks_law (h : IsFan Φ) : Φ.law.map Φ.marks = Measure.infinitePi fun _ : List ℕ => rowLaw := by
  have := P660.unit_prob h.1
  have e := congrArg (Measure.map Prod.snd) h.2.2.2.2.2.2.1
  have hm : Measurable fun z => (T.disk (Φ.node z []), Φ.marks z) := (h.1.2.1.comp (h.2.2.2.2.1 [])).prodMk h.2.2.2.2.2.1
  rw [Measure.map_map measurable_snd hm, Measure.map_snd_prod, measure_univ, one_smul] at e
  exact e

theorem row_law (h : IsFan Φ) : Φ.law.map (fun z => Φ.marks z []) = rowLaw := by
  have e : (fun z => Φ.marks z []) = (fun m : List ℕ → ℕ → ℝ => m []) ∘ Φ.marks := rfl
  rw [e, ← Measure.map_map (measurable_pi_apply _) h.2.2.2.2.2.1, marks_law h, Measure.infinitePi_map_eval]

theorem row_measurable' (h : IsFan Φ) : Measurable fun z => Φ.marks z [] := (measurable_pi_apply _).comp h.2.2.2.2.2.1

/-- What holds for almost every time holds at the target. -/
theorem aimV_ae [StandardBorelSpace Z] (h : IsFan Φ) {P : ℝ → Prop} (hP : ∀ᵐ t ∂P910.unitTime, P t) :
    ∀ᵐ v ∂rowLaw, P (aimV Φ.start v) := by
  have := h.2.2.2.1
  rw [← row_law h]
  refine P192.ae_map_push (row_measurable' h) ?_
  filter_upwards [ae_of_ae_map (P910.st_aemeasurable h []) (P910.aimed h [] hP)] with z hz
  rw [← aimM_row]; exact hz

/-- **Given all numbers of the root, its path is a corner path from the target.** -/
theorem limit_law [StandardBorelSpace Z] (h : IsFan Φ) {A : Set Row} {E : Set CornerPath} (hA : MeasurableSet A) (hE : MeasurableSet E) :
    Φ.law {z | Φ.marks z [] ∈ A ∧ Φ.path z [] ∈ E} = ∫⁻ v in A, P163.positiveCorner (begin (aimV Φ.start v)) E ∂rowLaw := by
  have hT := h.1
  have := P660.unit_prob hT
  obtain ⟨κ, hκ, hlaw⟩ := h.2.2.2.2.2.2.2.2.2
  have := hκ.1
  have hB : MeasurableSet (T.path ⁻¹' E) := hT.2.2.1 hE
  let A' : Set (({a : List ℕ // a.length < 0} → Ω) × LoopDisk × (List ℕ → ℕ → ℝ)) := {p | p.2.2 [] ∈ A}
  have hA' : MeasurableSet A' := ((measurable_pi_apply []).comp measurable_snd.snd) hA
  have h1 := hlaw 0 {[]} A' (fun _ => T.path ⁻¹' E) (by simp) hA' fun _ => hB
  simp only [Finset.mem_singleton, forall_eq, Finset.prod_singleton] at h1
  have e1 : {z | Φ.marks z [] ∈ A ∧ Φ.path z [] ∈ E} =
      (fun z => ((fun a => Φ.node z a.1 : {a : List ℕ // a.length < 0} → Ω), T.disk (Φ.node z []), Φ.marks z)) ⁻¹' A' ∩
        {z | Φ.node z [] ∈ T.path ⁻¹' E} := rfl
  rw [e1, h1]
  let ψ : LoopDisk × P660.Marks → ℝ≥0∞ := fun p => A.indicator (fun v => κ (p.1, aimV Φ.start v) (T.path ⁻¹' E)) (p.2 [])
  have hψ : Measurable ψ := by
    have h2 : Measurable fun p : LoopDisk × P660.Marks => κ (p.1, aimV Φ.start (p.2 [])) (T.path ⁻¹' E) :=
      (κ.measurable_coe hB).comp (measurable_fst.prodMk ((aimV_measurable _).comp ((measurable_pi_apply []).comp measurable_snd)))
    exact h2.indicator (((measurable_pi_apply []).comp measurable_snd) hA)
  have hm : Measurable fun z => (T.disk (Φ.node z []), Φ.marks z) := (hT.2.1.comp (h.2.2.2.2.1 [])).prodMk h.2.2.2.2.2.1
  have hset : MeasurableSet {z | Φ.marks z [] ∈ A} := (row_measurable' h) hA
  have e2 : ∫⁻ z in {z | Φ.marks z [] ∈ A}, κ (ask T (Φ.node z [])) (T.path ⁻¹' E) ∂Φ.law = ∫⁻ z, ψ (T.disk (Φ.node z []), Φ.marks z) ∂Φ.law := by
    rw [← lintegral_indicator hset]
    refine lintegral_congr_ae ?_
    filter_upwards [P910.aim_ae h []] with z hz
    have h3 : P910.aim T (Φ.node z []) = aimV Φ.start (Φ.marks z []) := hz.trans (aimM_row _ _)
    simp only [ψ, indicator, mem_ofPred_eq]
    rw [show ask T (Φ.node z []) = (T.disk (Φ.node z []), P910.aim T (Φ.node z [])) from rfl, h3]
  refine e2.trans ?_
  rw [← lintegral_map hψ hm, h.2.2.2.2.2.2.1]
  change ∫⁻ p, ψ p ∂unitLaw.prod (Measure.infinitePi fun _ : List ℕ => rowLaw) = _
  rw [lintegral_prod_symm' _ hψ, ← lintegral_indicator hA]
  let χ : Row → ℝ≥0∞ := A.indicator fun v => P910.avg κ (T.path ⁻¹' E) (aimV Φ.start v)
  have hχ : Measurable χ := ((P910.avg_measurable hT hB).comp (aimV_measurable _)).indicator hA
  have e3 : ∀ m : P660.Marks, ∫⁻ y, ψ (y, m) ∂unitLaw = χ (m []) := by
    intro m
    by_cases hc : m [] ∈ A
    · simp only [ψ, χ, indicator_of_mem hc]; rfl
    · simp only [ψ, χ, indicator_of_notMem hc, lintegral_zero]
  simp_rw [e3]
  have e4 := lintegral_map (μ := Measure.infinitePi fun _ : List ℕ => rowLaw) hχ (measurable_pi_apply ([] : List ℕ))
  rw [Measure.infinitePi_map_eval] at e4
  rw [← e4]
  refine lintegral_congr_ae ?_
  filter_upwards [aimV_ae h (avg_corner hT h.2.1 hκ hE)] with v hv
  simp only [χ, indicator]
  split_ifs
  · exact hv
  · rfl

/-- Two entries of a row almost never add to 1. -/
theorem wrap_ae (j : ℕ) : ∀ᵐ v ∂rowLaw, v (j + 1) + v 0 ≠ 1 := by
  have hm := P348.infinitePi_head_tail I01.seedLaw
  have hh : Measurable fun v : Row => (v 0, fun n => v (n + 1)) := (measurable_pi_apply 0).prodMk (Measurable.of_eval fun n => measurable_pi_apply _)
  have hf : Measurable fun p : ℝ × (ℕ → ℝ) => p.2 j + p.1 := by fun_prop
  have h1 : ∀ᵐ p ∂(I01.seedLaw.prod (Measure.infinitePi fun _ : ℕ => I01.seedLaw)), p.2 j + p.1 ≠ 1 := by
    have h0 : (I01.seedLaw.prod (Measure.infinitePi fun _ : ℕ => I01.seedLaw)) ((fun p : ℝ × (ℕ → ℝ) => p.2 j + p.1) ⁻¹' {1}) = 0 := by
      refine (Measure.measure_prod_null (hf (measurableSet_singleton 1))).2 (.of_forall fun s => ?_)
      have e : Prod.mk s ⁻¹' ((fun p : ℝ × (ℕ → ℝ) => p.2 j + p.1) ⁻¹' {1}) = (fun v : ℕ → ℝ => v j) ⁻¹' {1 - s} := by
        ext v; simp [eq_sub_iff_add_eq]
      change (Measure.infinitePi fun _ : ℕ => I01.seedLaw) (Prod.mk s ⁻¹' ((fun p : ℝ × (ℕ → ℝ) => p.2 j + p.1) ⁻¹' {1})) = 0
      rw [e, ← Measure.map_apply (measurable_pi_apply j) (measurableSet_singleton _), Measure.infinitePi_map_eval]
      exact Measure.absolutelyContinuous_restrict (μ := volume) (s := Ico (0 : ℝ) 1) (measure_singleton _)
    exact measure_eq_zero_iff_ae_notMem.1 h0
  rw [← hm] at h1
  exact ae_of_ae_map hh.aemeasurable h1

theorem entry_ne (j : ℕ) (c : ℝ) : ∀ᵐ v ∂rowLaw, v j ≠ c := by
  have h1 : ∀ᵐ t ∂I01.seedLaw, t ≠ c := ae_restrict_of_ae (Measure.ae_ne volume c)
  have h2 : rowLaw.map (fun v => v j) = I01.seedLaw := Measure.infinitePi_map_eval _ j
  rw [← h2] at h1
  exact ae_of_ae_map (measurable_pi_apply j).aemeasurable h1

theorem goodRow_ae [StandardBorelSpace Z] (h : IsFan Φ) : ∀ᵐ v ∂rowLaw, GoodRow Φ v := by
  have := h.2.2.2.1
  have h1 : ∀ᵐ v ∂rowLaw, (∀ j, 0 < v j ∧ v j < 1) ∧ ∃ u, (startRim Φ.start).First (fun j => v (j + 1)) u := by
    rw [← row_law h]
    refine P192.ae_map_push (row_measurable' h) ?_
    filter_upwards [P910.marks_ae h, h.2.2.2.2.2.2.2.2.1] with z h1 h2
    refine ⟨h1 [], ?_⟩
    obtain ⟨u, hu, -⟩ := h2 []
    have e : Φ.rim z [] = startRim Φ.start := rfl
    rw [e, start_birth] at hu
    exact ⟨u, hu⟩
  filter_upwards [h1, ae_all_iff.2 fun j => entry_ne (j + 1) (startRim Φ.start).lo, ae_all_iff.2 fun j => entry_ne (j + 1) (startRim Φ.start).hi,
    ae_all_iff.2 wrap_ae] with v a1 a2 a3 a4
  exact ⟨a1.1, fun j => ⟨a2 j, a3 j⟩, a4, a1.2⟩

end CriticalFK.P907
#print axioms CriticalFK.P907.limit_law
#print axioms CriticalFK.P907.goodRow_ae
