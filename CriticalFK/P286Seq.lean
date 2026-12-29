import MoT.S04J1
import MoT.S04C2BA
import MoT.POIA
import MoT.SrfLaws

/-! P286, 1: Poisson sequences of labelled points `du ⊗ ν`, read by functions which do not see the enumeration: such a function is a function of
the point measure; Mecke's formula for the part before a point; the Markov property at a label; images; marks. -/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint MoT MoT.Sk04
open scoped ENNReal NNReal Classical

namespace CriticalFK.P286

variable {X Y Z : Type} [MeasurableSpace X] [MeasurableSpace Y] [MeasurableSpace Z]

/-- The function does not see the enumeration. -/
def Inv (Q : (ℕ → Option X) → Y) : Prop := ∀ r s, SamePoints r s → Q r = Q s

/-- Finite on each set of the exhaustion. -/
def Fin' (μ : Measure X) [SigmaFinite μ] (m : Measure X) : Prop := ∀ i, m (spanningSets μ i) < ⊤

theorem sup_rat (x : ℝ≥0∞) : ⨆ q : ℚ, (if ENNReal.ofReal q < x then ENNReal.ofReal q else 0) = x := by
  refine le_antisymm (iSup_le fun q => ?_) (le_of_forall_lt fun y hy => ?_)
  · split_ifs with h
    · exact h.le
    · exact zero_le
  · obtain ⟨q, -, h1, h2⟩ := ENNReal.lt_iff_exists_rat_btwn.1 hy
    have h2' : ENNReal.ofReal q < x := h2
    refine lt_of_lt_of_le ?_ (le_iSup _ q)
    rw [ite_eq_left h2']; exact h1

/-- **A function which does not see the enumeration is a function of the point measure.** -/
theorem factor [StandardBorelSpace X] [Inhabited X] (μ : Measure X) [SigmaFinite μ] {Q : (ℕ → Option X) → ℝ≥0∞} (hQ : Measurable Q) (hi : Inv Q) :
    ∃ V : Measure X → ℝ≥0∞, Measurable V ∧ ∀ r, Fin' μ (pointMeasure r) → Q r = V (pointMeasure r) := by
  have h := fun q : ℚ => S04J1.exists_borel (fun i => measurableSet_spanningSets μ i) (iUnion_spanningSets μ)
    (T := {r | ENNReal.ofReal q < Q r}) (measurableSet_lt measurable_const hQ) (fun r s hrs => by
      show _ < Q r ↔ _ < Q s; rw [hi r s hrs])
  choose V hV h using h
  refine ⟨fun m => ⨆ q : ℚ, if m ∈ V q then ENNReal.ofReal q else 0,
    Measurable.iSup fun q => Measurable.ite (hV q) measurable_const measurable_const, fun r hr => ?_⟩
  rw [← sup_rat (Q r)]
  refine iSup_congr fun q => ?_
  have := h q r hr
  by_cases hq : ENNReal.ofReal q < Q r
  · rw [ite_eq_left hq, ite_eq_left (this.1 hq)]
  · rw [ite_eq_right hq, ite_eq_right fun h' => hq (this.2 h')]

/-! ## Mecke's formula -/

/-- The entries with label below `u`. -/
def below (u : ℝ) (r : RawChain X) : RawChain X := fun n => (r n).bind fun p => if p.1 < u then some p else none

theorem meas_lt (u : ℝ) : MeasurableSet {p : ℝ × X | p.1 < u} := measurableSet_lt measurable_fst measurable_const

theorem pm_below (u : ℝ) (r : RawChain X) : pointMeasure (below u r) = (pointMeasure r).restrict {p | p.1 < u} :=
  S04C2B.pointMeasure_filter r (meas_lt u)

section Safe
variable (μ : Measure X) [SigmaFinite μ]

/-- The part of `m` on the piece `i` of the exhaustion, 0 if it is infinite. -/
def part (i : ℕ) (m : Measure X) : Measure X := if m (spanningSets μ i) < ⊤ then m.restrict (disjointed (spanningSets μ) i) else 0

theorem meas_dis (i : ℕ) : MeasurableSet (disjointed (spanningSets μ) i) := MeasurableSet.disjointed (measurableSet_spanningSets μ) i

theorem meas_part (i : ℕ) : Measurable (part μ i) :=
  Measurable.ite (measurableSet_lt (Measure.measurable_coe (measurableSet_spanningSets μ i)) measurable_const)
    (POIA.measurable_restr (meas_dis μ i)) measurable_const

theorem fin_part (i : ℕ) (m : Measure X) : IsFiniteMeasure (part μ i m) := by
  unfold part
  split_ifs with h
  · refine ⟨?_⟩
    rw [Measure.restrict_apply_univ]
    exact (measure_mono (disjointed_subset _ _)).trans_lt h
  · infer_instance

theorem sum_part {m : Measure X} (h : Fin' μ m) : Measure.sum (fun i => part μ i m) = m := by
  have e : ∀ i, part μ i m = m.restrict (disjointed (spanningSets μ) i) := fun i => ite_eq_left (h i)
  simp_rw [e]
  rw [← Measure.restrict_iUnion (disjoint_disjointed _) (meas_dis μ), iUnion_disjointed, iUnion_spanningSets, Measure.restrict_univ]

/-- `(x, m) ↦ m` on the points `p` with `(x,p) ∈ A`. -/
theorem meas_cut {A : Set (Y × X)} (hA : MeasurableSet A) :
    Measurable fun q : Y × Measure X => Measure.sum fun i => (part μ i q.2).restrict (Prod.mk q.1 ⁻¹' A) := by
  refine Measure.measurable_of_measurable_coe _ fun B hB => ?_
  have hA' : ∀ y, MeasurableSet (Prod.mk y ⁻¹' A) := fun y => measurable_prodMk_left hA
  simp_rw [Measure.sum_apply _ hB]
  refine Measurable.tsum fun i => ?_
  let κ : Kernel (Y × Measure X) X := ⟨fun q => part μ i q.2, (meas_part μ i).comp measurable_snd⟩
  have hκ : ∀ a, IsFiniteMeasure (κ a) := fun a => fin_part μ i a.2
  have ht : MeasurableSet {z : (Y × Measure X) × X | z.2 ∈ B ∧ (z.1.1, z.2) ∈ A} :=
    (measurable_snd hB).inter ((measurable_fst.fst.prodMk measurable_snd) hA)
  have h := Kernel.measurable_kernel_prodMk_left_of_finite ht hκ
  have e : (fun q : Y × Measure X => (part μ i q.2).restrict (Prod.mk q.1 ⁻¹' A) B) =
      fun q => κ q (Prod.mk q ⁻¹' {z : (Y × Measure X) × X | z.2 ∈ B ∧ (z.1.1, z.2) ∈ A}) := by
    funext q; rw [Measure.restrict_apply hB]; rfl
  rw [e]; exact h

end Safe

theorem fin_restrict {μ : Measure X} [SigmaFinite μ] {m : Measure X} (h : Fin' μ m) (A : Set X) : Fin' μ (m.restrict A) :=
  fun i => (Measure.restrict_apply_le _ _).trans_lt (h i)

/-- The points before `x`. -/
def cutM (μ : Measure (ℝ × X)) [SigmaFinite μ] (q : (ℝ × X) × Measure (ℝ × X)) : Measure (ℝ × X) :=
  Measure.sum fun i => (part μ i q.2).restrict (Prod.mk q.1 ⁻¹' {z : (ℝ × X) × (ℝ × X) | z.2.1 < z.1.1})

theorem meas_cutM (μ : Measure (ℝ × X)) [SigmaFinite μ] : Measurable (cutM μ) :=
  meas_cut μ (measurableSet_lt measurable_snd.fst measurable_fst.fst)

theorem cutM_eq (μ : Measure (ℝ × X)) [SigmaFinite μ] (x : ℝ × X) {m : Measure (ℝ × X)} (hm : Fin' μ m) :
    cutM μ (x, m) = m.restrict {p | p.1 < x.1} := by
  show Measure.sum (fun i => (part μ i m).restrict {p | p.1 < x.1}) = _
  rw [← Measure.restrict_sum _ (meas_lt x.1), sum_part μ hm]

variable [StandardBorelSpace X] [Inhabited X]

/-- **Mecke's formula for lists**: the sum over the points of a function of the point and of the points before it. The part before is read
through two numbers which do not see the enumeration. -/
theorem mecke_list (μ : Measure (ℝ × X)) [SigmaFinite μ] {Q₁ Q₂ : RawChain X → ℝ≥0∞} (h1 : Measurable Q₁) (h2 : Measurable Q₂)
    (i1 : Inv Q₁) (i2 : Inv Q₂) {g : (ℝ≥0∞ × ℝ≥0∞) × (ℝ × X) → ℝ≥0∞} (hg : Measurable g) :
    ∫⁻ r, ∑' n, (r n).elim 0 (fun p => g ((Q₁ (below p.1 r), Q₂ (below p.1 r)), p)) ∂poissonSeq μ =
      ∫⁻ p, ∫⁻ r, g ((Q₁ (below p.1 r), Q₂ (below p.1 r)), p) ∂poissonSeq μ ∂μ := by
  obtain ⟨V₁, m1, v1⟩ := factor μ h1 i1
  obtain ⟨V₂, m2, v2⟩ := factor μ h2 i2
  have hP := S04J0.isPoisson_poissonSeq μ
  have hpm := S04J0.measurable_pointMeasure (X := ℝ × X)
  obtain ⟨F, hF, key, add⟩ : ∃ F : (ℝ × X) → Measure (ℝ × X) → ℝ≥0∞, Measurable (Function.uncurry F) ∧
      (∀ r : RawChain X, Fin' μ (pointMeasure r) → ∀ p : ℝ × X, g ((Q₁ (below p.1 r), Q₂ (below p.1 r)), p) = F p (pointMeasure r)) ∧
      ∀ (m : Measure (ℝ × X)) (x : ℝ × X), Fin' μ m → F x (m + Measure.dirac x) = F x m := by
    refine ⟨fun x m => g ((V₁ (cutM μ (x, m)), V₂ (cutM μ (x, m))), x), ?_, fun r hr p => ?_, fun m x hr => ?_⟩
    · exact Measurable.comp (g := g) (f := fun q : (ℝ × X) × Measure (ℝ × X) => ((V₁ (cutM μ q), V₂ (cutM μ q)), q.1)) hg
        (((m1.comp (meas_cutM μ)).prodMk (m2.comp (meas_cutM μ))).prodMk measurable_fst)
    · have hb : Fin' μ (pointMeasure (below p.1 r)) := by rw [pm_below]; exact fin_restrict hr _
      dsimp only
      rw [cutM_eq μ p hr, ← pm_below, v1 _ hb, v2 _ hb]
    · have h' : Fin' μ (m + Measure.dirac x) := fun i => by
        rw [Measure.add_apply]; exact ENNReal.add_lt_top.2 ⟨hr i, measure_lt_top _ _⟩
      have e : cutM μ (x, m + Measure.dirac x) = cutM μ (x, m) := by
        rw [cutM_eq μ x h', cutM_eq μ x hr, Measure.restrict_add, restrict_dirac' (meas_lt x.1)]
        simp
      dsimp only
      rw [e]
  have hfin : ∀ᵐ r ∂poissonSeq μ, Fin' μ (pointMeasure r) := S04J1.ae_finite hP
  have hm := POIA.mecke hP hpm.aemeasurable hF
  have l : ∫⁻ r, ∑' n, (r n).elim 0 (fun p => g ((Q₁ (below p.1 r), Q₂ (below p.1 r)), p)) ∂poissonSeq μ =
      ∫⁻ r, ∫⁻ x, F x (pointMeasure r) ∂pointMeasure r ∂poissonSeq μ := by
    refine lintegral_congr_ae (hfin.mono fun r hr => ?_)
    have h3 := S04J0.lintegral_pointMeasure r (f := fun x => F x (pointMeasure r)) (Measurable.of_uncurry_right hF)
    refine Eq.trans (tsum_congr fun n => ?_) h3.symm
    cases r n with
    | none => rfl
    | some p => exact key r hr p
  rw [l, hm]
  refine lintegral_congr fun x => lintegral_congr_ae (hfin.mono fun r hr => ?_)
  exact (add _ x hr).trans (key r hr x).symm

/-! ## The Markov property at a label -/

omit [StandardBorelSpace X] [Inhabited X] in
theorem inten_after (ν : Measure X) [SFinite ν] {u : ℝ} (hu : 0 ≤ u) :
    (((volume.restrict (Ioi (0 : ℝ))).prod ν).restrict {p | u < p.1}).map (fun p => (p.1 + -u, p.2)) = (volume.restrict (Ioi (0 : ℝ))).prod ν := by
  have e1 : ((volume.restrict (Ioi (0 : ℝ))).prod ν).restrict {p | u < p.1} = (volume.restrict (Ioi u)).prod ν := by
    refine (S04C2B.restrict_intensity _ (B := Ioi u) measurableSet_Ioi).trans ?_
    rw [inter_eq_right.2 (Ioi_subset_Ioi hu)]
  rw [e1, S04C2B.map_move_intensity, add_neg_cancel]

/-- **Markov property**: the part up to `u` and the part after `u` are independent, the second is a copy of the chain. -/
theorem markov (ν : Measure X) [SigmaFinite ν] {Q₁ Q₂ : RawChain X → ℝ≥0∞} (h1 : Measurable Q₁) (h2 : Measurable Q₂)
    (i1 : Inv Q₁) (i2 : Inv Q₂) {u : ℝ} (hu : 0 ≤ u) :
    let P := poissonSeq ((volume.restrict (Ioi (0 : ℝ))).prod ν)
    ∫⁻ r, Q₁ (Sk04.upTo u r) * Q₂ (after u r) ∂P = (∫⁻ r, Q₁ (Sk04.upTo u r) ∂P) * ∫⁻ r, Q₂ r ∂P := by
  intro P
  set μ := (volume.restrict (Ioi (0 : ℝ))).prod ν with hμ
  obtain ⟨V₁, m1, v1⟩ := factor μ h1 i1
  obtain ⟨V₂, m2, v2⟩ := factor μ h2 i2
  have hP : Lev.IsPoisson pointMeasure μ P := S04J0.isPoisson_poissonSeq μ
  have hpm := S04J0.measurable_pointMeasure (X := ℝ × X)
  have hle := S04C2B.measurableSet_le' (X := X) u
  have hgt := S04C2B.measurableSet_gt' (X := X) u
  have hmv := S04C2B.measurable_move (X := X) (-u)
  have p2 : Lev.IsPoisson (fun r => pointMeasure (after u r)) μ P := by
    simp only [S04C2B.pointMeasure_after]
    have h := POIA.isPoisson_map (POIA.isPoisson_restrict hP hgt) hmv
    rwa [hμ, inten_after ν hu] at h
  have ma : Measurable fun r : RawChain X => pointMeasure (after u r) := by
    simp only [S04C2B.pointMeasure_after]
    exact (Measure.measurable_map _ hmv).comp ((POIA.measurable_restr hgt).comp hpm)
  have mu : Measurable fun r : RawChain X => pointMeasure (Sk04.upTo u r) := by
    simp only [S04C2B.pointMeasure_upTo]
    exact (POIA.measurable_restr hle).comp hpm
  have ind : IndepFun (fun r => pointMeasure (Sk04.upTo u r)) (fun r => pointMeasure (after u r)) P := by
    simp only [S04C2B.pointMeasure_upTo, S04C2B.pointMeasure_after]
    have h := POIA.indepFun_restrict hP hpm.aemeasurable hle hgt
      (Set.disjoint_left.2 fun p (h1 : p.1 ≤ u) (h2 : u < p.1) => absurd h1 (not_le.2 h2))
    exact h.comp measurable_id (Measure.measurable_map _ hmv)
  have f0 : ∀ᵐ r ∂P, Fin' μ (pointMeasure r) := S04J1.ae_finite hP
  have f1 : ∀ᵐ r ∂P, Fin' μ (pointMeasure (Sk04.upTo u r)) := f0.mono fun r hr => by
    rw [S04C2B.pointMeasure_upTo]; exact fin_restrict hr _
  have f2 : ∀ᵐ r ∂P, Fin' μ (pointMeasure (after u r)) := S04J1.ae_finite p2
  have e2 : ∫⁻ r, Q₂ r ∂P = ∫⁻ r, V₂ (pointMeasure (after u r)) ∂P := by
    rw [lintegral_congr_ae (f0.mono fun r hr => v2 r hr)]
    have := (POIA.identDistrib hP p2 hpm.aemeasurable ma.aemeasurable).comp m2
    exact this.lintegral_eq
  rw [e2, lintegral_congr_ae (f1.mono fun r hr => v1 _ hr),
    lintegral_congr_ae (g := fun r => V₁ (pointMeasure (Sk04.upTo u r)) * V₂ (pointMeasure (after u r)))
      ((f1.and f2).mono fun r hr => by dsimp only; rw [v1 _ hr.1, v2 _ hr.2])]
  exact lintegral_mul_eq_lintegral_mul_lintegral_of_indepFun (m1.comp mu) (m2.comp ma) (ind.comp m1 m2)

end CriticalFK.P286
