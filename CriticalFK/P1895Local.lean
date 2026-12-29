import CriticalFK.P1895Fam
import CriticalFK.P1895Cut

/-! P1895: the difference of the signed counts of two wall systems which have the same directed loops inside a window: on a connected part it is, for small
scales, the integral of a function with finitely many jumps along the loops which leave the window, up to a multiple of π times the mass. -/
noncomputable section
open Set MeasureTheory Filter Topology IGBlueprint
open scoped ENNReal NNReal Classical
namespace CriticalFK.P1895
open S10 P1166

/-- Height function of the loop L of S. -/
def jump (S : WallSystem) (L : ST3.Loop) (z : ℂ) : ℝ :=
  if h : ∃ W, Occurs S W ∧ W.loop = L then (if pt z ∈ awayRegion L poleLoop then Real.pi * leftSign h.choose else 0) else 0

variable {p : Bool} {S T : WallSystem}

theorem jump_eq (hS : ValidSystem p S) {W : S10.Wall} (hW : Occurs S W) (z : ℂ) :
    jump S W.loop z = if pt z ∈ awayRegion W.loop poleLoop then Real.pi * leftSign W else 0 := by
  have h : ∃ V, Occurs S V ∧ V.loop = W.loop := ⟨W, hW, rfl⟩
  rw [jump, dite_eq_left h, wall_unique hS h.choose_spec.1 hW h.choose_spec.2]

theorem jump_none {L : ST3.Loop} (h : ¬ ∃ W, Occurs S W ∧ W.loop = L) (z : ℂ) : jump S L z = 0 := by rw [jump, dite_eq_right h]

theorem jump_pi (S : WallSystem) (L : ST3.Loop) (z : ℂ) : ∃ j : ℤ, jump S L z = Real.pi * j := by
  unfold jump leftSign
  split_ifs
  exacts [⟨1, by norm_num⟩, ⟨-1, by norm_num⟩, ⟨0, by simp⟩, ⟨0, by simp⟩]

theorem measurable_jump (S : WallSystem) (L : ST3.Loop) : Measurable (jump S L) := by
  unfold jump
  split_ifs with h
  · exact Measurable.ite ((isOpen_awayRegion L poleLoop).preimage OnePoint.continuous_coe).measurableSet measurable_const measurable_const
  · exact measurable_const

theorem abs_jump (S : WallSystem) (L : ST3.Loop) (z : ℂ) : |jump S L z| ≤ Real.pi := by
  have hp := Real.pi_pos
  unfold jump
  split_ifs
  · rw [abs_mul, abs_leftSign, mul_one, abs_of_pos hp]
  · simpa using hp.le
  · simpa using hp.le

theorem jump_integrable (S : WallSystem) (L : ST3.Loop) : LocallyIntegrable (jump S L) := by
  refine (locallyIntegrable_const (Real.pi)).mono (measurable_jump S L).aestronglyMeasurable (ae_of_all _ fun z => ?_)
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos Real.pi_pos]; exact abs_jump S L z

/-- The jump paired with a test. -/
theorem val_jump (hS : ValidSystem p S) (hp : ∀ W, Occurs S W → pole ∉ W.loop.trace) (χ : ℂ → ℝ) (L : ST3.Loop) :
    val χ S L = ∫ z, jump S L z * χ z := by
  by_cases h : ∃ W, Occurs S W ∧ W.loop = L
  · obtain ⟨W, hW, rfl⟩ := h
    have hm : MeasurableSet (pt ⁻¹' awayRegion W.loop poleLoop) := ((isOpen_awayRegion W.loop poleLoop).preimage OnePoint.continuous_coe).measurableSet
    rw [val_eq hS hW, term, inMass, awayMass, ite_eq_right (ne_poleLoop (hp W hW)), ← integral_const_mul, ← integral_indicator hm]
    refine integral_congr_ae (ae_of_all _ fun z => ?_)
    show _ = jump S W.loop z * χ z
    rw [jump_eq hS hW]
    by_cases hz : pt z ∈ awayRegion W.loop poleLoop
    · simp only [indicator_of_mem (show z ∈ pt ⁻¹' awayRegion W.loop poleLoop from hz), ite_eq_left hz, heightGap]; ring
    · simp only [indicator_of_notMem (show z ∉ pt ⁻¹' awayRegion W.loop poleLoop from hz), ite_eq_right hz, zero_mul]
  · rw [val_none h]; simp [jump_none h]

/-- The jump is constant on a connected set which misses the loop. -/
theorem jump_const (S : WallSystem) {L : ST3.Loop} {E : Set ℂ} (hE : IsPreconnected (pt '' E)) (hd : Disjoint (pt '' E) L.trace) :
    ∃ j : ℤ, ∀ z ∈ E, jump S L z = Real.pi * j := by
  rcases E.eq_empty_or_nonempty with rfl | ⟨w, hw⟩
  · exact ⟨0, fun z hz => absurd hz (notMem_empty z)⟩
  obtain ⟨j, hj⟩ := jump_pi S L w
  refine ⟨j, fun z hz => ?_⟩
  rw [← hj]
  have h1 : pt z ∈ awayRegion L poleLoop ↔ pt w ∈ awayRegion L poleLoop := by
    have hc : connectedComponentIn L.traceᶜ (pt z) = connectedComponentIn L.traceᶜ (pt w) :=
      connectedComponentIn_eq (hE.subset_connectedComponentIn (mem_image_of_mem _ hz) (fun x hx hx2 => hd.le_bot ⟨hx, hx2⟩) (mem_image_of_mem _ hw))
    refine ⟨fun h => ⟨fun h2 => hd.le_bot ⟨mem_image_of_mem _ hw, h2⟩, hc ▸ h.2⟩, fun h => ⟨fun h2 => hd.le_bot ⟨mem_image_of_mem _ hz, h2⟩, hc ▸ h.2⟩⟩
  unfold jump
  simp only [h1]

/-- The loops of S which leave U and meet C. -/
def crossing (S : WallSystem) (U : Window) (C : Set ℂ) : Set ST3.Loop :=
  {L | (∃ W, Occurs S W ∧ W.loop = L) ∧ ¬ L.trace ⊆ onSphere U ∧ (L.trace ∩ pt '' C).Nonempty}

theorem crossing_mono {U : Window} {C D : Set ℂ} (h : C ⊆ D) : crossing S U C ⊆ crossing S U D :=
  fun _ hL => ⟨hL.1, hL.2.1, hL.2.2.mono (inter_subset_inter_right _ (image_mono h))⟩

/-- Crossing loops are large. -/
theorem crossing_big {U : Window} {C : Set ℂ} (hC : IsCompact C) (hCU : C ⊆ points U) :
    ∃ δ > 0, ∀ S, crossing S U C ⊆ bigL δ S := by
  obtain ⟨δ, hδ, h⟩ := (hC.image OnePoint.continuous_coe).exists_thickening_subset_open (P202.isOpen_onSphere U) (image_mono hCU)
  refine ⟨δ, hδ, fun S L hL => ⟨hL.1, ?_⟩⟩
  obtain ⟨x, hx, hxC⟩ := hL.2.2
  obtain ⟨y, hy, hyU⟩ := not_subset.1 hL.2.1
  by_contra hn
  refine hyU (h (Metric.mem_thickening_iff.2 ⟨x, hxC, ?_⟩))
  exact (Metric.dist_le_diam_of_mem (P170.trace_isCompact L).isBounded hy hx).trans_lt (not_le.1 hn)

theorem crossing_finite (hS : ValidSystem p S) {U : Window} {C : Set ℂ} (hC : IsCompact C) (hCU : C ⊆ points U) : (crossing S U C).Finite := by
  obtain ⟨δ, hδ, h⟩ := crossing_big hC hCU
  exact (bigL_finite hS hδ).subset (h S)

/-- The same directed loops inside U. -/
def InsideSame (U : Window) (S T : WallSystem) : Prop := ∀ L : ST3.Loop, L.trace ⊆ onSphere U → jump S L = jump T L

theorem test_mul {g : ℂ → ℝ} (hg : LocallyIntegrable g) (χ : PlaneTest) : Integrable fun z => g z * χ z := by
  have hc := χ.hasCompactSupport
  have h1 : IntegrableOn (fun z => g z * χ z) (tsupport χ) := (hg.integrableOn_isCompact hc.isCompact).mul_continuousOn χ.contDiff.continuous.continuousOn hc.isCompact
  exact (integrableOn_iff_integrable_of_support_subset ((Function.support_mul_subset_right _ _).trans (subset_tsupport _))).1 h1

/-- Sum of the jumps along finitely many loops. -/
def step (F : Finset ST3.Loop) (S : WallSystem) (z : ℂ) : ℝ := ∑ L ∈ F, jump S L z

theorem step_integrable (F : Finset ST3.Loop) (S : WallSystem) : LocallyIntegrable (step F S) :=
  locallyIntegrable_finsetSum F fun L _ => jump_integrable S L

theorem step_test (F : Finset ST3.Loop) (S : WallSystem) (χ : PlaneTest) : ∫ z, step F S z * χ z = ∑ L ∈ F, ∫ z, jump S L z * χ z := by
  simp only [step, Finset.sum_mul]
  exact integral_finsetSum _ fun L _ => test_mul (jump_integrable S L) χ

/-- **The difference of the counts on a connected part.** -/
theorem cut_diff (hS : ValidSystem p S) (hT : ValidSystem p T) (pS : ∀ W, Occurs S W → pole ∉ W.loop.trace) (pT : ∀ W, Occurs T W → pole ∉ W.loop.trace)
    {U : Window} (hin : InsideSame U S T) {E C : Set ℂ} (hE : IsPreconnected E) (hEC : E ⊆ C) (hC : IsCompact C) (hCU : C ⊆ points U)
    (F G : Finset ST3.Loop) (hF : (F : Set ST3.Loop) = crossing S U E) (hG : (G : Set ST3.Loop) = crossing T U E) :
    ∃ δ > 0, ∀ ε, 0 < ε → ε ≤ δ → ∀ χ : PlaneTest, tsupport χ ⊆ E → ∃ m : ℤ,
      cut χ ε S - cut χ ε T = (∫ z, (step F S z - step G T z) * χ z) + Real.pi * m * mass χ := by
  obtain ⟨δ, hδ, hb⟩ := crossing_big hC hCU
  refine ⟨δ, hδ, fun ε hε hεδ χ hχ => ?_⟩
  have hK : IsPreconnected (pt '' E) := hE.image _ OnePoint.continuous_coe.continuousOn
  -- a loop which is not inside U and is no crossing loop
  have off : ∀ {R : WallSystem} {L : ST3.Loop}, ValidSystem p R → (∀ W, Occurs R W → pole ∉ W.loop.trace) → ¬ L.trace ⊆ onSphere U → L ∉ crossing R U E →
      ∃ m : ℤ, val χ R L = Real.pi * m * mass χ := by
    intro R L hR pR hL hn
    by_cases h : ∃ W, Occurs R W ∧ W.loop = L
    · have hd : Disjoint (pt '' E) L.trace := by
        rw [disjoint_iff_inter_eq_empty, inter_comm]
        exact not_nonempty_iff_eq_empty.1 fun h2 => hn ⟨h, hL, h2⟩
      obtain ⟨j, hj⟩ := jump_const R hK hd
      refine ⟨j, ?_⟩
      rw [val_jump hR pR, mass, ← integral_const_mul]
      refine integral_congr_ae (ae_of_all _ fun z => ?_)
      by_cases hz : z ∈ E
      · simp only [hj z hz]
      · simp only [image_eq_zero_of_notMem_tsupport fun h2 => hz (hχ h2), mul_zero]
    · exact ⟨0, by rw [val_none h]; simp⟩
  let H := (bigL_finite hS hε).toFinset ∪ (bigL_finite hT hε).toFinset
  have hbig : ∀ {R : WallSystem} {L : ST3.Loop}, L ∈ crossing R U E → L ∈ bigL ε R := fun {R L} hL => by
    have := hb R (crossing_mono hEC hL)
    exact ⟨this.1, hεδ.trans this.2⟩
  have hFH : F ⊆ H := fun L hL => by
    have := hbig (hF ▸ hL : L ∈ crossing S U E)
    simp [H, this]
  have hGH : G ⊆ H := fun L hL => by
    have := hbig (hG ▸ hL : L ∈ crossing T U E)
    simp [H, this]
  -- each loop of H
  have key : ∀ L ∈ H, ∃ m : ℤ, ((if ε ≤ L.diameter then val χ S L else 0) - if ε ≤ L.diameter then val χ T L else 0) =
      ((if L ∈ F then val χ S L else 0) - if L ∈ G then val χ T L else 0) + Real.pi * m * mass χ := by
    intro L hL
    have hd : ε ≤ L.diameter := by
      rcases Finset.mem_union.1 hL with h | h
      · exact ((Set.Finite.mem_toFinset _).1 h).2
      · exact ((Set.Finite.mem_toFinset _).1 h).2
    have eF : L ∈ F ↔ L ∈ crossing S U E := by rw [← hF]; rfl
    have eG : L ∈ G ↔ L ∈ crossing T U E := by rw [← hG]; rfl
    rw [ite_eq_left hd, ite_eq_left hd]
    by_cases hU : L.trace ⊆ onSphere U
    · refine ⟨0, ?_⟩
      rw [ite_eq_right (fun h => (eF.1 h).2.1 hU), ite_eq_right (fun h => (eG.1 h).2.1 hU), val_jump hS pS, val_jump hT pT, hin L hU]
      simp
    · by_cases h1 : L ∈ F <;> by_cases h2 : L ∈ G
      · exact ⟨0, by simp [h1, h2]⟩
      · obtain ⟨m, hm⟩ := off hT pT hU fun h => h2 (eG.2 h)
        exact ⟨-m, by simp only [h1, h2, ite_true, ite_false, hm]; push_cast; ring⟩
      · obtain ⟨m, hm⟩ := off hS pS hU fun h => h1 (eF.2 h)
        exact ⟨m, by simp only [h1, h2, ite_true, ite_false, hm]; ring⟩
      · obtain ⟨m, hm⟩ := off hT pT hU fun h => h2 (eG.2 h)
        obtain ⟨m', hm'⟩ := off hS pS hU fun h => h1 (eF.2 h)
        exact ⟨m' - m, by simp only [h1, h2, ite_false, hm, hm']; push_cast; ring⟩
  choose! m hm using key
  refine ⟨∑ L ∈ H, m L, ?_⟩
  rw [cut_sum hS χ ε H (by intro L hL; simp [H, hL]), cut_sum hT χ ε H (by intro L hL; simp [H, hL]), ← Finset.sum_sub_distrib, Finset.sum_congr rfl hm,
    Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_ite_mem, Finset.sum_ite_mem, Finset.inter_eq_right.2 hFH, Finset.inter_eq_right.2 hGH]
  congr 1
  · simp only [sub_mul]
    rw [integral_sub (test_mul (step_integrable F S) χ) (test_mul (step_integrable G T) χ), step_test, step_test]
    simp only [val_jump hS pS, val_jump hT pT]
  · rw [← Finset.sum_mul, ← Finset.mul_sum]; push_cast; rfl

end CriticalFK.P1895
