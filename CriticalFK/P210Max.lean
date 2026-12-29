import CriticalFK.P210Nodes
import IGBlueprint.Lib.N48_3FinDrm
import IGBlueprint.Lib.N11_1FinPair
import IGBlueprint.Lib.N4_1CorrA
import IGBlueprint.Lib.N6_5Exchange

/-! P210 (Lemma 6.5): along a chain of nodes which are not cells the mean changes its sign at each
step, and its absolute value does not decrease (maximum principle). -/
set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical
namespace CriticalFK.P210
open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N3_2 IGBlueprint.Lib.N5_3 InteractingSLE.Impl
open InnerProductSpace (HarmonicOnNhd HarmonicAt)

theorem Cht.tendsto_rim {F : SphereMap} (hF : Cht F) {x a : ℂ} (hx : pt x ∈ closure half) (e : F (pt x) = pt a) :
    Tendsto (localCoord F) (𝓝[H] x) (𝓝[H] a) := by
  refine tendsto_nhdsWithin_iff.2 ⟨?_, eventually_mem_nhdsWithin.mono fun z hz => (hF.at_pt hz).2⟩
  refine (OnePoint.isOpenEmbedding_coe (X := ℂ)).isInducing.tendsto_nhds_iff.2 ?_
  have h1 : Tendsto pt (𝓝[H] x) (𝓝[closure half] (pt x)) :=
    tendsto_nhdsWithin_iff.2 ⟨(OnePoint.continuous_coe.tendsto x).mono_left nhdsWithin_le_nhds,
      eventually_mem_nhdsWithin.mono fun z hz => subset_closure (pt_half.2 hz)⟩
  have h2 := (hF.cont (pt x) hx).tendsto.comp h1
  rw [e] at h2
  exact h2.congr' (eventually_mem_nhdsWithin.mono fun z hz => (hF.at_pt hz).1.symm)

/-- **Maximum principle** for bounded functions, with the exceptional boundary points zero and infinity. -/
theorem hp_max {D : ℂ → ℝ} (hD : HarmonicOnNhd D H) {M : ℝ} (hM : ∀ z ∈ H, D z ≤ M)
    (hb : ∀ x : ℝ, x ≠ 0 → ∀ η > 0, ∀ᶠ z in 𝓝[H] (x : ℂ), D z ≤ η) : ∀ z ∈ H, D z ≤ 0 := by
  let B := N11_1FinRail.bars {0}
  have key : ∀ ε > 0, ∀ z ∈ H, D z - ε * B z ≤ 0 := by
    intro ε hε
    refine N48_3Fin.half_max ?_ (fun x η hη => ?_) fun η hη => ?_
    · intro z hz
      exact (hD z hz).sub ((N11_1FinRail.bars_harm {0} hz).const_smul (c := ε))
    · by_cases hx : x = 0
      · subst hx
        have h1 := N11_1FinRail.bars_blow (B := {0}) (𝒰 := 𝓝[H] ((0 : ℝ) : ℂ)) (N := fun z => z) (eventually_mem_nhdsWithin.mono fun z hz => hz)
          (Or.inl ⟨0, by simp, tendsto_id.mono_left nhdsWithin_le_nhds⟩)
        filter_upwards [h1.eventually_ge_atTop (M / ε), eventually_mem_nhdsWithin] with z h2 h3
        have h4 := hM z h3
        have h5 : M ≤ ε * B z := by rw [div_le_iff₀ hε] at h2; linarith [mul_comm (B z) ε]
        linarith
      · filter_upwards [hb x hx η hη, eventually_mem_nhdsWithin] with z h2 h3
        have := mul_nonneg hε.le (N11_1FinRail.bars_nonneg {0} (ζ := z) h3)
        show D z - ε * B z ≤ η
        linarith
    · have h1 := N11_1FinRail.bars_blow (B := {0}) (𝒰 := cocompact ℂ ⊓ 𝓟 H) (N := fun z => z) (eventually_inf_principal.2 (Eventually.of_forall fun z hz => hz))
          (Or.inr ((tendsto_norm_cocompact_atTop).mono_left inf_le_left))
      filter_upwards [h1.eventually_ge_atTop (M / ε), eventually_inf_principal.2 (Eventually.of_forall fun z hz => hz)] with z h2 h3
      have h4 := hM z h3
      have h5 : M ≤ ε * B z := by rw [div_le_iff₀ hε] at h2; linarith [mul_comm (B z) ε]
      linarith
  intro z hz
  have hB := N11_1FinRail.bars_nonneg {0} (ζ := z) hz
  by_contra h
  rw [not_le] at h
  have h1 := key (D z / (2 * (B z + 1))) (by positivity) z hz
  have h2 : D z / (2 * (B z + 1)) * B z ≤ D z / 2 := by
    rw [div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) (by norm_num)]
    nlinarith
  linarith

/-- The boundary value of the jump function read in the chart of a pocket at a base point. -/
theorem jump_base {p : Pocket} {c : Curve} (hp : p.ofChord c) {x : ℝ} (hx : -x⁻¹ ∈ p.side.ray) :
    Tendsto (fun z => jumpExt 0 (localCoord (p.chart ∘ exchange) z)) (𝓝[H] (x : ℂ)) (𝓝 (if p.side = .left then 0 else 1)) := by
  have hx0 : x ≠ 0 := by
    rintro rfl
    have h : 0 < p.side.sign * -(0 : ℝ)⁻¹ := hx
    simp at h
  obtain ⟨h1, h2⟩ := N4_5ZE.base_pt hp hx
  set a := N4_5ZE.hR p (-x⁻¹)
  have ha0 : a ≠ 0 := by intro h; rw [h] at h2; have h : 0 < p.side.sign * (0 : ℝ) := h2; simp at h
  have h3 := ((Cht.pocket hp).comp .exch).tendsto_rim (x := x) (a := a) (N9_8.realPt_mem_closure_half x)
    (show p.chart (exchange (realPt x)) = realPt a by rw [N6_5.exchange_realPt hx0, h1])
  have h4 := (InteractingSLE.Impl.tendsto_jumpExt (b := 0) (t := a) ha0.symm).comp h3
  refine h4.trans (le_of_eq (congrArg 𝓝 ?_))
  have h5 : 0 < p.side.sign * a := h2
  cases hs : p.side <;> rw [hs] at h5 <;> simp only [Side.sign] at h5
  · rw [ite_eq_right (by linarith : ¬ (0 : ℝ) ≤ a)]; simp
  · rw [ite_eq_left (by linarith : (0 : ℝ) ≤ a)]; simp

/-- **The absolute mean does not decrease** at a step from a node to a child which is not a cell. -/
theorem mean_grow {p : Pocket} {c : Curve} (hp : p.ofChord c) {z : ℂ} (hz : z ∈ H) :
    |(Ty.side p.side).mean (localCoord (p.chart ∘ exchange) z)| ≤ |(Ty.side p.side.opp).mean z| := by
  have hF := (Cht.pocket hp).comp .exch
  have hl := Ty.lam_pos
  have hJ := InteractingSLE.Impl.harmonicOnNhd_jumpExt 0
  have hJF : HarmonicOnNhd (fun z => jumpExt 0 (localCoord (p.chart ∘ exchange) z)) H := fun w hw =>
    N4_1.harmonicAt_comp (hJ _ (hF.at_pt hw).2) (hF.hol.analyticAt (hWin.isOpen.mem_nhds hw))
  have h01 := fun w (hw : w ∈ H) => InteractingSLE.Impl.jumpExt_mem_Icc 0 hw
  have h01F := fun w (hw : w ∈ H) => InteractingSLE.Impl.jumpExt_mem_Icc 0 (hF.at_pt hw).2
  have hL : ∀ x : ℝ, x ≠ 0 → Tendsto (jumpExt 0) (𝓝[H] (x : ℂ)) (𝓝 (if 0 ≤ x then 1 else 0)) :=
    fun x hx => InteractingSLE.Impl.tendsto_jumpExt fun h => hx h.symm
  have e1 : ∀ w ∈ H, |(Ty.side .left).mean w| = lam 4 * jumpExt 0 w := fun w hw => by
    show |lam 4 * jumpExt 0 w| = _; rw [abs_of_nonneg (mul_nonneg hl.le (h01 w hw).1)]
  have e2 : ∀ w ∈ H, |(Ty.side .right).mean w| = lam 4 * (1 - jumpExt 0 w) := fun w hw => by
    show |lam 4 * jumpExt 0 w + -lam 4| = _
    rw [abs_of_nonpos (by nlinarith [(h01 w hw).2])]; ring
  cases hs : p.side with
  | left =>
    show _ ≤ |(Ty.side .right).mean z|
    rw [e1 _ (hF.at_pt hz).2, e2 z hz]
    refine mul_le_mul_of_nonneg_left ?_ hl.le
    have := hp_max (D := fun w => jumpExt 0 (localCoord (p.chart ∘ exchange) w) - (1 - jumpExt 0 w)) (M := 2)
      (fun w hw => (hJF w hw).sub (((InnerProductSpace.harmonicOnNhd_const (1 : ℝ)) w hw).sub (hJ w hw)))
      (fun w hw => by linarith [(h01 w hw).2, (h01F w hw).2]) (fun x hx η hη => ?_) z hz
    · linarith
    · rcases lt_or_gt_of_ne hx with h | h
      · have h1 := (hL x hx).eventually (eventually_le_nhds (b := η) (by rw [ite_eq_right (not_le.2 h)]; exact hη))
        filter_upwards [h1, eventually_mem_nhdsWithin] with w w1 w2
        linarith [(h01F w w2).2]
      · have h1 := (jump_base hp (x := x) (by
          show 0 < p.side.sign * -x⁻¹
          rw [hs]; simp only [Side.sign]; have := inv_pos.2 h; linarith)).eventually (eventually_le_nhds (b := η) (by rw [ite_eq_left hs]; exact hη))
        filter_upwards [h1, eventually_mem_nhdsWithin] with w w1 w2
        linarith [(h01 w w2).2]
  | right =>
    show _ ≤ |(Ty.side .left).mean z|
    rw [e2 _ (hF.at_pt hz).2, e1 z hz]
    refine mul_le_mul_of_nonneg_left ?_ hl.le
    have := hp_max (D := fun w => (1 - jumpExt 0 (localCoord (p.chart ∘ exchange) w)) - jumpExt 0 w) (M := 2)
      (fun w hw => (((InnerProductSpace.harmonicOnNhd_const (1 : ℝ)) w hw).sub (hJF w hw)).sub (hJ w hw))
      (fun w hw => by linarith [(h01 w hw).1, (h01F w hw).1]) (fun x hx η hη => ?_) z hz
    · linarith
    · rcases lt_or_gt_of_ne hx with h | h
      · have h1 := (jump_base hp (x := x) (by
          show 0 < p.side.sign * -x⁻¹
          rw [hs]; simp only [Side.sign]; have := inv_lt_zero.2 h; linarith)).eventually (eventually_ge_nhds (b := 1 - η) (by rw [ite_eq_right (by rw [hs]; simp)]; linarith))
        filter_upwards [h1, eventually_mem_nhdsWithin] with w w1 w2
        linarith [(h01 w w2).1]
      · have h1 := (hL x hx).eventually (eventually_ge_nhds (b := 1 - η) (by rw [ite_eq_left h.le]; linarith))
        filter_upwards [h1, eventually_mem_nhdsWithin] with w w1 w2
        linarith [(h01F w w2).1]

end CriticalFK.P210
