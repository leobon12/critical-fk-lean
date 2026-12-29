import CriticalFK.P210Types
import IGBlueprint.Lib.N5_3ExteriorWord
import IGBlueprint.Lib.N33_1FinBase
import IGBlueprint.Lib.N35_3DiskField

/-! P210 (Lemma 6.5): the field in a pocket of a node, in the chart `chart ∘ (-1/z)`, has the
law of the type of the child. -/
set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical
namespace CriticalFK.P210
open IGBlueprint InteractingSLE InteractingSLE.Impl

/-- The coordinate form of the exchange of the ends. -/
def xch : ℂ → ℂ := localCoord exchange

theorem ne_zero_of_H {z : ℂ} (hz : z ∈ H) : z ≠ 0 := fun h => by
  have h2 : 0 < z.im := hz
  rw [h] at h2; simp at h2

theorem xch_eq {z : ℂ} (hz : z ≠ 0) : xch z = -z⁻¹ := by
  show value (exchange (pt z)) = _
  rw [Lib.N33_1Fin.exchange_pt hz]; rfl

theorem inv_mem {z : ℂ} (hz : z ∈ H) : -z⁻¹ ∈ H := by
  have h2 : 0 < z.im := hz
  show 0 < (-z⁻¹).im
  rw [Complex.neg_im, Complex.inv_im, neg_div, neg_neg]
  exact div_pos h2 (Complex.normSq_pos.2 (ne_zero_of_H hz))

theorem xch_mem {z : ℂ} (hz : z ∈ H) : xch z ∈ H := by
  rw [xch_eq (ne_zero_of_H hz)]; exact inv_mem hz

theorem xch_xch {z : ℂ} (hz : z ∈ H) : xch (xch z) = z := by
  rw [xch_eq (ne_zero_of_H (xch_mem hz)), xch_eq (ne_zero_of_H hz)]; simp

theorem xch_diff : DifferentiableOn ℂ xch H :=
  (differentiableOn_id.inv fun _ hz => ne_zero_of_H hz).neg.congr fun _ hz => xch_eq (ne_zero_of_H hz)

theorem xch_inj : InjOn xch H := fun a ha b hb h => by rw [← xch_xch ha, h, xch_xch hb]

theorem xch_deriv {z : ℂ} (hz : z ∈ H) : deriv xch z ≠ 0 := by
  have h0 := ne_zero_of_H hz
  have h1 : xch =ᶠ[𝓝 z] fun w => -w⁻¹ := by
    filter_upwards [hWin.isOpen.mem_nhds hz] with w hw using xch_eq (ne_zero_of_H hw)
  rw [h1.deriv_eq, deriv.fun_neg, deriv_inv, neg_neg]
  exact inv_ne_zero (pow_ne_zero 2 h0)

theorem jump_inv {z : ℂ} (hz : z ∈ H) : jumpExt 0 (-z⁻¹) = 1 - jumpExt 0 z := by
  have h2 : 0 < z.im := hz
  have h3 : z⁻¹.im < 0 := by
    have : 0 < (-z⁻¹).im := inv_mem hz
    rw [Complex.neg_im] at this; linarith
  have h4 : z.arg ≠ π := fun h => by
    have := (Complex.arg_eq_pi_iff.1 h).2; linarith
  have h5 : (-z⁻¹).arg = π - z.arg := by
    rw [Complex.arg_neg_eq_arg_add_pi_of_im_neg h3, Complex.arg_inv, ite_eq_right h4]; ring
  rw [jumpExt_eq, jumpExt_eq, Complex.ofReal_zero, sub_zero, sub_zero, h5]
  field_simp

/-- The field read in the turned half-plane. -/
def turn : HField → HField := pullAdd hWin xch (fun _ => 0)

theorem turn_law {m : ℂ → ℝ} (hm : ContinuousOn m H) :
    HasLawOn (gffLaw hWin m) turn (gffLaw hWin fun z => m (-z⁻¹)) := by
  have h := Lib.N35_3.hasLawOn_pullAdd (U := hWin) (V := hWin) (f := xch) (fInv := xch) (m := m) (g := fun _ => 0)
    Lib.N4_1.hWin_adm' Lib.N4_1.hWin_adm' ⟨xch_diff, fun _ h => xch_mem h, xch_inj, fun z hz => ⟨xch z, xch_mem hz, xch_xch hz⟩⟩
    (fun _ h => xch_deriv h) (fun _ h => xch_mem h) (fun _ h => xch_xch h) (fun _ h => xch_xch h)
    (fun _ h => (xch_diff _ h).differentiableAt (hWin.isOpen.mem_nhds h))
    (fun _ h => (xch_diff _ h).differentiableAt (hWin.isOpen.mem_nhds h)) hm continuousOn_const
  have e : gffLaw hWin (fun z => m (-z⁻¹)) = gffLaw hWin fun z => m (xch z) + 0 :=
    Lib.N7_3Pocket.gffLaw_congr fun z hz => by rw [xch_eq (ne_zero_of_H hz), add_zero]
  rw [e]; exact h

theorem measurable_turn : Measurable turn :=
  Lib.N25_2.measurable_fld_iff.2 fun φ => by
    obtain ⟨P, -, hP, -⟩ := Lib.N4_6FieldCompose.pullAdd_rule (U := hWin) (V := hWin) (f := xch) (b := fun _ => 0)
      xch_diff xch_inj (fun _ h => xch_mem h) continuousOn_const
    show Measurable fun h => pullAdd hWin xch (fun _ => 0) h φ
    simp only [hP]
    exact (Lib.N25_2.measurable_eval (P φ)).add_const _

namespace Ty

/-- The mean of a child before the turn. -/
def flip (τ : Ty) (σ : Side) : ℂ → ℝ :=
  match τ.ct σ with
  | root => fun _ => 0
  | side .left => fun z => lam 4 * (1 - jumpExt 0 z)
  | side .right => fun z => lam 4 * -jumpExt 0 z
  | cell s => fun _ => s.sign * lam 4

theorem flip_turn (τ : Ty) (σ : Side) {z : ℂ} (hz : z ∈ H) : τ.flip σ (-z⁻¹) = (τ.ct σ).mean z := by
  unfold flip
  rcases τ.ct σ with _ | s | s
  · rfl
  · cases s
    · show lam 4 * (1 - jumpExt 0 (-z⁻¹)) = lam 4 * jumpExt 0 z
      rw [jump_inv hz]; ring
    · show lam 4 * -jumpExt 0 (-z⁻¹) = lam 4 * jumpExt 0 z + -lam 4
      rw [jump_inv hz]; ring
  · rfl

/-- Its boundary values. -/
def fbd (τ : Ty) (σ : Side) : ℝ → ℝ :=
  match τ.ct σ with
  | root => fun _ => 0
  | side .left => fun x => if x < 0 then lam 4 else 0
  | side .right => fun x => if x < 0 then 0 else -lam 4
  | cell s => fun _ => s.sign * lam 4

theorem flip_ext (τ : Ty) (σ : Side) : InteractingSLE.IsBoundedHarmonicExtension (τ.fbd σ) {0} (τ.flip σ) := by
  have hJ := harmonicOnNhd_jumpExt 0
  have hL : ∀ x : ℝ, x ∉ ({0} : Set ℝ) →
      Tendsto (jumpExt 0) (𝓝[QuantumZipper.H] (x : ℂ)) (𝓝 (if 0 ≤ x then 1 else 0)) :=
    fun x hx => tendsto_jumpExt fun h => hx h.symm
  unfold flip fbd
  rcases τ.ct σ with _ | s | s
  · exact ⟨InnerProductSpace.harmonicOnNhd_const 0, ⟨0, fun z _ => by simp⟩, fun x _ => tendsto_const_nhds⟩
  · cases s
    · refine ⟨harmonicOnNhd_const_mul _ ((InnerProductSpace.harmonicOnNhd_const (1 : ℝ)).sub hJ), ⟨lam 4, fun z hz => ?_⟩, fun x hx => ?_⟩
      · obtain ⟨h0, h1⟩ := jumpExt_mem_Icc 0 hz
        rw [abs_mul, abs_of_pos lam_pos, abs_of_nonneg (by linarith)]
        exact mul_le_of_le_one_right lam_pos.le (by linarith)
      · have h := ((hL x hx).const_sub 1).const_mul (lam 4)
        refine h.trans (le_of_eq ?_)
        show 𝓝 _ = 𝓝 (if x < 0 then lam 4 else 0)
        by_cases h0 : x < 0
        · rw [ite_eq_left h0, ite_eq_right (not_le.2 h0), sub_zero, mul_one]
        · rw [ite_eq_right h0, ite_eq_left (not_lt.1 h0), sub_self, mul_zero]
    · refine ⟨harmonicOnNhd_const_mul _ hJ.neg, ⟨lam 4, fun z hz => ?_⟩, fun x hx => ?_⟩
      · obtain ⟨h0, h1⟩ := jumpExt_mem_Icc 0 hz
        rw [abs_mul, abs_of_pos lam_pos, abs_neg, abs_of_nonneg h0]
        exact mul_le_of_le_one_right lam_pos.le h1
      · have h := ((hL x hx).neg).const_mul (lam 4)
        refine h.trans (le_of_eq ?_)
        show 𝓝 _ = 𝓝 (if x < 0 then 0 else -lam 4)
        by_cases h0 : x < 0
        · rw [ite_eq_left h0, ite_eq_right (not_le.2 h0), neg_zero, mul_zero]
        · rw [ite_eq_right h0, ite_eq_left (not_lt.1 h0), mul_neg, mul_one]
  · exact ⟨InnerProductSpace.harmonicOnNhd_const _, ⟨|s.sign * lam 4|, fun z _ => le_rfl⟩, fun x _ => tendsto_const_nhds⟩

/-- The data of a pocket on the side `σ`: those of the node on its base, `±λ` on its arc. -/
theorem pocket_data {τ : Ty} (h : τ.live) {p : Pocket} {c : Curve} (hp : p.ofChord c) {x : ℝ} (hx : x ≠ 0) :
    p.pocketHeights τ.word 4 x = τ.fbd p.side x := by
  unfold Pocket.pocketHeights
  have hb : x ∈ p.side.ray → p.atReal x ∈ p.side.ray := fun hxr => (Lib.N4_5ZE.base_pt hp hxr).2
  cases hs : p.side with
  | left =>
    rw [hs] at hb
    by_cases hxr : x ∈ Side.left.ray
    · have h1 := Lib.N4_5ZI.ray_left (p := p) hs (by rw [hs]; exact hxr)
      have h2 := Lib.N4_5ZI.ray_left (p := p) hs (by rw [hs]; exact hb hxr)
      rw [ite_eq_left hxr, heights_eq h h2.ne]
      rcases τ with _ | s | s
      · simp [bd, fbd, ct, Side.opp, h1]
      · cases s <;> simp [bd, fbd, ct, Side.opp, Side.sign, h1, h2]
      · exact h.elim
    · have h1 : ¬ x < 0 := not_lt.2 (Lib.N4_5ZI.not_ray_left (p := p) hs (by rw [hs]; exact hxr))
      rw [ite_eq_right hxr]
      rcases τ with _ | s | s
      · simp [fbd, ct, Side.opp, Side.sign, h1]
      · cases s <;> simp [fbd, ct, Side.opp, Side.sign, h1]
      · exact h.elim
  | right =>
    rw [hs] at hb
    by_cases hxr : x ∈ Side.right.ray
    · have h1 := (Lib.N4_5ZI.ray_right (p := p) hs (by rw [hs]; exact hxr)).le.not_gt
      have h2 := Lib.N4_5ZI.ray_right (p := p) hs (by rw [hs]; exact hb hxr)
      rw [ite_eq_left hxr, heights_eq h h2.ne']
      rcases τ with _ | s | s
      · simp [bd, fbd, ct, Side.opp, h1]
      · cases s <;> simp [bd, fbd, ct, Side.opp, Side.sign, h1, h2.le.not_gt]
      · exact h.elim
    · have h1 : x < 0 := lt_of_le_of_ne (Lib.N4_5ZI.not_ray_right (p := p) hs (by rw [hs]; exact hxr)) hx
      rw [ite_eq_right hxr]
      rcases τ with _ | s | s
      · simp [fbd, ct, Side.opp, Side.sign, h1]
      · cases s <;> simp [fbd, ct, Side.opp, Side.sign, h1]
      · exact h.elim

theorem flip_cont (τ : Ty) (σ : Side) : ContinuousOn (τ.flip σ) H := fun z hz =>
  ((τ.flip_ext σ).1 z hz).1.continuousAt.continuousWithinAt

/-- **The turned field of a pocket.** -/
theorem child_law {τ : Ty} (h : τ.live) {p : Pocket} {c : Curve} (hp : p.ofChord c) {P : Measure HField} [IsProbabilityMeasure P]
    (hP : PocketFields 4 τ.word c P) : HasLawOn P (fun H => turn (p.inPocket 4 H)) (τ.ct p.side).law := by
  have hg := hP.1 p ⟨hp, Or.inr (Or.inl τ.word_legal)⟩
  have hm : InteractingSLE.IsBoundedHarmonicExtension (p.pocketHeights τ.word 4) (p.changes τ.word) (τ.flip p.side) := by
    refine ⟨(τ.flip_ext p.side).1, (τ.flip_ext p.side).2.1, fun x hx => ?_⟩
    have hx0 : x ≠ 0 := fun he => hx (he ▸ mem_insert _ _)
    rw [pocket_data h hp hx0]
    exact (τ.flip_ext p.side).2.2 x hx0
  have hl : LocallyIntegrableOn (τ.flip p.side) (points hWin) :=
    (show ContinuousOn (τ.flip p.side) (points hWin) from τ.flip_cont _).locallyIntegrableOn hWin.isOpen.measurableSet
  have h1 : P.map (p.inPocket 4) = gffLaw hWin (τ.flip p.side) := Lib.N4_1.map_eq_gffLaw' hl ⟨inferInstance, hg.1, hg.2 _ hm⟩
  have h2 := turn_law (τ.flip_cont p.side)
  refine ⟨(measurable_turn.comp hg.1).aemeasurable, ?_⟩
  rw [show (fun H => turn (p.inPocket 4 H)) = turn ∘ p.inPocket 4 from rfl, ← Measure.map_map measurable_turn hg.1, h1, h2.2]
  exact Lib.N7_3Pocket.gffLaw_congr fun z hz => τ.flip_turn _ hz

end Ty
end CriticalFK.P210
