import CriticalFK.P2262Place
import CriticalFK.P2262Null

/-! P2262, part 5: the bridges of one path of the split avoid a fixed null set of heights (`corner_jump`), hence they do not land at a lost place, if the callers above are fixed (`split_fall`). -/
set_option autoImplicit false
noncomputable section
open Set MeasureTheory Filter Topology
open scoped ENNReal NNReal Classical
namespace CriticalFK.P2262
open S08 S07 I01 P1645 P143 P1644
open P1153 (path tot)

theorem corner_jump {z : ℝ × ℝ} (hz : z ∈ F04.positiveQuadrant) {N : Set ℝ} (hN : volume N = 0) :
    ∀ᵐ v ∂cornerLaw z, ∀ t : ℝ≥0, (t : ℝ≥0∞) < v.1 → ∀ i, J (two v.2 i).val t → (two v.2 i).val t - (two v.2 i).val 0 ∉ N := by
  obtain ⟨hP, hL⟩ := P149.L5_1_of
  obtain ⟨hQ, -, -⟩ := hL z hz
  set M := toMeasurable volume N with hM
  have M0 : volume M = 0 := by rw [hM, measure_toMeasurable, hN]
  have hMm : MeasurableSet M := measurableSet_toMeasurable _ _
  have h0 : ∀ᵐ w ∂rawCauchyLaw, ∀ t i, J (two w i).val t → (two w i).val t - (two w i).val 0 ∉ M := by
    obtain ⟨μ, hμ, hpair⟩ := raw_pair hP
    have := hμ.prob
    have one : ∀ᵐ w ∂μ, ∀ t, J w.val t → w.val t - w.val 0 ∉ M := by
      filter_upwards [jump_null hμ M0, hμ.levy.zero] with w h1 h2 t ht
      have h2 : w.val 0 = 0 := h2
      rw [h2, sub_zero]; exact h1 t ht
    filter_upwards [hpair.quasiMeasurePreserving.ae (Measure.quasiMeasurePreserving_fst.ae one), hpair.quasiMeasurePreserving.ae (Measure.quasiMeasurePreserving_snd.ae one)] with w h1 h2 t i
    fin_cases i
    · exact h1 t
    · exact h2 t
  have h1 : ∀ᵐ v ∂cornerLaw z, ∀ n : ℕ, (TopologicalSpace.denseSeq ℝ≥0 n : ℝ≥0∞) < v.1 →
      v.2 ∉ {w : RawPath | ∃ t : ℝ≥0, t < TopologicalSpace.denseSeq ℝ≥0 n ∧ ∃ i, J (two w i).val t ∧ (two w i).val t - (two w i).val 0 ∈ M} := by
    refine ae_all_iff.2 fun n => transfer hQ (fun ν _ => ?_) ?_ _ ?_
    · have hk : ∀ i, Measurable fun p : RawPath × ℝ≥0 => two p.1 i := fun i => (measurable_pi_apply i).comp (measurable_two.comp measurable_fst)
      refine MoT.Pf.S18_N7m.nullMeasurableSet_proj (Y := ℝ≥0) ν (E := {p : RawPath × ℝ≥0 | p.2 < TopologicalSpace.denseSeq ℝ≥0 n ∧ ∃ i, J (two p.1 i).val p.2 ∧ (two p.1 i).val p.2 - (two p.1 i).val 0 ∈ M}) ?_
      refine (measurableSet_lt measurable_snd measurable_const).inter ?_
      have e : {p : RawPath × ℝ≥0 | ∃ i, J (two p.1 i).val p.2 ∧ (two p.1 i).val p.2 - (two p.1 i).val 0 ∈ M} = ⋃ i, {p : RawPath × ℝ≥0 | J (two p.1 i).val p.2 ∧ (two p.1 i).val p.2 - (two p.1 i).val 0 ∈ M} := by
        ext p; simp only [mem_ofPred_eq, mem_iUnion]
      change MeasurableSet {p : RawPath × ℝ≥0 | ∃ i, J (two p.1 i).val p.2 ∧ (two p.1 i).val p.2 - (two p.1 i).val 0 ∈ M}
      rw [e]
      exact .iUnion fun i => (meas_J (hk i) measurable_snd).inter (((meas_val (hk i) measurable_snd).sub (meas_val (hk i) measurable_const)) hMm)
    · filter_upwards [h0] with w hw
      rintro ⟨t, -, i, a, b⟩
      exact hw t i a b
    · rintro w w' c h ⟨t, ht, i, a, b⟩
      have H := sh_two h i
      refine ⟨t, ht, i, H.jump (two w i).property ht a, ?_⟩
      rw [H _ ht, H 0 (zero_le.trans_lt ht), add_sub_add_left_eq_sub]
      exact b
  filter_upwards [h1] with v hv t ht i a b
  obtain ⟨n, h2, h3⟩ := exists_dn ht
  exact hv n h3 ⟨t, h2, i, a, subset_toMeasurable _ _ b⟩

/-- Affine maps keep null sets. -/
theorem ae_affine {A : ℝ → Prop} (h : ∀ᵐ c, A c) {s : ℝ} (hs : s ≠ 0) (d : ℝ) : ∀ᵐ x : ℝ, A (x * s + d) := by
  have h1 : ∀ᵐ c : ℝ, A (c + d) := by simpa only [add_comm] using P2219.ae_add h d
  refine (show Measure.QuasiMeasurePreserving (fun x : ℝ => x * s) volume volume from ⟨by fun_prop, ?_⟩).ae h1
  rw [Real.map_volume_mul_right hs]
  exact Measure.smul_absolutelyContinuous

/-- **One path of the split**, below fixed callers. -/
theorem split_fall {n : ℕ} {w : ℕ → S12.SidePath} {r : ℕ → ℝ} (H : ∀ i < n, Miss (w i)) (ρ L : ℝ) : ∀ᵐ v ∂uniformSplitLaw 1, ¬ Fall n w r (P661.limPath v L) ρ := by
  have hk : Measurable fun u : ℝ => cornerLaw (1 * u, 1 * (1 - u)) := (P165.measurable_cornerLaw P149.L5_1_of).comp (by fun_prop)
  have hf := finite_split
  have hn : NullMeasurableSet {v | ¬ Fall n w r (P661.limPath v L) ρ} (uniformSplitLaw 1) :=
    (fall_null (X := CornerPath) (uniformSplitLaw 1) (w := fun _ => w) (r := fun _ => r) (ρ := fun _ => ρ) (fun _ => measurable_const) (fun _ => measurable_const) (P1677.measurable_lim L) measurable_const n).compl
  -- the heights which are not allowed
  let D : Pick → ℝ → ℝ := fun q x => if q.1 = 0 then x * -L + (src q.2.2 ρ * L + q.2.1 * L) else x * L + (src q.2.2 ρ * L + q.2.1 * L)
  let N : Set ℝ := {x | ¬ ∀ q : Pick, D q x ≠ 0 ∧ ∀ t c, ¬ Lost w r t c n (D q x)}
  refine ae_mix hk.aemeasurable hn ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with u hu
  have hz : (1 * u, 1 * (1 - u)) ∈ F04.positiveQuadrant := ⟨by simpa using hu.1, by simpa using hu.2⟩
  rcases le_or_gt L 0 with hL | hL
  · filter_upwards [(P149.L5_1_of.2 _ hz).2.1] with v hr
    rintro ⟨t, q, y, h2, -⟩
    rw [P1677.tot_limPath, P1677.fac, Real.toNNReal_of_nonpos (inv_nonpos.2 hL), zero_mul] at h2
    have hq := hr.2.2.2.1 0 (by exact_mod_cast hr.1)
    have h4 : 0 < (v.2.val 0).1 := hq.1
    have h5 : 0 < (v.2.val 0).2 := hq.2
    nlinarith
  have hN : volume N = 0 := by
    refine ae_iff.1 (ae_all_iff.2 fun q => ?_)
    have h2 := (ae_ne 0).and (lost_ae w r n H)
    by_cases h : q.1 = 0
    · simp only [D, ite_eq_left h]; exact ae_affine h2 (neg_ne_zero.2 hL.ne') _
    · simp only [D, ite_eq_right h]; exact ae_affine h2 hL.ne' _
  filter_upwards [corner_jump hz hN, (P149.L5_1_of.2 _ hz).2.1, (P149.L5_1_of.2 _ hz).1.2.2.1] with v h1 hr h0
  rintro ⟨t, q, y, h2, h3, h4⟩
  have e0 : tot (P661.limPath v L) 0 = L := by
    rw [P1677.tot_limPath, mul_zero, h0.1]; ring
  rw [P1677.tot_limPath] at h2
  have h5 : ((P1677.fac L * t : ℝ≥0) : ℝ≥0∞) < v.1 := by
    by_contra hn
    rw [hr.2.2.2.2.2.1 _ (not_lt.1 hn)] at h2
    simp at h2
  have DD : Dil L (P1677.fac L) (two v.2 q.1).val (side (P661.limPath v L) q.1).val :=
    ⟨hL, P1677.fac_pos hL, fun t => by rcases q with ⟨k, _⟩; fin_cases k <;> rfl, (two v.2 q.1).property⟩
  have h6 := not_not.1 (h1 _ h5 q.1 (DD.jump h3)) q
  have e : put (P661.limPath v L) (src q.2.2 ρ) q.1 q.2.1 ((side (P661.limPath v L) q.1).val t) = D q ((two v.2 q.1).val (P1677.fac L * t) - (two v.2 q.1).val 0) := by
    unfold put
    rw [e0, DD.eq, DD.eq, mul_zero]
    by_cases h : q.1 = 0
    · simp only [D, ite_eq_left h]; ring
    · simp only [D, ite_eq_right h]; ring
  rw [e] at h4
  exact h4.elim h6.1 (h6.2 _ _)

end CriticalFK.P2262
