import CriticalFK.P434Left
import CriticalFK.P291Bulk
import CriticalFK.P289Geom
import CriticalFK.S41StatementsSecond

/-! P434, part 14: **`Q9_curve`**, without hypotheses. -/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped ENNReal NNReal

namespace CriticalFK.P434

open IGBlueprint IGBlueprint.Lib MoT

/-- What is used of the limit line. -/
structure LineOk (c : Curve) : Prop where
  good : N5_3Fin.Good c
  geom : S12G.ChordGeom 4 (fun s => s.select 0 (-1)) c
  off : ∀ q : ℚ × ℚ, 0 < q.2 → pt ⟨q.1, q.2⟩ ∉ c.trace

theorem ae_lineOk : ∀ᵐ c ∂S41.lineTouching .right, LineOk c := by
  have e : S41.lineTouching .right = adjLaw 4 0 (-1) := rfl
  rw [e]
  have h1 := P289.chord_geometry (k := 4) (l := 0) (r := -1) ord4 (by norm_num) (by norm_num)
  have h2 : ∀ᵐ c ∂adjLaw 4 0 (-1), ∀ q : ℚ × ℚ, 0 < q.2 → pt ⟨q.1, q.2⟩ ∉ c.trace := by
    refine ae_all_iff.2 fun q => ?_
    by_cases hq : 0 < q.2
    · have hz : (⟨q.1, q.2⟩ : ℂ) ∈ H := by
        show (0 : ℝ) < q.2
        exact_mod_cast hq
      exact ((P291.line_miss (l := 0) (r := -1) (by norm_num) (by norm_num)).1 _ hz).mono fun c hc _ => hc
    · exact ae_of_all _ fun c h => absurd h hq
  filter_upwards [h1, h2] with c hc hc' using ⟨⟨hc.simple, hc.chord⟩, hc, hc'⟩

/-- **The deterministic step**: curves which agree with the limit line in larger and larger balls have converging pieces. -/
theorem pieces_converge {c : Curve} {D : ℕ → Curve} (h : LineOk c) (hD : ∀ n, N5_3Fin.Good (D n)) (ha : ∀ r : ℝ, ∀ᶠ n in atTop, Agree r c (D n))
    {q : ℚ × ℚ} (hq : 0 < q.2) : ∃ s F, S41.MarkedAt c ⟨q.1, q.2⟩ s F ∧ ∃ G : ℕ → SphereMap, (∀ᶠ n in atTop, S41.MarkedAt (D n) ⟨q.1, q.2⟩ s (G n)) ∧
      TendstoLocallyUniformlyOn (fun n => localCoord (G n)) (localCoord F) atTop H := by
  have hz : (⟨q.1, q.2⟩ : ℂ) ∈ H := by
    show (0 : ℝ) < q.2
    exact_mod_cast hq
  set z : ℂ := ⟨q.1, q.2⟩ with hzdef
  obtain ⟨p, hp⟩ := exists_marked h.good hz (h.off q hq)
  refine ⟨p.side, p.chart, hp.at h.good, ?_⟩
  have hav : avoid 4 = 0 := by norm_num [avoid]
  cases hs : p.side
  · -- the piece on the left
    obtain ⟨h1, -, h2⟩ := h.geom.one .left (by rw [hav]; exact le_refl (0 : ℝ))
    obtain ⟨h3, h4, -⟩ := h2 p hp.1 hs
    have hex : ∀ᶠ n in atTop, ∃ p', Marked (D n) z p' := by
      obtain ⟨r, hr⟩ : ∃ r : ℝ, ‖z‖ < r := exists_gt _
      filter_upwards [ha r] with n hn
      exact exists_marked (hD n) hz fun hn' => h.off q hq ((hn.trace_iff (mem_image_of_mem pt (mem_ball_zero_iff.2 hr))).2 hn')
    classical
    let P : ℕ → Pocket := fun n => if hn : ∃ p', Marked (D n) z p' then hn.choose else p
    have hP : ∀ᶠ n in atTop, Marked (D n) z (P n) := hex.mono fun n hn => by
      show Marked (D n) z (if hn : ∃ p', Marked (D n) z p' then hn.choose else p)
      rw [dite_eq_left hn]; exact hn.choose_spec
    obtain ⟨k1, k2⟩ := left_tendsto h.good hD hp hs h3 h4 h1 ha hP
    refine ⟨fun n => (P n).chart, ?_, k2⟩
    filter_upwards [k1, hP] with n n1 n2
    have := n2.at (hD n)
    rwa [n1] at this
  · -- a piece on the right
    obtain ⟨-, h2, -⟩ := h.geom.many .right (by rw [hav]; show (-1 : ℝ) < 0; norm_num)
    obtain ⟨-, -, hb, -⟩ := h2 p hp.1 hs
    obtain ⟨r, hr⟩ := hb.closure.subset_ball (0 : ℂ)
    refine ⟨fun _ => p.chart, ?_, fun u hu x _ => ⟨univ, univ_mem, Eventually.of_forall fun _ _ _ => refl_mem_uniformity hu⟩⟩
    filter_upwards [ha r] with n hn
    obtain ⟨p', e1, e2, e3⟩ := hn.pocket h.good (hD n) hp.1 hb hr
    have hm : Marked (D n) z p' := ⟨e1, by rw [e3]; exact hp.2⟩
    have := hm.at (hD n)
    rwa [e2, e3, hs] at this

/-- **Q9, convergence of the line.** -/
theorem Q9_curve_of : CriticalFK.S41.Q9_curve := by
  intro x hx hl
  obtain ⟨Ω, mΩ, P, hP, A, W, ⟨hA, hAl⟩, hW, hev⟩ := coupled hx hl
  have hpm : AEMeasurable Stage.path (P.map A) := by
    rw [hAl]; exact PathMeasurable.aemeasurable_path ord4.1 (N5_2.ready_of_legal base_legal).1
  have hYl : HasLawOn P (fun ω => (A ω).path) (S41.lineTouching .right) := by
    refine ⟨hpm.comp_measurable hA, ?_⟩
    have h1 := AEMeasurable.map_map_of_aemeasurable hpm hA.aemeasurable
    rw [hAl] at h1
    exact h1.symm.trans base_chordal
  refine ⟨Ω, mΩ, P, W, fun ω => (A ω).path, hP, fun n => ⟨(hW n).1.aemeasurable, (hW n).2.trans (far_chordal (hx n))⟩, hYl, ?_⟩
  have h1 : ∀ᵐ ω ∂P, LineOk (A ω).path := ae_of_ae_map hYl.1 (hYl.2.symm ▸ ae_lineOk)
  have h2 : ∀ᵐ ω ∂P, ∀ n, N5_3Fin.Good (W n ω) := ae_all_iff.2 fun n => by
    refine ae_of_ae_map (hW n).1.aemeasurable ?_
    rw [(hW n).2]
    exact (P289.goodShape (far_legal (neg_lt_zero.2 (hx n)))).mono fun c hc => ⟨hc.1, hc.2.1⟩
  filter_upwards [hev, h1, h2] with ω k1 k2 k3 q hq
  exact pieces_converge k2 k3 (fun r => (k1.2 r).mono fun n hn => agree_of_close k1.1.1.gen k1.1.1.frozen.1 k1.1.1.zero k1.1.2 hn) hq

end CriticalFK.P434
