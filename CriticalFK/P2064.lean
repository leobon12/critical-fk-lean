import CriticalFK.P2064Clauses
import CriticalFK.P660Law
import CriticalFK.P484Jump

/-! P2064: **`Gap3_of`**, the clauses `others`, `exposed`, `labels`, `late` of `P1491.Traced` for the coupled explorations of `P2011`. -/
noncomputable section
open MeasureTheory Set Filter Topology Metric
open scoped Classical ENNReal NNReal
namespace CriticalFK.P2064
open S48 I01 P579 P1491 P2011 S03

/-- `label_lim` with numbers. -/
theorem label_near {D : Type} {b : S07.Branch D} (hb : S09.LabelInput b) {a : S07.Side} {t : ℝ≥0} {post : Bool} {h : ℝ} (ht : (t : ℝ≥0∞) < (S07.branchPath b).1)
    (h0 : post = false → 0 < t) (hh : 0 ≤ h) (hh' : h ≤ S09.stateHeight (S07.branchPath b) a t post) {ε : ℝ} (hε : 0 < ε) :
    ∃ η > 0, ∀ (s : ℝ≥0) (p : Bool) (k : ℝ), (s : ℝ≥0∞) < (S07.branchPath b).1 → (p = false → 0 < s) → 0 ≤ k → k ≤ S09.stateHeight (S07.branchPath b) a s p →
      |(s : ℝ) - t| < η → |S09.stateHeight (S07.branchPath b) a s p - S09.stateHeight (S07.branchPath b) a t post| < η → |k - h| < η →
        dist (S09.Bstate b a s p k) (S09.Bstate b a t post h) < ε := by
  by_contra hcon
  push Not at hcon
  choose s p k h1 h2 h3 h4 h5 h6 h7 h8 using fun n : ℕ => hcon (1 / ((n : ℝ) + 1)) (by positivity)
  have key : ∀ (f : ℕ → ℝ) (c : ℝ), (∀ n, |f n - c| < 1 / ((n : ℝ) + 1)) → Tendsto f atTop (𝓝 c) := fun f c hf =>
    tendsto_iff_norm_sub_tendsto_zero.2 (squeeze_zero (fun _ => norm_nonneg _) (fun n => (hf n).le) tendsto_one_div_add_atTop_nhds_zero_nat)
  have h9 := label_lim hb ht h0 hh hh' (l := atTop) (.of_forall fun n => ⟨h1 n, h2 n, h3 n, h4 n⟩) (key _ _ h5) (key _ _ h6) (key _ _ h7)
  obtain ⟨n, hn⟩ := ((Metric.tendsto_nhds.1 h9) ε hε).exists
  exact absurd hn (not_lt.2 (h8 n))

section
variable {N : ℕ → ℕ+} {M : ∀ n, ST1.Decorated (N n)} {β : S07.Branch S05.D} {size : ℕ → ℝ} {e : ℂ → ST1.Sphere} {G : ∀ n, DrawnTrace (M n)} {x : ℕ → ℕ}
  {h : ∀ n, ST1.FlagSphere (M n).1.val → ST1.Sphere}

theorem Flow.labels (F : Flow β size e G x h) {θ : ℕ → ℕ} (hθ : StrictMono θ) {i : ℕ → ℕ} {o : ℕ → F14.Occurrence} {z : ℂ}
    (hp : S09.Proposes (fun n => splitAt (G (θ n)).trace (x (θ n))) (fun n => ((G (θ n)).trace.perimeter : ℝ))
      (fun n => readout (wordOf (G (θ n)).trace)) β i o z) {ε : ℝ} (hε : 0 < ε) : ∀ᶠ n in atTop, ∀ c,
    S08.beforeLengths (splitAt (G (θ n)).trace (x (θ n))) (S48.asSequence (wordOf (G (θ n)).trace)) (i n) = some c →
      ∀ p ∈ ((G (θ n)).state (i n)).slotTrace (S48.occSlot c (o n)), dist (h (θ n) p) (e z) < ε := by
  obtain ⟨t, post, a, k, f1, f2, f3, f4, f5, f6, f7, ⟨c, f8, f9⟩, rfl⟩ := hp
  obtain ⟨s, hs, η₀, hη₀, H⟩ := F.sight (ε / 2) (by positivity)
  obtain ⟨δ, hδ, h1⟩ := Metric.continuousAt_iff.1 (F.cont.continuousAt (x := S09.Bstate β (S08.continuumSide a) t post k)) (ε / 2) (by positivity)
  obtain ⟨η, hη, h2⟩ := label_near F.input f1 f2 f3 f4 hδ
  have ht : (t : ℝ) < (S07.branchPath β).1.toReal := by
    have := (ENNReal.toReal_lt_toReal ENNReal.coe_ne_top F.ends.2.1.ne).2 f1
    simpa using this
  set τ := (S07.branchPath β).1.toReal with hτ
  set η' := min η₀ (min (η / 2) ((τ - t) / 2)) with hη'
  have hd : 0 < (τ - t) / 2 := by linarith
  have h0' : 0 < η' := lt_min hη₀ (lt_min (half_pos hη) hd)
  have e1 : η' ≤ η / 2 := (min_le_right _ _).trans (min_le_left _ _)
  have e2 : η' ≤ (τ - t) / 2 := (min_le_right _ _).trans (min_le_right _ _)
  have hT := hθ.tendsto_atTop
  filter_upwards [hT.eventually (H η' h0' (min_le_left _ _)), hT.eventually (F.clock.eventually_gt_atTop 0), f5, f8,
    (Metric.tendsto_nhds.1 f6) (η / 2) (half_pos hη), f6.eventually (gt_mem_nhds (show (t : ℝ) < (τ + t) / 2 by linarith)),
    hT.eventually (F.steps.eventually (lt_mem_nhds (show (τ + t) / 2 < τ by linarith))),
    (Metric.tendsto_nhds.1 f7) (η / 2) (half_pos hη), (Metric.tendsto_nhds.1 f9) (η / 2) (half_pos hη)] with n g1 g2 g3 g4 g5 g6 g6' g7 g8 c' hc' p hp
  obtain ⟨⟨c₁, g9, g10⟩, rfl⟩ := g3
  have hi : i n ≤ (G (θ n)).trace.steps.length := by
    have := (div_lt_div_iff_of_pos_right g2).1 (g6.trans g6')
    exact_mod_cast this.le
  obtain ⟨c₂, k1, -, k2⟩ := g1.label (i n) hi
  obtain rfl := Option.some.inj (hc'.symm.trans k1)
  obtain rfl := Option.some.inj (hc'.symm.trans g9)
  obtain rfl := Option.some.inj (hc'.symm.trans g4)
  obtain ⟨t', post', k', j1, j2, j3, j4, j5, j6, j7, j8⟩ := k2 ((div_le_iff₀ g2).1 (g6.le.trans (by linarith))) (o n) g10
  rw [Real.dist_eq] at g5 g7 g8
  have near : ∀ {u v w : ℝ}, |u - v| < η' → |u - w| < η / 2 → |v - w| < η := fun {u v w} l1 l2 => by
    rw [abs_sub_comm] at l1
    linarith [abs_sub_le v u w]
  have h3 := h1 (h2 t' post' k' j1 j2 j3 j4 (near j5 g5) (near j7 g8) (near j6 g7))
  linarith [j8 p hp, dist_triangle (h (θ n) p) (e (S09.Bstate β (S08.continuumSide (o n).side) t' post' k')) (e (S09.Bstate β (S08.continuumSide (o n).side) t post k))]
end

variable {Ω Z : Type} [MeasurableSpace Ω] [MeasurableSpace Z] {T : TreeSpace Ω} {Φ : FanSpace T Z}

theorem flow {q : ℝ × (Bool → Z)} (S : Scene Φ q) {σ : ℕ → ℕ → ℕ} (hE : S.EarlyAt σ) (hg : StepGeometry (stepOf Φ q S.red)) :
    Flow (stepOf Φ q S.red).branch (Φ.size (q.2 S.red) ∘ fun i => [i]) (viewOf S.E S.m S.red) S.G S.target S.h where
  sight _ hε := sight_eventually S hE (ENNReal.toReal_pos hg.2.2.1.1.1.ne' hg.2.2.1.1.2.1.ne) hε
  large := tendsto_atTop.2 (P660.large_of_ratio (P1491.unit_tendsto S.clock) (div_pos S.run.pos S.a_pos) hE.size)
  steps := hE.steps
  input := hg.2.2.1
  cont := S.m.continuous.comp ((S.E S.red).continuous.comp OnePoint.continuous_coe)

theorem good_ae (hΦ : IsFan Φ) : ∀ᵐ z ∂Φ.law, StepGeometry (T.step (Φ.node z [])) ∧ Φ.path z [] ∈ P660.RankSet := by
  have h1 := P660.rankSet_ae
  rw [← (P488.path_law hΦ.1).map_eq] at h1
  have h2 := ae_of_ae_map hΦ.1.2.2.1.aemeasurable h1
  filter_upwards [P660.fan_good hΦ, ae_of_ae_map (hΦ.2.2.2.2.1 []).aemeasurable ((P660.node_law hΦ []).ae_le h2)] with z h3 h4
  exact ⟨(h3 []).1, h4⟩

/-- **The third gap of P2011.** -/
theorem Gap3_of : CriticalFK.P2011.Gap3 := by
  intro Ω Z _ _ _ _ T Φ hΦ h0
  filter_upwards [fan_ae hΦ (good_ae hΦ)] with q hq S σ hE
  obtain ⟨hg, hR⟩ := hq S.red
  have F := flow S hE hg
  have hs : ∀ j, (S07.jumpEnumeration (stepOf Φ q S.red).path j).isSome → ((stepOf Φ q S.red).piece j).isSome := hg.2.2.2.2.2.2.2.2.1
  refine ⟨fun ε hε => ?_, fun ε hε => ?_, fun θ hθ i o z hp ε hε => F.labels hθ hp hε, fun ε hε => F.late hε⟩
  · have hj : ∀ m t a, S07.jumpEnumeration (stepOf Φ q S.red).path m = some (t, a) → ∀ ε > 0, ∀ᶠ n in atTop,
        JumpNear ε (S.G n).trace.perimeter (splitAt (S.G n).trace (S.target n)) (wordOf (S.G n).trace) (σ m n) (stepOf Φ q S.red).path t a := by
      intro m t a hj ε hε
      obtain ⟨c, hc⟩ := Option.isSome_iff_exists.1 (hs m (by rw [hj]; rfl))
      obtain ⟨⟨t', a'⟩, h3, h4, h5, -⟩ := P484.piece_data (T := T) hg hc
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj (h3.symm.trans hj))
      filter_upwards [hE.jump m c hc ε hε] with n hn
      obtain ⟨-, ⟨b, h6, h7⟩, -⟩ := hn
      rw [h5] at h6
      obtain rfl := P484.toBool_inj h6
      rw [h4] at h7
      exact h7
    obtain ⟨A, h1, h2⟩ := F.others (σ := σ) (fun i => mul_one _) hR hj hε
    exact ⟨A, fun j hj => hs j (h1 j hj), h2⟩
  · exact F.exposed (fun ε hε => (hE.mesh ε hε).mono fun n hn => hn.1) hε

end CriticalFK.P2064
#print axioms CriticalFK.P2064.Gap3_of
