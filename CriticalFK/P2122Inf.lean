import CriticalFK.P2122Limit
import CriticalFK.P1192Root

/-! P2122: the scales converge along the filter `sure`; the infimum of a side path is continuous. -/
noncomputable section
open Set MeasureTheory Filter Topology
open scoped Classical ENNReal NNReal
namespace CriticalFK.P2122
open I01 P564 P1192 F14

section
variable {Ω : Type} [MeasurableSpace Ω] {p : PrimaryData Ω} {F : LocalReaders} {L : BlockLimits Ω}
  {c : FiniteChartCode} {bound : ℕ} {s : ChartScales}

/-- **The scales converge.** -/
theorem scales_tend (h : IsBlockExtraction p F L) (hc : c.Separable) :
    Tendsto (fun e : ℕ × (Ω × MosaicMarks) => finiteScales c (p.finite e.1 e.2.1) (p.scale e.1) e.2.2) (sure p c bound s) (𝓝 s) := by
  intro U hU
  refine surely_of_key h hc borel (T := fun _ _ => True) (fun _ => .of_forall fun _ => trivial) fun σ hσ => ?_
  filter_upwards [hσ hU] with j hj z _ _ hz
  change finiteScales c _ _ _ ∈ U
  rw [hz]; exact hj

theorem real_sure (h : IsBlockExtraction p F L) (hc : c.Separable) :
    Surely p c bound s fun j z => c.Realized (p.finite j z.1) (p.scale j) z.2 :=
  surely_of_key h hc borel (T := fun _ _ => True) (fun _ => .of_forall fun _ => trivial) fun _ _ =>
    .of_forall fun _ _ _ hr _ => hr

/-- **The marked labels converge.** -/
theorem marks_tend (h : IsBlockExtraction p F L) (hc : c.Separable) : Marks p c bound s := by
  intro o k hk
  refine ⟨P1192.markOf c o (k+1) s,(((coordinate_continuous c (.freshMark (Encodable.encode o) (k+1))).tendsto s).comp (scales_tend h hc)).congr fun e => ?_⟩
  exact mark_read hk
end

theorem coord_le (a b : EuclideanSpace ℝ (Fin 2)) (k : Fin 2) : |a k - b k| ≤ dist a b := by
  rw [dist_eq_norm]
  simpa using PiLp.norm_apply_le (a - b) k

/-- **The infimum of a coordinate is continuous** on paths which stop at a bounded time. -/
theorem inf_limit {ι : Type*} {F : Filter ι} [F.NeBot] {z : ι → S12.SidePath} {w : S12.SidePath} (h : Tendsto z F (𝓝 w)) {N : ℝ≥0}
    (k : Fin 2) (hc : ∀ᶠ i in F, BddBelow (range fun t => z i t k) ∧ ∀ t, N ≤ t → z i t = z i N) :
    Tendsto (fun i => ⨅ t, z i t k) F (𝓝 (⨅ t, w t k)) := by
  have J := GMCTilings.CadlagPath.tendsto_iff_forall_timeChange.1 h
  -- the limit stops too
  have stop : ∀ t, N + 1 ≤ t → w t = w (N+1) := by
    intro t ht
    refine eq_of_forall_dist_le fun ε hε => ?_
    have hη : 0 < min (ε/2) (1/2) := lt_min (half_pos hε) (by norm_num)
    obtain ⟨i,⟨-,h1⟩,l,h2,h3⟩ := (hc.and (J _ hη t)).exists
    have m1 := min_le_left (ε/2) (1/2); have m2 := min_le_right (ε/2) (1/2)
    have far : ∀ u, N + 1 ≤ u → N ≤ l u := fun u hu => by
      have e1 := (abs_le.1 (h2 u)).1
      have e2 : (N:ℝ) + 1 ≤ u := by exact_mod_cast hu
      exact_mod_cast (show (N:ℝ) ≤ l u by linarith)
    have a1 := h3 t le_rfl; have a2 := h3 (N+1) ht
    rw [h1 _ (far t ht)] at a1; rw [h1 _ (far _ le_rfl)] at a2
    have := dist_triangle_left (w t) (w (N+1)) (z i N)
    linarith
  rw [Metric.tendsto_nhds]
  intro ε hε
  have hη : 0 < min (ε/2) (1/2) := lt_min (half_pos hε) (by norm_num)
  have m1 := min_le_left (ε/2) (1/2); have m2 := min_le_right (ε/2) (1/2)
  set η := min (ε/2) (1/2)
  filter_upwards [hc, J η hη (N+1)] with i ⟨hb,h1⟩ ⟨l,h2,h3⟩
  have low : ∀ t, (⨅ u, z i u k) - η ≤ w t k := by
    have : ∀ t ≤ N+1, (⨅ u, z i u k) - η ≤ w t k := fun t ht => by
      have q1 := (abs_le.1 ((coord_le _ _ k).trans (h3 t ht))).2
      have q2 := ciInf_le hb (l t)
      linarith
    intro t
    rcases le_total t (N+1) with ht | ht
    · exact this t ht
    · rw [stop t ht]; exact this _ le_rfl
  have hbw : BddBelow (range fun t => w t k) := ⟨_,by rintro _ ⟨t,rfl⟩; exact low t⟩
  have up : ∀ u, (⨅ t, w t k) - η ≤ z i u k := by
    intro u
    obtain ⟨t,ht,he⟩ : ∃ t ≤ N+1, z i u = z i (l t) := by
      rcases le_total (l.symm u) (N+1) with ht | ht
      · exact ⟨_,ht,by simp⟩
      · refine ⟨N+1,le_rfl,?_⟩
        have far : ∀ v, N + 1 ≤ v → N ≤ l v := fun v hv => by
          have e1 := (abs_le.1 (h2 v)).1
          have e2 : (N:ℝ) + 1 ≤ v := by exact_mod_cast hv
          exact_mod_cast (show (N:ℝ) ≤ l v by linarith)
        have := far _ ht
        rw [l.apply_symm_apply] at this
        rw [h1 _ this, h1 _ (far _ le_rfl)]
    have q1 := (abs_le.1 ((coord_le _ _ k).trans (h3 t ht))).1
    have q2 := ciInf_le hbw t
    rw [he]; linarith
  have g1 := le_ciInf low; have g2 := le_ciInf up
  rw [Real.dist_eq, abs_lt]
  constructor <;> linarith

end CriticalFK.P2122
