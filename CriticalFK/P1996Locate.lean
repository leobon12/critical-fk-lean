import CriticalFK.P1996Parts
import CriticalFK.P1866
import CriticalFK.P1844
import CriticalFK.P1867

/-! P1996: **the finite pieces of a chart belong to spots** (`P1996.Locates`), from the lemmas of P1866 about the ends of sweeps and terminals. -/
noncomputable section
open Set MeasureTheory ProbabilityTheory Filter Topology IGBlueprint
open scoped ENNReal NNReal Classical
namespace CriticalFK.P1996
open I01 P1153 P1374 P1160 P1823 P1866

variable {Ω : Type} [MeasurableSpace Ω] {x : RawSurfaceData Ω} {c : FiniteChartCode} {b : Fin c.blocks} {z : Ω × MosaicMarks}

theorem cut_real {s t : ℝ≥0} (h : s < t) (u : ℚ) : (cutTime s t u : ℝ) = s + ((max u 0 : ℚ) : ℝ) * ((t : ℝ) - s) := by
  unfold cutTime
  rw [NNReal.coe_add, NNReal.coe_mul, NNReal.coe_sub h.le, Real.coe_toNNReal', Rat.cast_max, Rat.cast_zero]

theorem node_at {a : S12.Address} {v} (h : (x.primary.limit z.1).tree a = .inr v) : P598.nodeAt (surfaceInput x z.1) a = some v := by
  unfold P598.nodeAt surfaceInput
  dsimp only
  rw [h]

theorem piece_at {k i : ℕ} {r : MosaicRequest} (h1 : (c.groups.getD b.val [])[k]? = some i) (h2 : (mosaicRequests c.key.requests)[i]? = some r) (y : PalmSample) (P : ℝ) (m : MosaicMarks) :
    blockPiece c b y P m k = some (readMosaicPiece y P (mosaicRequests c.key.requests) m i r) := by
  unfold blockPiece
  rw [h1]
  exact P1179.pieces_get h2

theorem request_of {k n : ℕ} (h : kindAt c b k = some n) : ∃ i r, (c.groups.getD b.val [])[k]? = some i ∧ (mosaicRequests c.key.requests)[i]? = some r ∧ requestKind r = n := by
  obtain ⟨r, h1, h2⟩ := mem_kind h
  obtain ⟨i, h3, h4⟩ := Option.bind_eq_some_iff.1 h1
  exact ⟨i, r, h3, h4, h2⟩

section
variable (g : Base x.primary z.1) (hG : ∀ A, Good (val (x.primary.limit z.1) A)) (hm : Quiet (x.primary.limit z.1) z.2)
  (hF : ∀ a v, (x.primary.limit z.1).tree a = .inr v → P1472.Free z.2 v) (hr : ∀ᶠ j in atTop, c.Realized (x.primary.finite j z.1) (x.primary.scale j) z.2)
include g hG hm hr

include hF in
theorem sweep_spot {k : ℕ} (hk : kindAt c b k = some 1) : ∃ l : Spot, IsSpan (surfaceInput x z.1) l ∧
    (∀ᶠ j in atTop, ∃ p, blockPiece c b (x.primary.finite j z.1) (x.primary.scale j) z.2 k = some p ∧
      mosaicCaller (x.primary.finite j z.1) p.request.address = finiteCaller (x.primary.finite j z.1) l.1) ∧
    ∀ u w : ℚ, max u 0 < min w 1 → FollowsWindow x.primary z.1 (fun j => refinedCell MosaicPiece.part c b (x.primary.finite j z.1) (x.primary.scale j) z.2 (.inr (k,u,w))) l.1
      (cutTime l.2.1 l.2.2 u) (cutTime l.2.1 l.2.2 (min w 1)) := by
  obtain ⟨i, r, e1, e2, e3⟩ := request_of hk
  cases r with
  | sweep n t t' =>
    have hl : P1311.Legal x.primary z.1 z.2 c.key.requests := hr.mono fun j hj => hj.1.2.1
    have hV := hl.at e2
    obtain ⟨a, v, f, q, σ, τ, ha, hf, hst, hlife, c1, c2, h1, h2, h3⟩ := sweep_ends g hG hm hl (hr.mono fun j hj => hj.1.2.2.1) e2
    have hlt := h3.mono fun j hj => hj.1
    have hne : (τ : ℝ) ≠ (life v).toReal := by
      obtain ⟨f', s', q1, q2, -, q3⟩ := cut_end g hG ha hf hl.positive hm (hV.mono fun j hj => hj.2.2.2.2.1)
      have : (τ : ℝ) = s' := tendsto_nhds_unique (h2.1.congr' (by
        filter_upwards [h3, q3] with j w1 w2
        rw [← w1.2.2, w2])) (q1.tendsto g ha)
      rwa [this]
    have hτ : (τ : ℝ≥0∞) < P598.lifeOf v := by
      rw [← ENNReal.ofReal_coe_nnreal]
      exact (ENNReal.ofReal_lt_iff_lt_toReal τ.2 (g.life a v ha)).2 (hlife.lt_of_ne hne)
    refine ⟨(a, σ, τ), ⟨v, node_at ha, hst, hτ⟩, ?_, fun u w huw => ?_⟩
    · filter_upwards [hf] with j hj
      exact ⟨_, piece_at e1 e2 _ _ _, hj⟩
    have s0 : 0 ≤ max u 0 := le_max_right _ _
    have w1 : min w 1 ≤ 1 := min_le_right _ _
    obtain ⟨σ₁, r1, q1, -⟩ := between_stop g (hF a v ha) hst c1 c2 h1 h2 hlt s0 (huw.le.trans w1)
    obtain ⟨σ₂, r2, -, q2⟩ := between_stop g (hF a v ha) hst c1 c2 h1 h2 hlt (s0.trans huw.le) w1
    have q1 := q1 (huw.trans_le w1)
    have q2 := q2 (s0.trans_lt huw)
    obtain rfl : σ₁ = cutTime σ τ u := NNReal.eq (r1.trans (cut_real hst u).symm)
    obtain rfl : σ₂ = cutTime σ τ (min w 1) := NNReal.eq (r2.trans (by rw [cut_real hst, max_eq_left (s0.trans huw.le)]))
    have hd : (0:ℝ) < (τ : ℝ) - σ := sub_pos.2 (NNReal.coe_lt_coe.2 hst)
    refine ⟨v, _, _, _, _, ha, rfl, rfl, ?_, ?_, q1, q2, ?_⟩
    · rw [← NNReal.coe_lt_coe, r1, r2]
      have : ((max u 0 : ℚ) : ℝ) < ((min w 1 : ℚ) : ℝ) := by exact_mod_cast huw
      linarith [mul_lt_mul_of_pos_right this hd]
    · refine le_trans ?_ hlife
      have : ((min w 1 : ℚ) : ℝ) ≤ 1 := by exact_mod_cast w1
      rw [r2]
      linarith [mul_le_mul_of_nonneg_right this hd.le]
    · filter_upwards [h3, hf, hV] with j ⟨_, w2, w3⟩ w4 w5
      have h := part_eq w4 w2 w3 (by rw [← w2, ← w3]; exact w5.2.2.2.2.2.2) u (min w 1)
      rw [min_assoc, min_self] at h
      show ((blockPiece c b _ _ _ k).map fun p => p.part u (min w 1)).getD ∅ = _
      rw [piece_at e1 e2]
      exact h
  | _ => cases e3

theorem terminal_spot {k : ℕ} (hk : kindAt c b k = some 6) : ∃ l : Spot, (IsRest (surfaceInput x z.1) l ∧ HasRim (surfaceInput x z.1) l.1) ∧
    (∀ᶠ j in atTop, ∃ p, blockPiece c b (x.primary.finite j z.1) (x.primary.scale j) z.2 k = some p ∧
      mosaicCaller (x.primary.finite j z.1) p.request.address = finiteCaller (x.primary.finite j z.1) l.1) ∧
    FollowsRest x.primary z.1 (fun j => refinedCell MosaicPiece.part c b (x.primary.finite j z.1) (x.primary.scale j) z.2 (.inr (k,0,1))) l.1 l.2.1 := by
  obtain ⟨i, r, e1, e2, e3⟩ := request_of hk
  cases r with
  | terminal n t =>
    have hl : P1311.Legal x.primary z.1 z.2 c.key.requests := hr.mono fun j hj => hj.1.2.1
    have hS := hr.mono fun j hj => hj.1.2.2.1
    have hq := hl.positive
    have hV := hl.at e2
    obtain ⟨a, v, ha, hf⟩ := follow g n (hV.mono fun j hj => P1311.state_caller hj.2.1)
    have v1 := hV.mono fun j hj => hj.2.2.2.1
    obtain ⟨f, σ, hf1, hne, -, hf2⟩ := cut_end g hG ha hf hq hm v1
    have hst : ∀ᶠ j in atTop, (mosaicState (x.primary.finite j z.1) n (f j)).isSome := by
      filter_upwards [hV, hf2] with j h1 h2
      rw [← h2]; exact h1.2.1
    have q1 := stop_right g hG ha hf hq hm v1 hf1 hf2 fun i' I w1 w2 => by
      obtain ⟨j, z1, z2, z3, z4⟩ := (w1.and (w2.and (hf2.and hS))).exists
      exact terminal_avoids z4 e2 z1 (by omega)
    have hlt : (σ : ℝ) < (life v).toReal := (end_life g ha hf hf1 hst).lt_of_ne hne
    have hσ : (σ : ℝ≥0∞) < P598.lifeOf v := by
      rw [← ENNReal.ofReal_coe_nnreal]
      exact (ENNReal.ofReal_lt_iff_lt_toReal σ.2 (g.life a v ha)).2 hlt
    refine ⟨(a, σ, σ), ⟨⟨v, node_at ha, hσ⟩, v, node_at ha, (node_good hG ha).start⟩, ?_, v, f, σ, ha, rfl, hlt, q1, ?_⟩
    · filter_upwards [hf] with j hj
      exact ⟨_, piece_at e1 e2 _ _ _, hj⟩
    · filter_upwards [hf2, hf, hst] with j w1 w2 w3
      obtain ⟨y, hy⟩ := Option.isSome_iff_exists.1 w3
      refine ⟨y, by rw [← P873.state_same w2]; exact hy, ?_⟩
      show ((blockPiece c b _ _ _ k).map fun p => p.part 0 (min 1 1)).getD ∅ = _
      rw [piece_at e1 e2]
      change ((mosaicState (x.primary.finite j z.1) n (requestStep (x.primary.finite j z.1) (x.primary.scale j) (mosaicRequests c.key.requests) z.2 n t)).map
        (fun z : PeelState (ST1.representative (x.primary.finite j z.1).2.1.1.1) => z.disk.cell)).getD ∅ = _
      rw [w1, hy]; rfl
  | _ => cases e3

include hF in
theorem located_of (b : Fin c.blocks) : ∃ l, Located x c b z l := by
  choose l1 h1 using fun k (h : kindAt c b k = some 1) => sweep_spot g hG hm hF hr h
  choose l6 h6 using fun k (h : kindAt c b k = some 6) => terminal_spot g hG hm hr h
  have ne {k} (h : kindAt c b k = some 6) : kindAt c b k ≠ some 1 := by rw [h]; decide
  let l : ℕ → Spot := fun k => if h : kindAt c b k = some 1 then l1 k h else if h : kindAt c b k = some 6 then l6 k h else ([], 0, 0)
  have e1 (k) (h : kindAt c b k = some 1) : l k = l1 k h := dite_eq_left h
  have e6 (k) (h : kindAt c b k = some 6) : l k = l6 k h := (dite_eq_right (ne h)).trans (dite_eq_left h)
  refine ⟨l, ⟨fun k hk => ?_, fun k hk => ?_, fun k hk => ?_⟩⟩
  · rcases hk with hk | hk
    · rw [e1 k hk]; exact (h1 k hk).2.1
    · rw [e6 k hk]; exact (h6 k hk).2.1
  · rw [e1 k hk]; exact ⟨(h1 k hk).1, (h1 k hk).2.2⟩
  · rw [e6 k hk]; exact ⟨(h6 k hk).1.1, (h6 k hk).1.2, (h6 k hk).2.2⟩
end

/-- Every sweep and every terminal of a chart belongs to a spot. -/
def Locates : Prop := ∀ (κ : SurfaceKind) (Ω : Type) [MeasurableSpace Ω] (x : RawSurfaceData Ω), IsSurface κ x →
  ∀ c : FiniteChartCode, ∀ᵐ z ∂allChartMeasure x.primary c, ∀ b, ∃ l, Located x c b z l

/-- **Proved.** -/
theorem Locates_of (h1 : CriticalFK.S48.TreeExists) (h3 : CriticalFK.S48.FanTheorem) : CriticalFK.P1996.Locates := by
  intro κ Ω _ x hx c
  have hp := P599.marked_of_surface κ x hx
  have := P599.Cut.markLaw_sfinite
  have up : ∀ {q : Ω → Prop}, (∀ᵐ ω ∂x.primary.law, q ω) → ∀ᵐ z ∂allChartMeasure x.primary c, q z.1 := fun h => ae_restrict_of_ae (Measure.quasiMeasurePreserving_fst.ae h)
  filter_upwards [up (P1692.base_ae (P1472.kind_of hp) h1 h3), ae_restrict_of_ae (clean_ae h1 h3 (P1844.Gap3_of h1 h3) hp), P1867.real_ae h1 h3 hp c] with z a1 a2 a3 b
  exact located_of a1.1 a1.2 a2.2 (fun _ _ hv => P1472.generic_free a2.1 hv) a3 b

end CriticalFK.P1996
