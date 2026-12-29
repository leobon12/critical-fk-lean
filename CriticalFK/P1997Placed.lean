import CriticalFK.P1996Locate

/-! P1997: the spots of `P1996.Located` once more, with the limit times of the stops (`Placed`). A stop which is not `.start` has a positive time. The two long proofs are those of `P1996.sweep_spot` and `P1996.terminal_spot`. -/
noncomputable section
open Set MeasureTheory ProbabilityTheory Filter Topology IGBlueprint
open scoped ENNReal NNReal Classical
namespace CriticalFK.P1997
open I01 P1153 P1374 P1160 P1823 P1866 P1996

/-- The caller n is the caller at a, and its stop s has the limit time τ. -/
def StopsAt {Ω : Type} [MeasurableSpace Ω] (x : RawSurfaceData Ω) (c : FiniteChartCode) (z : Ω × MosaicMarks) (n : S12.Address) (s : MosaicTime) (a : S12.Address) (τ : ℝ≥0) : Prop :=
  (∀ᶠ j in atTop, mosaicCaller (x.primary.finite j z.1) n = finiteCaller (x.primary.finite j z.1) a) ∧
  Tendsto (fun j => (requestStep (x.primary.finite j z.1) (x.primary.scale j) (mosaicRequests c.key.requests) z.2 n s : ℝ) / F05.peelingTime (x.primary.scale j)) atTop (𝓝 (τ : ℝ))

/-- The pieces of a block belong to the spots l. -/
structure Placed {Ω : Type} [MeasurableSpace Ω] (x : RawSurfaceData Ω) (c : FiniteChartCode) (b : Fin c.blocks) (z : Ω × MosaicMarks) (l : ℕ → Spot) : Prop where
  sweep : ∀ k i n s s', (c.groups.getD b.val [])[k]? = some i → (mosaicRequests c.key.requests)[i]? = some (.sweep n s s') →
    IsSpan (surfaceInput x z.1) (l k) ∧ StopsAt x c z n s (l k).1 (l k).2.1 ∧ StopsAt x c z n s' (l k).1 (l k).2.2 ∧
    ∀ u w : ℚ, max u 0 < min w 1 → FollowsWindow x.primary z.1 (fun j => refinedCell MosaicPiece.part c b (x.primary.finite j z.1) (x.primary.scale j) z.2 (.inr (k,u,w))) (l k).1
      (cutTime (l k).2.1 (l k).2.2 u) (cutTime (l k).2.1 (l k).2.2 (min w 1))
  terminal : ∀ k i n s, (c.groups.getD b.val [])[k]? = some i → (mosaicRequests c.key.requests)[i]? = some (.terminal n s) →
    (IsRest (surfaceInput x z.1) (l k) ∧ HasRim (surfaceInput x z.1) (l k).1) ∧ StopsAt x c z n s (l k).1 (l k).2.1 ∧ (s ≠ .start → 0 < (l k).2.1) ∧
    FollowsRest x.primary z.1 (fun j => refinedCell MosaicPiece.part c b (x.primary.finite j z.1) (x.primary.scale j) z.2 (.inr (k,0,1))) (l k).1 (l k).2.1

variable {Ω : Type} [MeasurableSpace Ω]

theorem time_pos {p : PrimaryData Ω} {ω : Ω} {m : MosaicMarks} (g : Base p ω) {a : S12.Address} {v} (hv : (p.limit ω).tree a = .inr v) {n : S12.Address} (hf : P873.Follows p ω n a) {q : MosaicRequests}
    (hq : Positive q) {t : MosaicTime} (h : ∀ᶠ j in atTop, ValidTime (p.finite j ω) (p.scale j) q m n t) (h0 : t ≠ .start) {τ : ℝ≥0}
    (hτ : Tendsto (fun j => (requestStep (p.finite j ω) (p.scale j) q m n t : ℝ) / F05.peelingTime (p.scale j)) atTop (𝓝 (τ : ℝ))) : 0 < τ := by
  have hT : Tendsto (fun j => F05.peelingTime (p.scale j)) atTop atTop := T_atTop g.scale
  have pos {σ : ℝ≥0} (h : G (path v) σ ≠ 0) : 0 < σ := pos_iff_ne_zero.2 fun h' => h (by rw [h', G_zero])
  rw [← NNReal.coe_pos]
  cases t with
  | start => exact absurd rfl h0
  | stop => obtain ⟨j, hj⟩ := h.exists; exact absurd rfl hj.2.1
  | mark lo hi k =>
    obtain ⟨j, hj⟩ := h.exists
    obtain ⟨h1, -, h2, -⟩ := hj.1
    have h3 := (tendsto_nat_floor_mul_div_atTop (h1.trans h2.le)).comp hT
    rw [tendsto_nhds_unique hτ (h3.congr fun j => by simp only [Function.comp, requestStep, mul_comm])]
    exact h1.trans_lt h2
  | beforeJump i =>
    obtain ⟨I, σ, -, g1, g2, g3⟩ := designated_limit g hv hf hq (i := i) (h.mono fun j hj => hj.2.2 i (Or.inl rfl))
    rw [tendsto_nhds_unique hτ ((P1374.at_tendsto g hv g2).congr' (g3.mono fun j hj => by simp only [requestStep, hj, Option.getD_some]))]
    exact NNReal.coe_pos.2 (pos g1)
  | afterJump i =>
    obtain ⟨I, σ, -, g1, g2, g3⟩ := designated_limit g hv hf hq (i := i) (h.mono fun j hj => hj.2.2 i (Or.inr rfl))
    have h4 := (P1374.at_tendsto g hv g2).add (tendsto_inv_atTop_zero.comp hT)
    rw [add_zero] at h4
    rw [tendsto_nhds_unique hτ (h4.congr' (g3.mono fun j hj => by simp only [requestStep, hj, Option.map_some, Option.getD_some, Function.comp]; push_cast; ring))]
    exact NNReal.coe_pos.2 (pos g1)

variable {x : RawSurfaceData Ω} {c : FiniteChartCode} {b : Fin c.blocks} {z : Ω × MosaicMarks}

section
variable (g : Base x.primary z.1) (hG : ∀ A, Good (val (x.primary.limit z.1) A)) (hm : Quiet (x.primary.limit z.1) z.2)
  (hF : ∀ a v, (x.primary.limit z.1).tree a = .inr v → P1472.Free z.2 v) (hr : ∀ᶠ j in atTop, c.Realized (x.primary.finite j z.1) (x.primary.scale j) z.2)
include g hG hm hr

include hF in
theorem sweep_placed {k i : ℕ} {n : S12.Address} {t t' : MosaicTime} (e1 : (c.groups.getD b.val [])[k]? = some i) (e2 : (mosaicRequests c.key.requests)[i]? = some (.sweep n t t')) : ∃ l : Spot,
    IsSpan (surfaceInput x z.1) l ∧ StopsAt x c z n t l.1 l.2.1 ∧ StopsAt x c z n t' l.1 l.2.2 ∧
    ∀ u w : ℚ, max u 0 < min w 1 → FollowsWindow x.primary z.1 (fun j => refinedCell MosaicPiece.part c b (x.primary.finite j z.1) (x.primary.scale j) z.2 (.inr (k,u,w))) l.1
      (cutTime l.2.1 l.2.2 u) (cutTime l.2.1 l.2.2 (min w 1)) := by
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
  refine ⟨(a, σ, τ), ⟨v, node_at ha, hst, hτ⟩, ⟨hf, h1.1.congr' (h3.mono fun j hj => by dsimp only; rw [hj.2.1])⟩, ⟨hf, h2.1.congr' (h3.mono fun j hj => by dsimp only; rw [hj.2.2])⟩, fun u w huw => ?_⟩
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

theorem terminal_placed {k i : ℕ} {n : S12.Address} {t : MosaicTime} (e1 : (c.groups.getD b.val [])[k]? = some i) (e2 : (mosaicRequests c.key.requests)[i]? = some (.terminal n t)) : ∃ l : Spot,
    (IsRest (surfaceInput x z.1) l ∧ HasRim (surfaceInput x z.1) l.1) ∧ StopsAt x c z n t l.1 l.2.1 ∧ (t ≠ .start → 0 < l.2.1) ∧
    FollowsRest x.primary z.1 (fun j => refinedCell MosaicPiece.part c b (x.primary.finite j z.1) (x.primary.scale j) z.2 (.inr (k,0,1))) l.1 l.2.1 := by
  have hl : P1311.Legal x.primary z.1 z.2 c.key.requests := hr.mono fun j hj => hj.1.2.1
  have hS := hr.mono fun j hj => hj.1.2.2.1
  have hq := hl.positive
  have hV := hl.at e2
  obtain ⟨a, v, ha, hf⟩ := follow g n (hV.mono fun j hj => P1311.state_caller hj.2.1)
  have v1 := hV.mono fun j hj => hj.2.2.2.1
  obtain ⟨f, σ, hf1, hne, -, hf2⟩ := cut_end g hG ha hf hq hm v1
  have h1T : Tendsto (fun j => (requestStep (x.primary.finite j z.1) (x.primary.scale j) (mosaicRequests c.key.requests) z.2 n t : ℝ) / F05.peelingTime (x.primary.scale j)) atTop (𝓝 (σ : ℝ)) :=
    (hf1.tendsto g ha).congr' (hf2.mono fun j hj => by dsimp only; rw [hj])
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
  refine ⟨(a, σ, σ), ⟨⟨v, node_at ha, hσ⟩, v, node_at ha, (node_good hG ha).start⟩, ⟨hf, h1T⟩, fun h => time_pos g ha hf hq v1 h h1T, v, f, σ, ha, rfl, hlt, q1, ?_⟩
  · filter_upwards [hf2, hf, hst] with j w1 w2 w3
    obtain ⟨y, hy⟩ := Option.isSome_iff_exists.1 w3
    refine ⟨y, by rw [← P873.state_same w2]; exact hy, ?_⟩
    show ((blockPiece c b _ _ _ k).map fun p => p.part 0 (min 1 1)).getD ∅ = _
    rw [piece_at e1 e2]
    change ((mosaicState (x.primary.finite j z.1) n (requestStep (x.primary.finite j z.1) (x.primary.scale j) (mosaicRequests c.key.requests) z.2 n t)).map
      (fun z : PeelState (ST1.representative (x.primary.finite j z.1).2.1.1.1) => z.disk.cell)).getD ∅ = _
    rw [w1, hy]; rfl

include hF in
theorem placed_of (b : Fin c.blocks) : ∃ l, Placed x c b z l := by
  have key : ∀ k, ∃ l : Spot, (∀ i n s s', (c.groups.getD b.val [])[k]? = some i → (mosaicRequests c.key.requests)[i]? = some (.sweep n s s') →
      IsSpan (surfaceInput x z.1) l ∧ StopsAt x c z n s l.1 l.2.1 ∧ StopsAt x c z n s' l.1 l.2.2 ∧
      ∀ u w : ℚ, max u 0 < min w 1 → FollowsWindow x.primary z.1 (fun j => refinedCell MosaicPiece.part c b (x.primary.finite j z.1) (x.primary.scale j) z.2 (.inr (k,u,w))) l.1
        (cutTime l.2.1 l.2.2 u) (cutTime l.2.1 l.2.2 (min w 1))) ∧
      ∀ i n s, (c.groups.getD b.val [])[k]? = some i → (mosaicRequests c.key.requests)[i]? = some (.terminal n s) →
      (IsRest (surfaceInput x z.1) l ∧ HasRim (surfaceInput x z.1) l.1) ∧ StopsAt x c z n s l.1 l.2.1 ∧ (s ≠ .start → 0 < l.2.1) ∧
      FollowsRest x.primary z.1 (fun j => refinedCell MosaicPiece.part c b (x.primary.finite j z.1) (x.primary.scale j) z.2 (.inr (k,0,1))) l.1 l.2.1 := by
    intro k
    by_cases h1 : ∃ i n s s', (c.groups.getD b.val [])[k]? = some i ∧ (mosaicRequests c.key.requests)[i]? = some (.sweep n s s')
    · obtain ⟨i, n, s, s', e1, e2⟩ := h1
      obtain ⟨l, hl⟩ := sweep_placed g hG hm hF hr e1 e2
      refine ⟨l, ?_, ?_⟩
      · intro i' n' t t' h h'
        obtain rfl := Option.some.inj (e1.symm.trans h)
        have := e2.symm.trans h'
        simp only [Option.some.injEq, MosaicRequest.sweep.injEq] at this
        obtain ⟨rfl, rfl, rfl⟩ := this
        exact hl
      · intro i' n' t h h'
        obtain rfl := Option.some.inj (e1.symm.trans h)
        exact absurd (Option.some.inj (e2.symm.trans h')) (by simp)
    by_cases h2 : ∃ i n s, (c.groups.getD b.val [])[k]? = some i ∧ (mosaicRequests c.key.requests)[i]? = some (.terminal n s)
    · obtain ⟨i, n, s, e1, e2⟩ := h2
      obtain ⟨l, hl⟩ := terminal_placed g hG hm hr e1 e2
      refine ⟨l, fun i' n' t t' h h' => absurd ⟨i', n', t, t', h, h'⟩ h1, ?_⟩
      intro i' n' t h h'
      obtain rfl := Option.some.inj (e1.symm.trans h)
      have := e2.symm.trans h'
      simp only [Option.some.injEq, MosaicRequest.terminal.injEq] at this
      obtain ⟨rfl, rfl⟩ := this
      exact hl
    · exact ⟨([],0,0), fun i n s s' h h' => absurd ⟨i, n, s, s', h, h'⟩ h1, fun i n s h h' => absurd ⟨i, n, s, h, h'⟩ h2⟩
  choose l hl using key
  exact ⟨l, fun k => (hl k).1, fun k => (hl k).2⟩
end

theorem Placed.at_sweep {l : ℕ → Spot} (h : Placed x c b z l) {k : ℕ} (hk : kindAt c b k = some 1) : IsSpan (surfaceInput x z.1) (l k) ∧
    ∀ u w : ℚ, max u 0 < min w 1 → FollowsWindow x.primary z.1 (fun j => refinedCell MosaicPiece.part c b (x.primary.finite j z.1) (x.primary.scale j) z.2 (.inr (k,u,w))) (l k).1
      (cutTime (l k).2.1 (l k).2.2 u) (cutTime (l k).2.1 (l k).2.2 (min w 1)) := by
  obtain ⟨i, r, e1, e2, e3⟩ := request_of hk
  cases r with
  | sweep n t t' => exact ⟨(h.sweep k i n t t' e1 e2).1, (h.sweep k i n t t' e1 e2).2.2.2⟩
  | _ => simp [requestKind] at e3

theorem Placed.at_terminal {l : ℕ → Spot} (h : Placed x c b z l) {k : ℕ} (hk : kindAt c b k = some 6) : (IsRest (surfaceInput x z.1) (l k) ∧ HasRim (surfaceInput x z.1) (l k).1) ∧
    FollowsRest x.primary z.1 (fun j => refinedCell MosaicPiece.part c b (x.primary.finite j z.1) (x.primary.scale j) z.2 (.inr (k,0,1))) (l k).1 (l k).2.1 := by
  obtain ⟨i, r, e1, e2, e3⟩ := request_of hk
  cases r with
  | terminal n t => exact ⟨(h.terminal k i n t e1 e2).1, (h.terminal k i n t e1 e2).2.2.2⟩
  | _ => simp [requestKind] at e3

/-- **Every sweep and every terminal of a chart belongs to a spot.** -/
theorem placed_ae (h1 : CriticalFK.S48.TreeExists) (h3 : CriticalFK.S48.FanTheorem) {κ : SurfaceKind} (hx : IsSurface κ x) (c : FiniteChartCode) :
    ∀ᵐ z ∂allChartMeasure x.primary c, ∀ b, ∃ l, Placed x c b z l := by
  have hp := P599.marked_of_surface κ x hx
  have := P599.Cut.markLaw_sfinite
  have up : ∀ {q : Ω → Prop}, (∀ᵐ ω ∂x.primary.law, q ω) → ∀ᵐ z ∂allChartMeasure x.primary c, q z.1 := fun h => ae_restrict_of_ae (Measure.quasiMeasurePreserving_fst.ae h)
  filter_upwards [up (P1692.base_ae (P1472.kind_of hp) h1 h3), ae_restrict_of_ae (clean_ae h1 h3 (P1844.Gap3_of h1 h3) hp), P1867.real_ae h1 h3 hp c] with z a1 a2 a3 b
  exact placed_of a1.1 a1.2 a2.2 (fun _ _ hv => P1472.generic_free a2.1 hv) a3 b

end CriticalFK.P1997
