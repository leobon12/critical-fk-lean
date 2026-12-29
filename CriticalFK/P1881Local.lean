import CriticalFK.P1661

/-! P1881: near a path whose jumps have pairwise different sizes, no path has two increments of almost the same size over two
different cells of a fine grid. -/
noncomputable section
open Set MeasureTheory Filter Topology
open scoped Classical ENNReal NNReal
namespace CriticalFK.P1881
open GMCTilings

/-- The coordinate s of w has the jump a at the time t. -/
def JumpAt (w : S12.SidePath) (s : Fin 2) (t : ℝ≥0) (a : ℝ) : Prop :=
  Tendsto (fun x => w x s) (𝓝[<] t) (𝓝 (w t s - a))

/-- Two jumps of the same size are the same jump. -/
def Fine (w : S12.SidePath) : Prop := ∀ s t a s' t' a', 0 < t → 0 < t' → JumpAt w s t a → JumpAt w s' t' a' → a ≠ 0 →
  |a| = |a'| → s = s' ∧ t = t'

/-- Increment of the coordinate s over the cell i of the grid of mesh m. -/
def inc (w : S12.SidePath) (m : ℝ≥0) (i : ℕ) (s : Fin 2) : ℝ := w (((i + 1 : ℕ) : ℝ≥0) * m) s - w ((i : ℝ≥0) * m) s

/-- Two cells before T with large increments of almost the same size. -/
def Tie (κ : ℝ) (T : ℝ≥0) (s s' : Fin 2) (δ : ℝ) (w : S12.SidePath) : Prop :=
  ∃ (m : ℝ≥0) (i i' : ℕ), (m : ℝ) ≤ δ ∧ i ≠ i' ∧ ((i + 1 : ℕ) : ℝ≥0) * m ≤ T ∧ ((i' + 1 : ℕ) : ℝ≥0) * m ≤ T ∧
    κ ≤ |inc w m i s| ∧ κ ≤ |inc w m i' s'| ∧
    |(|inc w m i s| - |inc w m i' s'|)| ≤ δ * (1 + |inc w m i s| + |inc w m i' s'|)

theorem Tie.mono {κ : ℝ} {T : ℝ≥0} {s s' : Fin 2} {δ δ' : ℝ} {w : S12.SidePath} (h : δ ≤ δ') (ht : Tie κ T s s' δ w) :
    Tie κ T s s' δ' w := by
  obtain ⟨m, i, i', h1, h2, h3, h4, h5, h6, h7⟩ := ht
  exact ⟨m, i, i', h1.trans h, h2, h3, h4, h5, h6, h7.trans (by gcongr)⟩

theorem coord_le (x y : EuclideanSpace ℝ (Fin 2)) (s : Fin 2) : |x s - y s| ≤ dist x y := by
  rw [dist_eq_norm]; exact PiLp.norm_apply_le (x - y) s

/-- A path near w₀ after a change of time. -/
def Near (ε : ℝ) (K : ℝ≥0) (w₀ w : S12.SidePath) (l : ℝ≥0 ≃o ℝ≥0) : Prop :=
  (∀ t, |(l t : ℝ) - t| ≤ ε) ∧ ∀ t ≤ K, dist (w (l t)) (w₀ t) ≤ ε

/-- Along an ultrafilter: a short cell with a large increment closes in on one time t, which is inside of it after every good change of
time, and its ends converge to the two values of w₀ at t. -/
theorem cell_limit {ι : Type*} (U : Ultrafilter ι) {f : ι → S12.SidePath} {w₀ : S12.SidePath}
    {u v : ι → ℝ≥0} {T : ℝ≥0} (hv : ∀ᶠ p in U, v p ≤ T) (huv : ∀ᶠ p in U, u p ≤ v p)
    (hd : Tendsto (fun p => (v p : ℝ) - u p) U (𝓝 0)) {κ : ℝ} (hκ : 0 < κ) (s : Fin 2)
    (hf : Tendsto f U (𝓝 w₀)) (h : ∀ᶠ p in U, κ ≤ |f p (v p) s - f p (u p) s|) :
    ∃ (t : ℝ≥0) (a : ℝ), 0 < t ∧ JumpAt w₀ s t a ∧ Tendsto (fun p => f p (v p) s - f p (u p) s) U (𝓝 a) ∧
      ∃ ε > 0, ∀ ε' ≤ ε, ∀ᶠ p in U, ∀ l, Near ε' (T + 1) w₀ (f p) l → u p < l t ∧ l t ≤ v p := by
  obtain ⟨t, htT, ht⟩ := (isCompact_Icc : IsCompact (Icc (0:ℝ≥0) T)).ultrafilter_le_nhds (U.map u) (by
    have : ∀ᶠ p in U, u p ∈ Icc (0:ℝ≥0) T := by
      filter_upwards [hv, huv] with p h1 h2 using ⟨zero_le, h2.trans h1⟩
    exact le_principal_iff.2 this)
  have hu : Tendsto (fun p => (u p : ℝ)) U (𝓝 t) := (NNReal.continuous_coe.tendsto t).comp ht
  have hv' : Tendsto (fun p => (v p : ℝ)) U (𝓝 t) := by simpa using hu.add hd
  obtain ⟨L, hL⟩ := w₀.cadlag.tendsto_nhdsLT t
  have hL : Tendsto w₀ (𝓝[<] t) (𝓝 L) := hL
  have hR : Tendsto w₀ (𝓝[≥] t) (𝓝 (w₀ t)) := (continuousWithinAt_Ioi_iff_Ici.1 (w₀.cadlag.isRightContinuous t)).tendsto
  -- one end of the cell
  have side : ∀ η : ℝ, 0 < η → ∃ ε, 0 < ε ∧ ε ≤ η ∧ ∀ ε' ≤ ε, ∀ y : ι → ℝ≥0, Tendsto (fun p => (y p : ℝ)) U (𝓝 t) →
      (∀ᶠ p in U, y p ≤ T) → ∀ᶠ p in U, ∀ l, Near ε' (T + 1) w₀ (f p) l →
        (y p < l t ∧ dist (f p (y p)) L ≤ 2 * η) ∨ (l t ≤ y p ∧ dist (f p (y p)) (w₀ t) ≤ 2 * η) := by
    intro η hη
    have e1 := hL.eventually (Metric.ball_mem_nhds _ hη)
    have e2 := hR.eventually (Metric.ball_mem_nhds _ hη)
    rw [eventually_nhdsWithin_iff] at e1 e2
    obtain ⟨r, hr, hr'⟩ := Metric.eventually_nhds_iff.1 (e1.and e2)
    refine ⟨min (min (r/4) η) (1/2), by positivity, (min_le_left _ _).trans (min_le_right _ _), fun ε' hε' y hy hyT => ?_⟩
    have b1 : ε' ≤ r/4 := hε'.trans ((min_le_left _ _).trans (min_le_left _ _))
    have b2 : ε' ≤ η := hε'.trans ((min_le_left _ _).trans (min_le_right _ _))
    have b3 : ε' ≤ 1/2 := hε'.trans (min_le_right _ _)
    filter_upwards [hy.eventually (Metric.ball_mem_nhds _ (show 0 < r/4 by positivity)), hyT] with p h1 h2 l hl
    have h1 : |(y p : ℝ) - t| < r/4 := h1
    set x := l.symm (y p)
    have hx : l x = y p := l.apply_symm_apply _
    have h3 := hl.1 x
    rw [hx] at h3
    have h3' := abs_le.1 h3
    have h1' := abs_lt.1 h1
    have h4 : dist x t < r := by
      rw [NNReal.dist_eq, abs_lt]; constructor <;> linarith
    have h5 : x ≤ T + 1 := by
      have h2 : (y p : ℝ) ≤ T := by exact_mod_cast h2
      rw [← NNReal.coe_le_coe]; push_cast; linarith
    have h6 := hl.2 x h5
    rw [hx] at h6
    rcases lt_or_ge x t with hlt | hge
    · refine Or.inl ⟨by rw [← hx]; exact l.lt_iff_lt.2 hlt, ?_⟩
      have h7 : dist (w₀ x) L < η := (hr' h4).1 hlt
      linarith [dist_triangle (f p (y p)) (w₀ x) L]
    · refine Or.inr ⟨by rw [← hx]; exact l.le_iff_le.2 hge, ?_⟩
      have h7 : dist (w₀ x) (w₀ t) < η := (hr' h4).2 hge
      linarith [dist_triangle (f p (y p)) (w₀ x) (w₀ t)]
  have huT : ∀ᶠ p in U, u p ≤ T := by filter_upwards [hv, huv] with p h1 h2 using h2.trans h1
  -- both ends
  have both : ∀ η : ℝ, 0 < η → η ≤ κ / 16 → ∃ ε, 0 < ε ∧ ∀ ε' ≤ ε, ∀ᶠ p in U, ∀ l, Near ε' (T + 1) w₀ (f p) l →
      u p < l t ∧ l t ≤ v p ∧ dist (f p (u p)) L ≤ 2 * η ∧ dist (f p (v p)) (w₀ t) ≤ 2 * η := by
    intro η hη hηκ
    obtain ⟨ε, h1, -, h2⟩ := side η hη
    refine ⟨ε, h1, fun ε' hε' => ?_⟩
    filter_upwards [h2 ε' hε' u hu huT, h2 ε' hε' v hv' hv, h, huv] with p h3 h4 h5 h6 l hl
    have h7 := h5.trans (coord_le (f p (v p)) (f p (u p)) s)
    rcases h3 l hl with ⟨a1, a2⟩ | ⟨a1, a2⟩ <;> rcases h4 l hl with ⟨a3, a4⟩ | ⟨a3, a4⟩
    · have := dist_triangle_right (f p (v p)) (f p (u p)) L
      linarith
    · exact ⟨a1, a3, a2, a4⟩
    · exact absurd (a1.trans h6) (not_le.2 a3)
    · have := dist_triangle_right (f p (v p)) (f p (u p)) (w₀ t)
      linarith
  have hlim : Tendsto (fun p => f p (v p) s - f p (u p) s) U (𝓝 (w₀ t s - L s)) := by
    refine Metric.tendsto_nhds.2 fun e he => ?_
    obtain ⟨ε, h1, h2⟩ := both (min (e / 8) (κ / 16)) (by positivity) (min_le_right _ _)
    filter_upwards [h2 ε le_rfl, CadlagPath.tendsto_iff_forall_timeChange.1 hf ε h1 (T + 1)] with p h3 ⟨l, h4, h5⟩
    obtain ⟨-, -, a1, a2⟩ := h3 l ⟨h4, h5⟩
    have a3 := (coord_le _ _ s).trans a1
    have a4 := (coord_le _ _ s).trans a2
    have a5 := min_le_left (e / 8) (κ / 16)
    rw [Real.dist_eq]
    rw [abs_le] at a3 a4
    refine abs_lt.2 ⟨by linarith, by linarith⟩
  obtain ⟨ε, h1, h2⟩ := both (κ / 16) (by positivity) le_rfl
  refine ⟨t, w₀ t s - L s, ?_, ?_, hlim, ε, h1, fun ε' hε' => (h2 ε' hε').mono fun p hp l hl => ⟨(hp l hl).1, (hp l hl).2.1⟩⟩
  · obtain ⟨p, h3, ⟨l, h4, h5⟩⟩ := ((h2 ε le_rfl).and (CadlagPath.tendsto_iff_forall_timeChange.1 hf ε h1 (T + 1))).exists
    have h6 := (h3 l ⟨h4, h5⟩).1
    by_contra h0
    have h0 : t = 0 := le_antisymm (not_lt.1 h0) zero_le
    rw [h0, show l 0 = 0 from l.map_bot] at h6
    exact absurd h6 (not_lt.2 zero_le)
  · unfold JumpAt
    rw [sub_sub_cancel]
    exact ((EuclideanSpace.proj s : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ).continuous.tendsto L).comp hL

/-- **No ties near a fine path.** -/
theorem ties_local {w₀ : S12.SidePath} (h : Fine w₀) {κ : ℝ} (hκ : 0 < κ) (T : ℝ≥0) (s s' : Fin 2) :
    ∃ δ > 0, ∀ᶠ w in 𝓝 w₀, ¬ Tie κ T s s' δ w := by
  by_contra hcon
  push Not at hcon
  have hfr : ∃ᶠ p : S12.SidePath × ℝ in 𝓝 w₀ ×ˢ 𝓝[>] 0, Tie κ T s s' p.2 p.1 := by
    intro hev
    obtain ⟨pa, ha, pb, hb, hab⟩ := eventually_prod_iff.1 hev
    obtain ⟨δ, h1, h2⟩ := (hb.and self_mem_nhdsWithin).exists
    refine absurd (hcon δ h2) ?_
    rw [not_frequently]
    exact ha.mono fun w hw => hab hw h1
  have hne := frequently_iff_neBot.1 hfr
  let U : Ultrafilter (S12.SidePath × ℝ) := Ultrafilter.of ((𝓝 w₀ ×ˢ 𝓝[>] 0) ⊓ 𝓟 {p : S12.SidePath × ℝ | Tie κ T s s' p.2 p.1})
  have hU : (U : Filter _) ≤ (𝓝 w₀ ×ˢ 𝓝[>] 0) ⊓ 𝓟 {p : S12.SidePath × ℝ | Tie κ T s s' p.2 p.1} := Ultrafilter.of_le _
  have h1 : Tendsto (fun p : S12.SidePath × ℝ => p.1) U (𝓝 w₀) := tendsto_fst.mono_left (hU.trans inf_le_left)
  have h2 : Tendsto (fun p : S12.SidePath × ℝ => p.2) U (𝓝 0) :=
    (tendsto_snd.mono_left (hU.trans inf_le_left)).mono_right nhdsWithin_le_nhds
  have h3 : ∀ᶠ p : S12.SidePath × ℝ in (U : Filter _), Tie κ T s s' p.2 p.1 := hU.trans inf_le_right (mem_principal_self _)
  have h4 : ∀ p : S12.SidePath × ℝ, ∃ (m : ℝ≥0) (i i' : ℕ), Tie κ T s s' p.2 p.1 → ((m : ℝ) ≤ p.2 ∧ i ≠ i' ∧
      ((i + 1 : ℕ) : ℝ≥0) * m ≤ T ∧ ((i' + 1 : ℕ) : ℝ≥0) * m ≤ T ∧ κ ≤ |inc p.1 m i s| ∧ κ ≤ |inc p.1 m i' s'| ∧
      |(|inc p.1 m i s| - |inc p.1 m i' s'|)| ≤ p.2 * (1 + |inc p.1 m i s| + |inc p.1 m i' s'|)) := fun p => by
    by_cases ht : Tie κ T s s' p.2 p.1
    · obtain ⟨m, i, i', ht⟩ := ht
      exact ⟨m, i, i', fun _ => ht⟩
    · exact ⟨0, 0, 0, fun h => absurd h ht⟩
  choose m i i' h5 using h4
  have h6 := h3.mono fun p hp => h5 p hp
  have hm : Tendsto (fun p => (m p : ℝ)) U (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h2 (.of_forall fun p => NNReal.coe_nonneg _) (h6.mono fun p hp => hp.1)
  have cell : ∀ j : S12.SidePath × ℝ → ℕ, (∀ᶠ p in U, ((j p : ℝ≥0)) * m p ≤ ((j p + 1 : ℕ) : ℝ≥0) * m p) ∧
      Tendsto (fun p => ((((j p + 1 : ℕ) : ℝ≥0) * m p : ℝ≥0) : ℝ) - (((j p : ℝ≥0) * m p : ℝ≥0) : ℝ)) U (𝓝 0) := fun j => by
    refine ⟨.of_forall fun p => by gcongr; omega, hm.congr fun p => ?_⟩
    push_cast; ring
  obtain ⟨t, a, t0, ja, la, ε, hε, ca⟩ := cell_limit U (h6.mono fun p hp => hp.2.2.1) (cell i).1 (cell i).2 hκ s h1
    (h6.mono fun p hp => hp.2.2.2.2.1)
  obtain ⟨t', a', t0', ja', la', ε', hε', ca'⟩ := cell_limit U (h6.mono fun p hp => hp.2.2.2.1) (cell i').1 (cell i').2 hκ s' h1
    (h6.mono fun p hp => hp.2.2.2.2.2.1)
  have h7 : κ ≤ |a| := ge_of_tendsto la.abs (h6.mono fun p hp => hp.2.2.2.2.1)
  have h8 : |a| = |a'| := by
    have h9 := (la.abs.sub la'.abs).abs
    have h10 := h2.mul ((tendsto_const_nhds (x := (1:ℝ))).add la.abs |>.add la'.abs)
    rw [zero_mul] at h10
    have := le_of_tendsto_of_tendsto h9 h10 (h6.mono fun p hp => hp.2.2.2.2.2.2)
    exact sub_eq_zero.1 (abs_eq_zero.1 (le_antisymm this (abs_nonneg _)))
  obtain ⟨-, rfl⟩ := h s t a s' t' a' t0 t0' ja ja' (abs_pos.1 (hκ.trans_le h7)) h8
  have h9 : 0 < min ε ε' := lt_min hε hε'
  obtain ⟨p, b1, b2, b3, ⟨l, b4, b5⟩⟩ := ((ca _ (min_le_left ε ε')).and ((ca' _ (min_le_right ε ε')).and
    (h6.and (CadlagPath.tendsto_iff_forall_timeChange.1 h1 _ h9 (T + 1))))).exists
  obtain ⟨c1, c2⟩ := b1 l ⟨b4, b5⟩
  obtain ⟨c3, c4⟩ := b2 l ⟨b4, b5⟩
  have aux : ∀ j j' : ℕ, (j : ℝ≥0) * m p < l t → l t ≤ ((j' + 1 : ℕ) : ℝ≥0) * m p → ¬ j' < j := fun j j' d1 d2 hlt => by
    have : ((j' + 1 : ℕ) : ℝ≥0) * m p ≤ (j : ℝ≥0) * m p := by gcongr; omega
    exact absurd (d1.trans_le (d2.trans this)) (lt_irrefl _)
  exact b3.2.1 (le_antisymm (not_lt.1 (aux _ _ c1 c4)) (not_lt.1 (aux _ _ c3 c2)))

end CriticalFK.P1881
