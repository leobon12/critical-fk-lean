import CriticalFK.P490Limit

/-! P490: `S48.LevelLifts` (S2 of the coupling step, pp. 78, 80, 81, (5.2), (5.3)). No hypothesis is used. -/
noncomputable section
open Set Filter Topology MeasureTheory Metric
open scoped ENNReal NNReal Classical
namespace CriticalFK.P490
open S48 S08 S09 F14

variable {Ω : Type} [MeasurableSpace Ω]
variable {T : TreeSpace Ω} {ω : Ω} {L : LevelData} {F : ChildFrames L} {𝒦 : ℕ → Set (Set ℂ)}
  {J : ∀ n, I01.JoinedDisk (L.x n).1.1 (L.x n).1.2} {G : ∀ n, Cap (J n) → ℂ} {U : Ultrafilter ℕ}

theorem exists_setup (hL : Level T ω L) (hJ : ∀ n, (J n).Exact) (hG : IsLevelMap T ω L J F G) (hU : (U : Filter ℕ) ≤ atTop) :
    ∃ c E l, Setup T ω L F J G U c E l := by
  have hreg : S07.CornerRegular (T.path ω) := hL.2.2.2.1.2.2.1.1
  choose c E hT using fun n => exists_track (hL.2.1 n).2.2.1
  have hone : ∀ n, (1:ℝ) < L.size n := fun n => by
    have : 2 ≤ L.size n := (hL.2.1 n).1
    exact_mod_cast this
  obtain ⟨l, hl⟩ := diag (Y := fun _ => ℝ≥0 ≃o ℝ≥0) hU (Q := fun k n l => ∃ h : ℝ≥0, (T.path ω).1.toReal - h < 1 / ((k:ℝ) + 1) ∧
      ∀ t ≤ h, |(l t : ℝ) - t| < 1 / ((k:ℝ) + 1) ∧
        dist (vectorEval (sequencePath (L.size n) (L.split n) (asSequence (L.word n))) (l t)) ((T.path ω).2.val t) < 1 / ((k:ℝ) + 1))
    (fun k n l ⟨h, h1, h2⟩ => by
      have h3 : 1 / (((k + 1 : ℕ) : ℝ) + 1) ≤ 1 / ((k:ℝ) + 1) := by push_cast; gcongr; linarith
      exact ⟨h, h1.trans_le h3, fun t ht => ⟨(h2 t ht).1.trans_le h3, (h2 t ht).2.trans_le h3⟩⟩)
    (fun k => by
      filter_upwards [hU (hL.2.2.2.2.2.2 (1 / ((k:ℝ) + 1)) (by positivity))] with n hn
      obtain ⟨h, -, h1, -, l, h2⟩ := hn
      exact ⟨l, h, h1, h2⟩)
  refine ⟨c, E, l, hL, hJ, hG, hU, hT, fun H hH => ⟨hreg, hone, ?_, hH, fun ε hε => ?_⟩⟩
  · exact tendsto_natCast_atTop_atTop.comp (hL.1.mono_left hU)
  · have hH' : (H : ℝ) < (T.path ω).1.toReal := by
      have := (ENNReal.toReal_lt_toReal ENNReal.coe_ne_top hreg.2.1.ne).2 hH
      simpa using this
    obtain ⟨k, hk⟩ := exists_nat_one_div_lt (lt_min hε (sub_pos.2 hH'))
    filter_upwards [hl k] with n ⟨h, h1, h2⟩
    have hHh : H ≤ h := by
      rw [← NNReal.coe_le_coe]
      linarith [min_le_right ε ((T.path ω).1.toReal - H)]
    have hkε := hk.trans_le (min_le_left _ _)
    exact ⟨fun t ht => (h2 t (ht.trans hHh)).1.trans hkε, fun t ht => (h2 t (ht.trans hHh)).2.trans hkε⟩

theorem attach_child {D : Filling} {a : Step} {C E : Piece D} (h : Attach D a C E) : C.filling.1 = a.child := by
  rcases a with ⟨_ | _, j⟩ | ⟨s, runs⟩
  · exact h.1
  · exact h.1
  · exact h.2.1

/-- For large `n` the jump `j` has a piece with positive perimeter. -/
theorem piece_exists (hL : Level T ω L) {j : ℕ} (hj : (T.piece ω j).isSome) :
    ∀ᶠ n in atTop, ∃ P, (L.pieces n)[L.step j n]? = some P ∧ 0 < P.filling.1 := by
  obtain ⟨p, hp⟩ := Option.isSome_iff_exists.1 hj
  obtain ⟨-, hexp, -, hgeo, -, hjump, -⟩ := hL
  have hpos : 0 < p.perimeter := (hgeo.2.2.2.2.2.2.2.2.2.1 j p hp).1
  have hm : S07.MatchedJumps (T.branch ω) := hgeo.2.2.2.2.2.2.1
  obtain ⟨m, hm'⟩ : ∃ m, (T.branch ω).exploration.offspring m = some p := by
    have h1 : (match S07.jumpEnumeration (T.path ω) j with
      | none => none
      | some i => S07.jumpComponent (T.branch ω) i.1 i.2) = some p := hp
    split at h1
    · cases h1
    · unfold S07.jumpComponent at h1
      split_ifs at h1
      exact ⟨_, h1⟩
  obtain ⟨a, ha, -, hper, -⟩ := hm.1 m p hm'
  filter_upwards [hjump j p hp p.perimeter hpos] with n hn
  obtain ⟨a', ha', s, c', h1, -, -, -, -, -, h2, -⟩ := hn
  obtain rfl : a = a' := by
    have := ha.trans ha'.symm
    cases a <;> cases a' <;> first | rfl | cases this
  obtain ⟨c, E, hT⟩ := exists_track (hexp n).2.2.1
  obtain ⟨hi, hs⟩ := List.getElem?_eq_some_iff.1 h1
  obtain ⟨C, E', h3, -, -, h4⟩ := hT.step _ hi
  refine ⟨_, h3, ?_⟩
  change 0 < C.filling.1
  rw [attach_child h4, hs]
  by_contra h5
  have h6 : (s.child : ℝ) = 0 := by exact_mod_cast Nat.eq_zero_of_not_pos h5
  have h7 : S07.branchPath (T.branch ω) = T.path ω := rfl
  rw [h6, zero_div, zero_sub, abs_neg, abs_abs, ← h7, ← hper] at h2
  exact lt_irrefl _ h2

/-- The points of a piece away from its circle are images of points of the disk. -/
theorem Setup.reach {c E l} (S : Setup T ω L F J G U c E l) (K : KidsNear T ω L F 𝒦) {j : ℕ} (hj : (T.piece ω j).isSome)
    {w : ℂ} (hw : ‖w‖ < 1) {ε : ℝ} (hε : 0 < ε) : ∀ᶠ n in U, ∃ u ∈ capSide (J n), dist (G n u) (T.map ω j w) < ε := by
  filter_upwards [S.ultra (piece_exists S.lvl hj), S.agree hj hε, S.rings K hj (sub_pos.2 hw)] with n ⟨P, h, hp⟩ h1 h2
  have hP := (S.track n).piece (Sub.whole _) (whole_turn (S.ex n) (S.track n)) h
  have hv : plane ((F n _ P h hp).place ((F n _ P h hp).place.symm (OnePoint.some w))) = w := by
    rw [Homeomorph.apply_symm_apply]; rfl
  have hin : (F n _ P h hp).place.symm (OnePoint.some w) ∈ inner (F n _ P h hp).cap := by
    intro t p ht hr
    obtain ⟨x, hx, h3⟩ := h2 P h hp t hr
    have h4 := h3 p (by
      rw [ht]; exact (frame_side _ _).1 ⟨w, by simpa using hw.le, by rw [Homeomorph.apply_symm_apply]⟩)
    rw [ht, hv] at h4
    have h5 := norm_sub_norm_le x w
    rw [← dist_eq_norm, dist_comm, hx] at h5
    linarith
  obtain ⟨y, hy⟩ := rel_exists (S.ex n) (F n _ P h hp).exact hP.2 hin
  refine ⟨y, rel_side (S.ex n) hy, ?_⟩
  have := h1 P h hp _ y hy
  rwa [hv] at this

theorem dense_images (hL : Level T ω L) (K : KidsNear T ω L F 𝒦) (hJ : ∀ n, (J n).Exact) (hG : IsLevelMap T ω L J F G)
    {ε : ℝ} (hε : 0 < ε) : ∀ᶠ n in atTop, ∀ z ∈ closedBall (0 : ℂ) 1, ∃ u ∈ capSide (J n), dist (G n u) z < ε := by
  by_contra hcon
  have : (atTop ⊓ 𝓟 {n | ¬ ∀ z ∈ closedBall (0 : ℂ) 1, ∃ u ∈ capSide (J n), dist (G n u) z < ε}).NeBot :=
    frequently_iff_neBot.1 (not_eventually.1 hcon)
  let U := Ultrafilter.of (atTop ⊓ 𝓟 {n | ¬ ∀ z ∈ closedBall (0 : ℂ) 1, ∃ u ∈ capSide (J n), dist (G n u) z < ε})
  have hU : (U : Filter ℕ) ≤ atTop ⊓ 𝓟 _ := Ultrafilter.of_le _
  have hbad : ∀ᶠ n in U, ¬ ∀ z ∈ closedBall (0 : ℂ) 1, ∃ u ∈ capSide (J n), dist (G n u) z < ε :=
    le_principal_iff.1 (hU.trans inf_le_right)
  obtain ⟨c, E, l, S⟩ := exists_setup hL hJ hG (hU.trans inf_le_left)
  let z : ℕ → ℂ := fun n => if h : ∃ z ∈ closedBall (0 : ℂ) 1, ∀ u ∈ capSide (J n), ε ≤ dist (G n u) z then h.choose else 0
  have hz : ∀ᶠ n in U, z n ∈ closedBall (0 : ℂ) 1 ∧ ∀ u ∈ capSide (J n), ε ≤ dist (G n u) (z n) := by
    filter_upwards [hbad] with n hn
    push Not at hn
    simp only [z, hn, dite_true]; exact hn.choose_spec
  obtain ⟨z₀, h1, h2⟩ := (isCompact_closedBall (0:ℂ) 1).ultrafilter_le_nhds (U.map z) (by
    simp only [le_principal_iff, Ultrafilter.mem_coe, Ultrafilter.mem_map]
    exact hz.mono fun n hn => hn.1)
  have h2 : Tendsto z U (𝓝 z₀) := h2
  have h3 : z₀ ∈ closure (⋃ n ∈ {n | (T.piece ω n).isSome}, T.map ω n '' ball 0 1) :=
    hL.2.2.2.1.2.2.2.2.2.2.2.2.2.2.2.2.2.1 h1
  obtain ⟨y, hy, hyz⟩ := Metric.mem_closure_iff.1 h3 (ε / 3) (by linarith)
  simp only [mem_iUnion] at hy
  obtain ⟨j, hj, w, hw, rfl⟩ := hy
  obtain ⟨n, h4, ⟨u, hu, h5⟩, h6⟩ := (hz.and ((S.reach K hj (w := w) (by simpa using hw) (show 0 < ε / 3 by linarith)).and
    (Metric.tendsto_nhds.1 h2 (ε / 3) (by linarith)))).exists
  have h7 := h4.2 u hu
  have h8 := dist_triangle4 (G n u) (T.map ω j w) z₀ (z n)
  rw [dist_comm] at hyz h6
  linarith

theorem side_nonempty {D : Filling} {J : I01.JoinedDisk D.1 D.2} (hJ : J.Exact) : (capSide J).Nonempty :=
  ⟨spot J J.anchor (ST1.triangleCorner 0), (mem_capSide hJ _ _).2 fun _ => by simp [ST1.triangleCorner]⟩

theorem uniform_lifts (hL : Level T ω L) (K : KidsNear T ω L F 𝒦) (hJ : ∀ n, (J n).Exact) (hG : IsLevelMap T ω L J F G)
    {ε : ℝ} (hε : 0 < ε) : ∃ δ > 0, ∀ᶠ n in atTop, ∀ u ∈ capSide (J n), ∀ u' ∈ capSide (J n), dist (G n u) (G n u') < δ →
      ∃ p : Path u u', ∀ t, p t ∈ capSide (J n) ∧ dist (G n (p t)) (G n u) < ε := by
  by_contra hcon
  push Not at hcon
  let Y : ℕ → Type := fun n => {y : Cap (J n) × Cap (J n) // y.1 ∈ capSide (J n) ∧ y.2 ∈ capSide (J n)}
  have hY : ∀ n, Nonempty (Y n) := fun n =>
    let ⟨v, hv⟩ := side_nonempty (hJ n); ⟨⟨(v, v), hv, hv⟩⟩
  let Q : ℕ → ∀ n, Y n → Prop := fun k n y => dist (G n y.1.1) (G n y.1.2) < 1 / ((k:ℝ) + 1) ∧
    ¬ JoinedIn (W (J n) (G n) (G n y.1.1) ε) y.1.1 y.1.2
  have hfreq : ∀ k, ∃ᶠ n in atTop, ∃ y, Q k n y := by
    intro k
    refine (hcon (1 / ((k:ℝ) + 1)) (by positivity)).mono fun n hn => ?_
    obtain ⟨u, hu, u', hu', h1, h2⟩ := hn
    refine ⟨⟨(u, u'), hu, hu'⟩, h1, fun h => ?_⟩
    obtain ⟨t, ht⟩ := h2 h.somePath
    exact absurd (h.somePath_mem t).2 (not_lt.2 (ht (h.somePath_mem t).1))
  have hanti : ∀ k n y, Q (k+1) n y → Q k n y := fun k n y h =>
    ⟨h.1.trans_le (by push_cast; gcongr; linarith), h.2⟩
  obtain ⟨φ, hφ, h1⟩ := extraction_forall_of_frequently hfreq
  let U := Ultrafilter.of (map φ atTop)
  have hU : (U : Filter ℕ) ≤ map φ atTop := Ultrafilter.of_le _
  have hle : ∀ {k k'}, k ≤ k' → ∀ n y, Q k' n y → Q k n y := by
    intro k k' hk n y
    induction k', hk using Nat.le_induction with
    | base => exact id
    | succ k' _ ih => exact fun h => ih (hanti _ _ _ h)
  obtain ⟨y, hy⟩ := diag (Y := Y) (hU.trans hφ.tendsto_atTop) hanti fun k => hU (by
    rw [mem_map]
    filter_upwards [eventually_ge_atTop k] with m hm
    obtain ⟨y, hy⟩ := h1 m
    exact ⟨y, hle hm _ _ hy⟩)
  obtain ⟨c, E, l, S⟩ := exists_setup hL hJ hG (hU.trans hφ.tendsto_atTop)
  obtain ⟨z, -, hz⟩ := (isCompact_closedBall (0:ℂ) 1).ultrafilter_le_nhds (U.map fun n => G n (y n).1.1) (by
    simp only [le_principal_iff, Ultrafilter.mem_coe, Ultrafilter.mem_map]
    exact Eventually.of_forall fun n => (hG.1 n).2 (y n).2.1)
  have hz : Tendsto (fun n => G n (y n).1.1) U (𝓝 z) := hz
  have hd : Tendsto (fun n => dist (G n (y n).1.2) (G n (y n).1.1)) U (𝓝 0) := by
    rw [Metric.tendsto_nhds]
    intro r hr
    obtain ⟨k, hk⟩ := exists_nat_one_div_lt hr
    filter_upwards [hy k] with n hn
    rw [Real.dist_0_eq_abs, abs_of_nonneg dist_nonneg, dist_comm]; exact hn.1.trans hk
  have hz' : Tendsto (fun n => G n (y n).1.2) U (𝓝 z) := hz.congr_dist (by simpa only [dist_comm] using hd)
  have h2 := S.join_all K (fun n => (y n).2.1) (fun n => (y n).2.2) hz hz' (ε / 2) (half_pos hε)
  obtain ⟨n, h3, h4⟩ := (h2.and (hy 0)).exists
  refine h4.2 (h3.mono fun v hv => ⟨hv.1, ?_⟩)
  have h5 := h3.source_mem.2
  have h6 := hv.2
  rw [dist_comm] at h5
  exact (dist_triangle _ _ _).trans_lt (by linarith)

/-- **S2 (pp. 78, 80, 81, (5.2), (5.3))**, without hypotheses. -/
theorem LevelLifts_of : S48.LevelLifts := by
  intro Ω _ T ω L hL F 𝒦 K J hJ G hG
  exact ⟨fun ε hε => uniform_lifts hL K hJ hG hε, fun ε hε => dense_images hL K hJ hG hε⟩

end CriticalFK.P490
