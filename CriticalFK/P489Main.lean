import CriticalFK.P489Small
import CriticalFK.P489Late

/-! P489: **the comparison maps of a level** (S1, pages 75 to 80). -/
noncomputable section
open MeasureTheory Set Filter Topology Function
open scoped ENNReal NNReal Classical
namespace CriticalFK.P489
open S03 S08 S09 S48 P187 F14 R I01

variable {Ω : Type} [MeasurableSpace Ω] {T : TreeSpace Ω} {ω : Ω} {L : LevelData} {F : ChildFrames L} {V : Vals T ω L}
  {J : ∀ n, JoinedDisk (L.x n).1.1 (L.x n).1.2} {G : ∀ n, Cap (J n) → ℂ}

/-- The maps follow the closure maps on the pieces of the jumps. -/
theorem child_agree (hL : Level T ω L) {𝒦 : ℕ → Set (Set ℂ)} (hK : KidsNear T ω L F 𝒦) (hg : V.g = gv T ω L F)
    (hG : ∀ n, Painted T ω L F V n (J n) (level_pos hL n) (G n)) : ChildAgree T ω L J F G := by
  intro j hj ε hε
  filter_upwards [err_ev hL hK hε, (num_lim hL hK).eventually_gt_atTop j] with n h1 h2 P h hp
  have hu : Used T ω L F n j := ⟨h2, hj⟩
  refine ⟨fun t t' hs p => ((hG n).same j hu P h hp t t' hs p).trans h1, fun a => ?_⟩
  have h3 := (hG n).orig (P.dart a)
  rw [(V.fill n).piece _ _ a h, hg, gv_used hu h hp] at h3
  exact h3.trans h1

/-- Every flag is short or belongs to the piece of a jump. -/
theorem flags_short (hL : Level T ω L) (hC : Consistent T ω L) {𝒦 : ℕ → Set (Set ℂ)} (hK : KidsNear T ω L F 𝒦)
    (hg : V.g = gv T ω L F) (hJ : ∀ n, (J n).Exact) (hG : ∀ n, Painted T ω L F V n (J n) (level_pos hL n) (G n)) :
    ∀ ε > 0, ∀ᶠ n in atTop, ∀ t', (∀ p q, spot (J n) t' p ∈ capSide (J n) → spot (J n) t' q ∈ capSide (J n) →
      dist (G n (spot (J n) t' p)) (G n (spot (J n) t' q)) < ε) ∨
    ∃ j, (T.piece ω j).isSome ∧ ∃ P, ∃ h : (L.pieces n)[L.step j n]? = some P,
      ∃ hp : 0 < P.filling.1, ∃ t, SameFlag (J n) P (F n _ P h hp).cap t t' := by
  intro ε hε
  filter_upwards [rim_small hL hC hK hG (half_pos hε), loose_small hL hC hK hg hJ hG (half_pos hε)] with n h1 h2 t'
  rcases e : (J n).darts (.inl t') with (d | d) | ⟨i, b⟩
  · by_cases hu : Loose T ω L F n d
    · left; intro p q _ _
      have h3 := h2 t' d e hu p
      have h4 := h2 t' d e hu q
      exact (dist_triangle_right _ _ _).trans_lt (by linarith)
    · right
      unfold Loose at hu
      push Not at hu
      obtain ⟨j, P, hj, hP, a, rfl⟩ := hu
      have hp := used_pos hj hP
      have hc := (((V.fill n).emb _ _ hP).cross a).1 (dart_crossed (hJ n) e)
      obtain ⟨t, ht⟩ := P490.darts_inl hc (F n _ P hP hp).exact
      exact ⟨j, hj.2, P, hP, hp, t, a, ht, e⟩
  · exact Fin.elim0 d
  · left; intro p q hp hq
    have h3 := h1 i b t' e p (side_bary (hJ n) e hp)
    have h4 := h1 i b t' e q (side_bary (hJ n) e hq)
    exact (dist_triangle_right _ _ _).trans_lt (by linarith)

/-- The pieces of the late jumps and all other pieces have small images. -/
theorem pieces_small (hL : Level T ω L) (hC : Consistent T ω L) {𝒦 : ℕ → Set (Set ℂ)} (hK : KidsNear T ω L F 𝒦)
    (hg : V.g = gv T ω L F) (hJ : ∀ n, (J n).Exact) (hG : ∀ n, Painted T ω L F V n (J n) (level_pos hL n) (G n)) :
    ∀ ε > 0, ∃ N, ∀ᶠ n in atTop, ∀ i P, (L.pieces n)[i]? = some P →
      (∀ j < N, (T.piece ω j).isSome → L.step j n ≠ i) →
      ∀ a a', ∀ u ∈ dartCell (J n) (P.dart a), ∀ u' ∈ dartCell (J n) (P.dart a'), dist (G n u) (G n u') < ε := by
  intro ε hε
  have h := hL.2.2.2.1
  have hfin := h.2.2.2.2.2.2.2.2.2.2.2.2.1 (ε / 3) (by positivity)
  obtain ⟨N, hN⟩ := hfin.bddAbove
  refine ⟨N + 1, ?_⟩
  filter_upwards [err_ev hL hK (show 0 < ε / 3 by positivity), loose_small hL hC hK hg hJ hG (show 0 < ε / 3 by positivity)]
    with n h1 h2 i P hP hi
  by_cases hu : ∃ j, Used T ω L F n j ∧ L.step j n = i
  · obtain ⟨j, hj, rfl⟩ := hu
    have hp := used_pos hj hP
    have hd : Metric.diam (T.map ω j '' Metric.closedBall 0 1) < ε / 3 := by
      by_contra hlt
      have h3 : j ≤ N := hN ⟨hj.2, not_lt.1 hlt⟩
      exact hi j (Nat.lt_succ_of_le h3) hj.2 rfl
    have key : ∀ a, ∀ u ∈ dartCell (J n) (P.dart a), ∃ w ∈ T.map ω j '' Metric.closedBall 0 1, dist (G n u) w < ε / 3 := by
      intro a u hu
      rcases mem_cell hu with ⟨t', p, h3, rfl⟩ | rfl
      · have hc := (((V.fill n).emb _ _ hP).cross a).1 (dart_crossed (hJ n) h3)
        obtain ⟨t, ht⟩ := P490.darts_inl hc (F n _ P hP hp).exact
        have h4 := (hG n).same j hj P hP hp t t' ⟨a, ht, h3⟩ (samePoint t t' p)
        rw [same_same] at h4
        refine ⟨_, ph_image j _ ?_, h4.trans h1⟩
        exact P490.spot_side (F n _ P hP hp).exact ht _
      · have h4 := (hG n).orig (P.dart a)
        rw [(V.fill n).piece _ _ a hP, hg, gv_used hj hP hp] at h4
        exact ⟨_, ph_image j _ (origin_side (F n _ P hP hp).exact a), h4.trans h1⟩
    intro a a' u hu u' hu'
    obtain ⟨w, hw, h3⟩ := key a u hu
    obtain ⟨w', hw', h4⟩ := key a' u' hu'
    have h5 := (Metric.dist_le_diam_of_mem (image_bounded hL hj.2) hw hw').trans_lt hd
    have h6 := dist_triangle4 (G n u) w w' (G n u')
    rw [dist_comm] at h4
    linarith
  · have hi' : ∀ j, Used T ω L F n j → L.step j n ≠ i := fun j h1 h2 => hu ⟨j, h1, h2⟩
    have key : ∀ a, ∀ u ∈ dartCell (J n) (P.dart a), dist (G n u) (pt T ω L n i) < ε / 3 := by
      intro a u hu
      rw [← pt_of (V := V) hg hP hi' a]
      rcases mem_cell hu with ⟨t', p, h3, rfl⟩ | rfl
      · refine h2 t' _ h3 (fun j Q hj hQ b hb => ?_) p
        exact hi' j hj ((V.fill n).disj _ _ _ _ _ _ hQ hP hb)
      · exact ((hG n).orig _).trans h1
    intro a a' u hu u' hu'
    exact (dist_triangle_right _ _ (pt T ω L n i)).trans_lt (by linarith [key a u hu, key a' u' hu'])

theorem LevelMap_of : CriticalFK.S48.LevelMap := by
  intro Ω _ T ω L hL hC F 𝒦 hK J hJ
  obtain ⟨V, -, hg, hf⟩ := exists_vals hL F hK
  choose G hG using fun n => exists_painted hL V hg hf (hJ n)
  have h0 : Tendsto (err T ω L F) atTop (𝓝 0) := err_lim hL hK
  refine ⟨G, fun n => ⟨(hG n).cont.continuousOn, fun x _ => (hG n).ball x⟩, ?_, child_agree hL hK hg hG,
    flags_short hL hC hK hg hJ hG, ?_, ?_, pieces_small hL hC hK hg hJ hG⟩
  · intro ε hε
    filter_upwards [rim_small hL hC hK hG hε] with n h1 i b t ht p hp
    obtain ⟨hi, ht⟩ := ringFlag_iff.1 ht
    exact h1 ⟨i, hi⟩ b t ht p (side_bary (hJ n) ht hp)
  · intro r hr i o a z h ha
    refine (follow (V := V) hL hC hr a h ha).congr_dist ?_
    refine squeeze_zero (fun _ => dist_nonneg) (fun n => ?_) (h0.comp hr.tendsto_atTop)
    rw [dist_comm]; exact ((hG (r n)).orig (a n)).le
  · intro ε hε
    obtain ⟨H, h1, h2⟩ := ends (V := V) hL (half_pos hε)
    refine ⟨H, h1, ?_⟩
    filter_upwards [h2, h0.eventually (gt_mem_nhds (half_pos hε))] with n h3 h4 i o a h5 h6
    have h7 := h3 i o a h5 h6
    have h8 := (hG n).orig a
    exact (dist_triangle _ _ _).trans_lt (by linarith)

end CriticalFK.P489
