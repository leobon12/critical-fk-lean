import CriticalFK.P2047Sound
import CriticalFK.P2143Table

/-! P2047: **a hint which fits exists.** Around every fraction a window has a mark; finitely many windows cover the piece. -/
noncomputable section
open Set MeasureTheory Filter Topology
open scoped ENNReal NNReal Classical
namespace CriticalFK.P2047
open I01 P1856

theorem place_some {K : List (Option (ℕ × Bool))} {k n : ℕ} {d} (h : K[k]? = some (some (n,d))) : ∃ r, P2138.placeIn K n r = some k := by
  have h1 : (some (n,d),k) ∈ K.zipIdx.filter fun a => a.1.map Prod.fst = some n :=
    List.mem_filter.2 ⟨List.mem_zipIdx_iff_getElem?.2 h, by simp⟩
  obtain ⟨r, hr⟩ := List.getElem?_of_mem h1
  exact ⟨r, by unfold P2138.placeIn; rw [hr]; rfl⟩

theorem late_exists (ν : ℕ) : ∃ N, Late ν N := by
  refine ⟨((P2138.kindsOf ν).zipIdx.filter fun a => a.1.map Prod.fst = some 6).length, fun r hr => ?_⟩
  by_contra h
  exact hr (by unfold P2138.placeIn; rw [List.getElem?_eq_none (not_lt.1 h)]; rfl)

section sample
variable {C : Case} {s : C.Ω × MosaicMarks}

/-- Balls of a mark are small. -/
def Tiny (n : ℕ) (q : Mark) : Prop := ∀ B ∈ q.balls, 0 < B.2.2 ∧ (4 * B.2.2 : ℝ) ≤ 1 / (n + 1)

/-- All parts between x and y have marks. -/
def Window (C : Case) (s : C.Ω × MosaicMarks) (n k : ℕ) (x y : ℝ) : Prop :=
  ∀ M t : ℕ, t < M → x < (((t : ℚ)/M : ℚ) : ℝ) → ((((t : ℚ)+1)/M : ℚ) : ℝ) < y → ∃ q, Marked (seen C s) M k t q ∧ Tiny n q

theorem ball_of {n : ℕ} (q : ST1.Sphere) : ∃ B : RationalBall, 0 < B.2.2 ∧ (4 * B.2.2 : ℝ) ≤ 1 / (n + 1) ∧
    Metric.ball q (1 / (n + 1) / 32 : ℝ) ⊆ Metric.closedBall (rationalCenter B) B.2.2 := by
  refine P2143.ball_exists (by positivity) fun x hx y hy => ?_
  have := dist_triangle_right x y q
  linarith [Metric.mem_ball.1 hx, Metric.mem_ball.1 hy]

theorem window_both (hM : Matched) {k κ : ℕ} (hk : kindAt (seen C s).1 k κ) (hκ : Long κ) {a : ℝ} (h : Both C s k a) (n : ℕ) :
    ∃ x y, x < a ∧ a < y ∧ Window C s n k x y := by
  obtain ⟨u, u', h1, h2, q, hq⟩ := h (1 / (n + 1) / 32) (by positivity)
  obtain ⟨B, b1, b2, b3⟩ := ball_of (n := n) q
  refine ⟨u, u', h1, h2, fun M t ht h3 h4 => ⟨(B,none), ?_, fun B' hB' => ?_⟩⟩
  · refine (hM C s k κ hk hκ _ _ B).2 (hq.mono fun j hj y hy => b3 (hj y (drawn_mono _ _ (floor_mono _ h3.le) (floor_mono _ ?_) hy)))
    exact_mod_cast min_le_min_right 1 (by exact_mod_cast h4.le : ((t : ℚ)+1)/M ≤ u')
  · obtain rfl : B' = B := by simpa [Mark.balls] using hB'
    exact ⟨b1, b2⟩

theorem window_jump (hM : Matched) {k : ℕ} (hk : kindAt (seen C s).1 k 1) (hL : Tendsto (fun j => count (C.scene j s) k) atTop atTop)
    {a : ℝ} {e : ℕ} {m : ℕ → ℕ} (he : Late (seen C s).1 e) (J : Jump C s k e a m) (n : ℕ) :
    ∃ x y, x < a ∧ a < y ∧ Window C s n k x y := by
  obtain ⟨u₀, h1, q, hq⟩ := J.left (1 / (n + 1) / 32) (by positivity)
  obtain ⟨u₁, h2, q', hq'⟩ := J.right (1 / (n + 1) / 32) (by positivity)
  obtain ⟨B, b1, b2, b3⟩ := ball_of (n := n) q
  obtain ⟨B', c1, c2, c3⟩ := ball_of (n := n) q'
  obtain ⟨r, hr⟩ := place_some hk.choose_spec
  have T := J.time r hr
  have hL' : Tendsto (fun j => (count (C.scene j s) k : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop.comp hL
  refine ⟨u₀, u₁, h1, h2, fun M t ht h3 h4 => ⟨(B,some ((u₀,u₁),e,B')), ⟨he, r, hr, by exact_mod_cast h3, by exact_mod_cast h4, ?_, ?_, ?_⟩, fun B₁ hB' => ?_⟩⟩
  · obtain ⟨u, d1, d2⟩ := exists_rat_btwn h1
    exact ⟨u, by exact_mod_cast d1, fun h => lt_asymm d2 ((T u).1 h)⟩
  · obtain ⟨u, d1, d2⟩ := exists_rat_btwn h2
    exact ⟨u, by exact_mod_cast d2, (T u).2 d1⟩
  · intro u u' d1 d2 d3
    refine ⟨fun h => ?_, fun h => ?_⟩
    · have h5 : (u : ℝ) < a := lt_of_lt_of_le (by exact_mod_cast d2) (not_lt.1 fun h' => h ((T u').2 h'))
      refine (hM C s k 1 hk (.inl rfl) _ _ B).2 ?_
      filter_upwards [hq, J.near.eventually_const_lt h5, hL'.eventually_gt_atTop 0] with j e1 e2 e3 y hy
      refine b3 (e1 y (drawn_mono _ _ le_rfl ?_ hy))
      rw [lt_div_iff₀ e3] at e2
      refine Nat.floor_le_of_le (le_trans ?_ e2.le)
      push_cast; gcongr; exact min_le_left _ _
    · have h5 : a < u' := ((T u).1 h).trans (by exact_mod_cast d2)
      refine (hM C s k 1 hk (.inl rfl) _ _ B').2 ?_
      have h6 : Tendsto (fun j => ((m j : ℝ) + 1) / count (C.scene j s) k) atTop (𝓝 a) := by
        have := J.near.add ((tendsto_const_nhds (x := (1:ℝ))).div_atTop hL')
        rw [add_zero] at this
        exact this.congr fun j => (add_div _ _ _).symm
      filter_upwards [hq', h6.eventually_lt_const h5, hL'.eventually_gt_atTop 0] with j e1 e2 e3 y hy
      refine c3 (e1 y (drawn_mono _ _ ?_ le_rfl hy))
      rw [div_lt_iff₀ e3] at e2
      exact Nat.le_floor (by push_cast; exact e2.le)
  · simp only [Mark.balls, Option.map_some, Option.toList_some, List.mem_cons, List.not_mem_nil, or_false] at hB'
    rcases hB' with rfl | rfl
    · exact ⟨b1, b2⟩
    · exact ⟨c1, c2⟩

/-- **A hint which fits.** -/
theorem hint_exists (hM : Matched) (hS : ∀ k, kindAt (seen C s).1 k 1 → SweepAt C s k)
    (hR : ∀ k κ, kindAt (seen C s).1 k κ → Long κ → κ ≠ 1 → ∀ a ∈ Icc (0:ℝ) 1, Both C s k a) (n : ℕ) : ∃ h, Fits n h (seen C s) := by
  set K := P2138.kindsOf (seen C s).1 with hK
  have one : ∀ a ∈ Icc (0:ℝ) 1, ∀ k, (∃ κ, kindAt (seen C s).1 k κ ∧ Long κ) → ∃ x y, x < a ∧ a < y ∧ Window C s n k x y := by
    rintro a ha k ⟨κ, h1, h2⟩
    by_cases h3 : κ = 1
    · subst h3
      obtain ⟨hL, hc, -⟩ := hS k h1
      rcases hc a ha with h4 | ⟨e, m, h4, h5⟩
      · exact window_both hM h1 h2 h4 n
      · exact window_jump hM h1 hL h4 h5 n
    · exact window_both hM h1 h2 (hR k κ h1 h2 h3 a ha) n
  -- one radius for all pieces
  have all : ∀ a ∈ Icc (0:ℝ) 1, ∃ δ > 0, ∀ k < K.length, (∃ κ, kindAt (seen C s).1 k κ ∧ Long κ) → Window C s n k (a - δ) (a + δ) := by
    intro a ha
    have h1 : ∀ᶠ δ in 𝓝[>] (0:ℝ), ∀ k ∈ Finset.range K.length, (∃ κ, kindAt (seen C s).1 k κ ∧ Long κ) → Window C s n k (a - δ) (a + δ) := by
      refine (Filter.eventually_all_finset _).2 fun k _ => ?_
      by_cases h : ∃ κ, kindAt (seen C s).1 k κ ∧ Long κ
      · obtain ⟨x, y, h2, h3, h4⟩ := one a ha k h
        filter_upwards [Ioo_mem_nhdsGT (show (0:ℝ) < min (a - x) (y - a) from lt_min (by linarith) (by linarith))] with δ hδ _ M t ht h5 h6
        obtain ⟨h7, h8⟩ := lt_min_iff.1 hδ.2
        exact h4 M t ht (by linarith) (by linarith)
      · exact .of_forall fun δ h' => absurd h' h
    obtain ⟨δ, h2, h3⟩ := (h1.and self_mem_nhdsWithin).exists
    exact ⟨δ, h3, fun k hk => h2 k (Finset.mem_range.2 hk)⟩
  choose! δ hδ hall using all
  obtain ⟨η, hη, hleb⟩ := lebesgue_number_lemma_of_metric (s := Icc (0:ℝ) 1) (c := fun a : Icc (0:ℝ) 1 => Metric.ball (a:ℝ) (δ a)) isCompact_Icc
    (fun _ => Metric.isOpen_ball) fun a ha => mem_iUnion.2 ⟨⟨a, ha⟩, Metric.mem_ball_self (hδ a ha)⟩
  obtain ⟨M, hM1⟩ := exists_nat_gt (1 / η)
  have hM0 : 0 < M := by
    rcases Nat.eq_zero_or_pos M with rfl | h
    · rw [Nat.cast_zero] at hM1; exact absurd hM1 (not_lt.2 (by positivity))
    · exact h
  have hM2 : (1:ℝ) / M < η := by
    rw [div_lt_iff₀ hη] at hM1
    rw [div_lt_iff₀ (by exact_mod_cast hM0)]; linarith
  have marks : ∀ k t, k < K.length → t < M → (∃ κ, kindAt (seen C s).1 k κ ∧ Long κ) → ∃ q, Marked (seen C s) M k t q ∧ Tiny n q := by
    intro k t hk ht h
    have hMr : (0:ℝ) < M := by exact_mod_cast hM0
    have h0 : ((t:ℝ) / M) ∈ Icc (0:ℝ) 1 := ⟨by positivity, by rw [div_le_one hMr]; exact_mod_cast ht.le⟩
    obtain ⟨⟨a, ha⟩, hb⟩ := hleb _ h0
    have h1 := Metric.mem_ball.1 (hb (Metric.mem_ball_self hη))
    have h2 : ((t:ℝ) + 1) / M ∈ Metric.ball ((t:ℝ) / M) η := by
      rw [Metric.mem_ball, Real.dist_eq, ← sub_div, add_sub_cancel_left, abs_of_pos (by positivity)]; exact hM2
    have h2 := Metric.mem_ball.1 (hb h2)
    rw [Real.dist_eq, abs_lt] at h1 h2
    dsimp only at h1 h2
    refine hall a ha k hk h M t ht ?_ ?_
    · push_cast; linarith
    · push_cast; linarith
  choose! mark hmark using marks
  obtain ⟨N, hN⟩ := late_exists (seen C s).1
  let ok : ℕ → Prop := fun k => ∃ κ, kindAt (seen C s).1 k κ ∧ Long κ
  let H : Hint := (N,M,((List.range K.length).filter fun k => ok k).flatMap fun k => (List.range M).map fun t => ((k,t),mark k t))
  have mem : ∀ a, a ∈ H.2.2 → a.1.1 < K.length ∧ a.1.2 < M ∧ ok a.1.1 ∧ a.2 = mark a.1.1 a.1.2 := by
    intro a ha
    obtain ⟨k, h1, h2⟩ := List.mem_flatMap.1 ha
    obtain ⟨t, h3, rfl⟩ := List.mem_map.1 h2
    obtain ⟨h4, h5⟩ := List.mem_filter.1 h1
    exact ⟨List.mem_range.1 h4, List.mem_range.1 h3, by simpa using h5, rfl⟩
  refine ⟨H, hM0, hN, fun k κ d hk hκ t ht => ⟨mark k t, ?_⟩, fun a ha => ?_, fun a ha => ?_⟩
  · refine List.mem_flatMap.2 ⟨k, List.mem_filter.2 ⟨List.mem_range.2 (List.getElem?_eq_some_iff.1 hk).1, ?_⟩, List.mem_map.2 ⟨t, List.mem_range.2 ht, rfl⟩⟩
    exact decide_eq_true ⟨κ, ⟨d, hk⟩, hκ⟩
  · obtain ⟨-, h2, ⟨κ, ⟨d, h3⟩, h4⟩, -⟩ := mem a ha
    exact ⟨h2, κ, d, h3, h4⟩
  · obtain ⟨h1, h2, h3, h4⟩ := mem a ha
    rw [h4]
    exact hmark a.1.1 a.1.2 h1 h2 h3

end sample
end CriticalFK.P2047
