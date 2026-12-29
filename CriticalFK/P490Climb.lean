import CriticalFK.P490Setup

/-! P490: joining frontier vertices with the same label, inside small sets of capSide. -/
noncomputable section
open Set Filter Topology MeasureTheory
open scoped ENNReal NNReal Classical
namespace CriticalFK.P490
open S48 S08 S09 F14

variable {Ω : Type} [MeasurableSpace Ω]
variable {T : TreeSpace Ω} {ω : Ω} {L : LevelData} {F : ChildFrames L}
  {J : ∀ n, I01.JoinedDisk (L.x n).1.1 (L.x n).1.2} {G : ∀ n, Cap (J n) → ℂ} {U : Ultrafilter ℕ}
  {c : ℕ → ℕ → SideLengths} {E : ∀ n, ℕ → Piece (L.x n).1} {l : ℕ → ℝ≥0 ≃o ℝ≥0}

/-- Two sequences of vertices are joined in sets of `capSide` whose images shrink to `z`. -/
def Near (J : ∀ n, I01.JoinedDisk (L.x n).1.1 (L.x n).1.2) (G : ∀ n, Cap (J n) → ℂ) (U : Ultrafilter ℕ) (z : ℂ)
    (x y : ∀ n, Cap (J n)) : Prop := ∀ r > 0, ∀ᶠ n in U, JoinedIn (W (J n) (G n) z r) (x n) (y n)

theorem Near.symm {z : ℂ} {x y : ∀ n, Cap (J n)} (h : Near J G U z x y) : Near J G U z y x :=
  fun r hr => (h r hr).mono fun _ hn => hn.symm

theorem Near.trans {z : ℂ} {x y w : ∀ n, Cap (J n)} (h : Near J G U z x y) (h' : Near J G U z y w) : Near J G U z x w :=
  fun r hr => by filter_upwards [h r hr, h' r hr] with n h1 h2 using h1.trans h2

theorem Near.congr {z : ℂ} {x y y' : ∀ n, Cap (J n)} (h : Near J G U z x y) (h' : ∀ᶠ n in U, y n = y' n) : Near J G U z x y' :=
  fun r hr => by filter_upwards [h r hr, h'] with n h1 h2; rwa [← h2]

theorem Near.lim {z : ℂ} {x y : ∀ n, Cap (J n)} (h : Near J G U z x y) :
    Tendsto (fun n => G n (x n)) U (𝓝 z) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  exact (h ε hε).mono fun n hn => hn.source_mem.2

namespace Setup
variable (S : Setup T ω L F J G U c E l)
include S

theorem side_join {i m m' : ℕ → ℕ} {a : Side} {z : ℂ} (hm' : Ok L c U i a m') (hle : ∀ᶠ n in U, m n ≤ m' n)
    (h : ∀ k : ℕ → ℕ, (∀ᶠ n in U, m n ≤ k n ∧ k n ≤ m' n) → Tendsto (fun n => G n (vx L J c E i a k n)) U (𝓝 z)) :
    Near J G U z (vx L J c E i a m) (vx L J c E i a m') := by
  intro r hr
  have h1 := worst (U := U) (Q := fun n k => m n ≤ k ∧ k ≤ m' n)
    (R := fun n k => dist (G n (fr (J n) (L.word n) (c n) (E n) (i n) ⟨a, k⟩)) z < r / 2)
    fun k hk => (Metric.tendsto_nhds.1 (h k hk)) _ (half_pos hr)
  filter_upwards [h1, hm', hle, S.free_small (show 0 < r / 4 by linarith)] with n h2 h3 h4 h5
  have := side_walk (S.ex n) (S.track n) h5 h3.1 h4 h3.2 (fun k h6 h7 => h2 k ⟨h6, h7⟩) (by linarith : 0 < r / 4)
  rwa [show r / 2 + 2 * (r / 4) = r by ring] at this

theorem tips_join {i j : ℕ → ℕ} {z : ℂ} (hij : ∀ᶠ n in U, i n ≤ j n) (hj : ∀ᶠ n in U, j n ≤ (L.word n).length)
    (h : ∀ k : ℕ → ℕ, (∀ᶠ n in U, i n ≤ k n ∧ k n ≤ j n) → ∀ a,
      Tendsto (fun n => G n (vx L J c E k a (fun n => (c n (k n)).get a) n)) U (𝓝 z)) (a a' : Side) :
    Near J G U z (vx L J c E i a fun n => (c n (i n)).get a) (vx L J c E j a' fun n => (c n (j n)).get a') := by
  intro r hr
  have h1 : ∀ a, ∀ᶠ n in U, ∀ k, i n ≤ k ∧ k ≤ j n →
      dist (G n (fr (J n) (L.word n) (c n) (E n) k ⟨a, (c n k).get a⟩)) z < r / 2 := fun a =>
    worst (U := U) (Q := fun n k => i n ≤ k ∧ k ≤ j n) fun k hk => (Metric.tendsto_nhds.1 (h k hk a)) _ (half_pos hr)
  filter_upwards [h1 .left, h1 .right, hij, hj, S.free_small (show 0 < r / 4 by linarith)] with n h2 h2' h3 h4 h5
  have := tips_walk (S.ex n) (S.track n) h5 h3 h4 (z := z) (r := r / 2) (fun k h6 h7 a => by
    cases a; exacts [h2 k ⟨h6, h7⟩, h2' k ⟨h6, h7⟩]) (by linarith : 0 < r / 4) a a'
  rwa [show r / 2 + 2 * (r / 4) = r by ring] at this

/-- Two heights of one state with the same limit. -/
theorem vertical {i m m' : ℕ → ℕ} {a : Side} {t : ℝ≥0} {p : Bool} {h : ℝ} (hi : Mid L (T.path ω) U l i t p)
    (hm : Ok L c U i a m) (hm' : Ok L c U i a m') (hh : Tendsto (fun n => (m n : ℝ) / L.size n) U (𝓝 h))
    (hh' : Tendsto (fun n => (m' n : ℝ) / L.size n) U (𝓝 h)) :
    Near J G U (Bstate (T.branch ω) (continuumSide a) t p h) (vx L J c E i a m) (vx L J c E i a m') := by
  have key : ∀ {m m' : ℕ → ℕ}, Ok L c U i a m' → Tendsto (fun n => (m n : ℝ) / L.size n) U (𝓝 h) →
      Tendsto (fun n => (m' n : ℝ) / L.size n) U (𝓝 h) → (∀ᶠ n in U, m n ≤ m' n) →
      Near J G U (Bstate (T.branch ω) (continuumSide a) t p h) (vx L J c E i a m) (vx L J c E i a m') := by
    intro m m' hm' hh hh' hle
    refine S.side_join hm' hle fun k hk => S.label_limit hi ?_ ?_
    · filter_upwards [hk, hm'] with n h1 h2 using ⟨h2.1, h1.2.trans h2.2⟩
    · refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hh hh' ?_ ?_ <;>
        filter_upwards [hk] with n hn <;> refine div_le_div_of_nonneg_right ?_ (by positivity)
      · exact_mod_cast hn.1
      · exact_mod_cast hn.2
  rcases U.em fun n => m n ≤ m' n with h1 | h1
  · exact key hm' hh hh' h1
  · exact (key hm hh' hh (h1.mono fun n hn => (not_le.1 hn).le)).symm

/-- The side of a state between two states whose contour stays above `h`. -/
theorem side_between {i j k : ℕ → ℕ} {a : Side} {t s : ℝ≥0} {p q : Bool} {h : ℝ} (hi : Mid L (T.path ω) U l i t p)
    (hj : Mid L (T.path ω) U l j s q) (hk : ∀ᶠ n in U, i n ≤ k n ∧ k n ≤ j n)
    (hc : ∀ r ∈ uIcc (stateCoordinate (T.path ω) (continuumSide a) t p) (stateCoordinate (T.path ω) (continuumSide a) s q),
      h ≤ S07.contourHeight (T.path ω) (continuumSide a) r) :
    ∃ h' ≥ h, Tendsto (fun n => ((c n (k n)).get a : ℝ) / L.size n) U (𝓝 h') := by
  obtain ⟨H, h1, h2⟩ := ENNReal.lt_iff_exists_nnreal_btwn.1 hj.1
  have hj' := mid_at hj (ENNReal.coe_lt_coe.1 h1)
  obtain ⟨w, q', h3, h4⟩ := P187.exists_at_le hj' (hk.mono fun n hn => hn.2)
  have h3' : Mid L (T.path ω) U l k w q' := ⟨(ENNReal.coe_lt_coe.2 h3.1).trans h2, h3.2⟩
  have hts : t < H := by
    refine lt_of_le_of_lt ?_ h3.1
    exact le_of_tendsto_of_tendsto hi.2.1 h3.2.1 (hk.mono fun n hn => P187.clock_mono hn.1)
  have h5 := P187.at_before (mid_at hi hts) h3 (hk.mono fun n hn => hn.1)
  refine ⟨_, ?_, S.mid_side h3' a⟩
  exact (hc _ (Icc_subset_uIcc ⟨P187.coordinate_le _ _ h5, P187.coordinate_le _ _ h4⟩)).trans_eq
    (P183.height_state S.label (continuumSide a) q' h3'.1 (mid_pos h3'))

/-- **Down and up**: two occurrences of one side whose contour stays above their height. -/
theorem same_side {i j m m' : ℕ → ℕ} {a : Side} {t s : ℝ≥0} {p q : Bool} {h : ℝ} (hi : Mid L (T.path ω) U l i t p)
    (hj : Mid L (T.path ω) U l j s q) (hm : Ok L c U i a m) (hm' : Ok L c U j a m')
    (hh : Tendsto (fun n => (m n : ℝ) / L.size n) U (𝓝 h)) (hh' : Tendsto (fun n => (m' n : ℝ) / L.size n) U (𝓝 h))
    (hc : ∀ r ∈ uIcc (stateCoordinate (T.path ω) (continuumSide a) t p) (stateCoordinate (T.path ω) (continuumSide a) s q),
      h ≤ S07.contourHeight (T.path ω) (continuumSide a) r) :
    Bstate (T.branch ω) (continuumSide a) t p h = Bstate (T.branch ω) (continuumSide a) s q h ∧
    Near J G U (Bstate (T.branch ω) (continuumSide a) t p h) (vx L J c E i a m) (vx L J c E j a m') := by
  wlog hij : ∀ᶠ n in U, i n ≤ j n generalizing i j m m' t s p q
  · have h1 := (U.em fun n => i n ≤ j n).resolve_left hij
    obtain ⟨h2, h3⟩ := this hj hi hm' hm hh' hh (by rwa [uIcc_comm]) (h1.mono fun n hn => (not_le.1 hn).le)
    exact ⟨h2.symm, h2 ▸ h3.symm⟩
  have hex : ∀ n, ∃ k, i n ≤ j n → (i n ≤ k ∧ k ≤ j n) ∧ ∀ k', i n ≤ k' → k' ≤ j n → (c n k).get a ≤ (c n k').get a := by
    intro n
    by_cases h1 : i n ≤ j n
    · obtain ⟨k, h2, h3⟩ := Finset.exists_min_image (Finset.Icc (i n) (j n)) (fun k => (c n k).get a) ⟨i n, by simpa using h1⟩
      rw [Finset.mem_Icc] at h2
      exact ⟨k, fun _ => ⟨h2, fun k' h4 h5 => h3 k' (Finset.mem_Icc.2 ⟨h4, h5⟩)⟩⟩
    · exact ⟨0, fun h2 => absurd h2 h1⟩
  choose k hk using hex
  obtain ⟨h', h1, h2⟩ := S.side_between (k := k) hi hj (hij.mono fun n hn => (hk n hn).1) hc
  let M : ℕ → ℕ := fun n => min (min (m n) (m' n)) ((c n (k n)).get a)
  have hM : Tendsto (fun n => (M n : ℝ) / L.size n) U (𝓝 h) := by
    have h3 := (hh.min hh').min h2
    rw [min_self, min_eq_left h1] at h3
    refine h3.congr fun n => ?_
    simp only [M, Nat.cast_min]
    rw [min_div_div_right (by positivity), min_div_div_right (by positivity)]
  have hMi : Ok L c U i a M := by
    filter_upwards [hm] with n hn using ⟨hn.1, ((min_le_left _ _).trans (min_le_left _ _)).trans hn.2⟩
  have hMj : Ok L c U j a M := by
    filter_upwards [hm'] with n hn using ⟨hn.1, ((min_le_left _ _).trans (min_le_right _ _)).trans hn.2⟩
  have h3 := S.vertical hi hm hMi hh hM
  have h4 := S.vertical hj hMj hm' hM hh'
  have h5 : ∀ᶠ n in U, vx L J c E i a M n = vx L J c E j a M n := by
    filter_upwards [hij, hm'] with n h6 h7
    exact fr_keep (S.ex n) (S.track n) h6 h7.1 fun k' h8 h9 => (min_le_right _ _).trans ((hk n h6).2 k' h8 h9)
  have h6 : Bstate (T.branch ω) (continuumSide a) t p h = Bstate (T.branch ω) (continuumSide a) s q h :=
    tendsto_nhds_unique ((h3.symm.lim).congr' (h5.mono fun n hn => by rw [hn])) h4.lim
  exact ⟨h6, (h3.congr h5).trans (h6 ▸ h4)⟩

theorem mid_zero : Mid L (T.path ω) U l (fun _ => 0) 0 true := by
  have h : ∀ n, P187.clock (l n) (L.size n) 0 = 0 := fun n => by
    simp only [P187.clock, P187.tm, Nat.cast_zero, zero_mul]; exact (l n).symm.map_bot
  have h0 : 0 < (T.path ω).1 := S.label.1.1
  exact ⟨by simpa using h0, by simp [h], Or.inl ⟨rfl, by simp [h]⟩⟩

omit S in
theorem ok_zero {i : ℕ → ℕ} {a : Side} (h : ∀ᶠ n in U, i n ≤ (L.word n).length) : Ok L c U i a (fun _ => 0) :=
  h.mono fun _ hn => ⟨hn, Nat.zero_le _⟩

theorem target_label (a : Side) : Bstate (T.branch ω) (continuumSide a) 0 true 0 = (T.branch ω).parent.chart (T.branch ω).parent.target := by
  have h0 := P183.coordinate_mem S.label (continuumSide a) true (by simpa using S.label.1.1 : ((0 : ℝ≥0) : ℝ≥0∞) < _)
  unfold Bstate
  rw [← P187.transmit S.label _ (le_refl (0:ℝ)) (zero_le_one.trans h0.1) h0.2.le le_rfl
    fun r hr => P183.height_nonneg S.label.1 _ hr.1, ← P183.point_zero S.label (continuumSide a)]
  exact (P183.point_eq_B S.label _ ⟨le_rfl, le_rfl, zero_le_one.trans (h0.1.trans h0.2.le), P183.height_zero _ _,
    fun s hs => P183.height_nonneg S.label.1 _ hs.1⟩).symm

/-- The vertex at the target. -/
theorem zero_join (a : Side) : Near J G U ((T.branch ω).parent.chart (T.branch ω).parent.target)
    (vx L J c E (fun _ => 0) a fun _ => 0) (vx L J c E (fun _ => 0) .left fun _ => 0) := by
  have key : ∀ a, Tendsto (fun n => G n (vx L J c E (fun _ => 0) a (fun _ => 0) n)) U
      (𝓝 ((T.branch ω).parent.chart (T.branch ω).parent.target)) := fun a => by
    rw [← S.target_label a]
    exact S.label_limit S.mid_zero (ok_zero (by simp)) (by simp)
  intro r hr
  filter_upwards [(Metric.tendsto_nhds.1 (key .left)) _ (half_pos hr), S.free_small (show 0 < r / 4 by linarith)] with n h1 h2
  have := bottom_step (S.ex n) (S.track n) h2 (Nat.zero_le _) h1
  rw [show r / 2 + 2 * (r / 4) = r by ring] at this
  cases a
  · exact JoinedIn.refl this.source_mem
  · exact this.symm

/-- Vertices of height zero, or late ones, are joined to the target. -/
theorem to_target {i m : ℕ → ℕ} {a : Side} (hm : Ok L c U i a m)
    (h : Late L (T.path ω) U i ∨ ((∃ t p, Mid L (T.path ω) U l i t p) ∧ Tendsto (fun n => (m n : ℝ) / L.size n) U (𝓝 0))) :
    Near J G U ((T.branch ω).parent.chart (T.branch ω).parent.target) (vx L J c E i a m)
      (vx L J c E (fun _ => 0) .left fun _ => 0) := by
  refine Near.trans ?_ (S.zero_join a)
  rcases h with h | ⟨⟨t, p, h⟩, h'⟩
  · refine Near.congr (y := vx L J c E i a fun _ => 0) (Near.symm (S.side_join hm (by simp) fun k hk => S.late_limit h ?_)) ?_
    · filter_upwards [hk, hm] with n h1 h2 using ⟨h2.1, h1.2.trans h2.2⟩
    · filter_upwards [hm] with n hn
      exact (fr_keep (S.ex n) (S.track n) (Nat.zero_le _) hn.1 fun k _ _ => Nat.zero_le _).symm
  · obtain ⟨h1, h2⟩ := S.same_side (j := fun _ => 0) (m' := fun _ => 0) h S.mid_zero hm (ok_zero (by simp)) h' (by simp)
      (fun r hr => P183.height_nonneg S.label.1 _ (by
        have h3 := (P183.coordinate_mem S.label (continuumSide a) p h.1).1
        have h4 := (P183.coordinate_mem S.label (continuumSide a) true S.mid_zero.1).1
        have := hr.1
        rcases inf_le_iff.1 this with h5 | h5
        · exact zero_le_one.trans (h3.trans h5)
        · exact zero_le_one.trans (h4.trans h5)))
    rwa [h1, S.target_label a] at h2

end Setup
end CriticalFK.P490
