import CriticalFK.P490Contour
import CriticalFK.P490Frame
import CriticalFK.P91Circle
import CriticalFK.S48StatementsLevel

/-! P490: two sequences of points of the closed sides with the same limit are joined near the limit. -/
noncomputable section
open Set Filter Topology MeasureTheory Metric
open scoped ENNReal NNReal Classical
namespace CriticalFK.P490
open S48 S08 S09 F14

variable {Ω : Type} [MeasurableSpace Ω]
variable {T : TreeSpace Ω} {ω : Ω} {L : LevelData} {F : ChildFrames L} {𝒦 : ℕ → Set (Set ℂ)}
  {J : ∀ n, I01.JoinedDisk (L.x n).1.1 (L.x n).1.2} {G : ∀ n, Cap (J n) → ℂ} {U : Ultrafilter ℕ}
  {c : ℕ → ℕ → SideLengths} {E : ∀ n, ℕ → Piece (L.x n).1} {l : ℕ → ℝ≥0 ≃o ℝ≥0}

/-- A diagonal sequence. -/
theorem diag {Y : ℕ → Type*} [∀ n, Nonempty (Y n)] (hU : (U : Filter ℕ) ≤ atTop) {Q : ℕ → ∀ n, Y n → Prop}
    (hQ : ∀ k n y, Q (k+1) n y → Q k n y) (h : ∀ k, ∀ᶠ n in U, ∃ y, Q k n y) : ∃ y : ∀ n, Y n, ∀ k, ∀ᶠ n in U, Q k n (y n) := by
  have hanti : ∀ n y k k', k ≤ k' → Q k' n y → Q k n y := by
    intro n y k k' hk
    induction k', hk using Nat.le_induction with
    | base => exact id
    | succ k' _ ih => exact fun h => ih (hQ _ _ _ h)
  let g : ℕ → ℕ := fun n => Nat.findGreatest (fun k => ∃ y, Q k n y) n
  refine ⟨fun n => if h : ∃ y, Q (g n) n y then h.choose else Classical.arbitrary (Y n), fun k => ?_⟩
  filter_upwards [h k, hU (eventually_ge_atTop k)] with n h1 h2
  have h3 : ∃ y, Q (g n) n y := Nat.findGreatest_spec (P := fun k => ∃ y, Q k n y) h2 h1
  simp only [h3, dite_true]
  exact hanti _ _ _ _ (Nat.le_findGreatest h2 h1) h3.choose_spec

/-- The point `x` lies in the piece of the jump `j`, at the point `w` of the frame of the piece. -/
def ChildPt (L : LevelData) (F : ChildFrames L) (J : ∀ n, I01.JoinedDisk (L.x n).1.1 (L.x n).1.2) (j n : ℕ) (x : Cap (J n)) (w : ℂ) : Prop :=
  ∃ P, ∃ h : (L.pieces n)[L.step j n]? = some P, ∃ hp : 0 < P.filling.1, ∃ v, v ∈ capSide (F n _ P h hp).cap ∧
    Rel (J n) P (F n _ P h hp).cap v x ∧ plane ((F n _ P h hp).place v) = w

theorem ChildPt.mem {j n : ℕ} {x : Cap (J n)} {w : ℂ} (h : ChildPt L F J j n x w) : w ∈ closedBall (0:ℂ) 1 := by
  obtain ⟨P, h, hp, v, h1, -, rfl⟩ := h
  exact plane_mem ((frame_side _ v).2 h1)

theorem map_cont (S : StepData) (j : ℕ) : ContinuousOn (S.map j) (closedBall 0 1) := by
  rw [continuousOn_iff_continuous_domRestrict]
  refine (S.shut j).continuous.congr fun z => ?_
  change _ = S48.ext (S.shut j) z.val
  unfold S48.ext; rw [dite_eq_left z.2]

theorem same_invol {m n : ℕ+} (t : ST1.Flag m) (t' : ST1.Flag n) (p : ST1.Triangle) : samePoint t t' (samePoint t t' p) = p := by
  unfold samePoint
  split_ifs
  · rfl
  · exact swapCorners_involutive p

namespace Setup

/-- Joined to a frontier sequence. -/
def Fro (_ : Setup T ω L F J G U c E l) (z : ℂ) (x : ∀ n, Cap (J n)) : Prop :=
  ∃ i a m, Ok L c U i a m ∧ Near J G U z x (vx L J c E i a m)

variable (S : Setup T ω L F J G U c E l)

theorem to_fro {z : ℂ} {x : ∀ n, Cap (J n)} (h : ∀ ε > 0, ∀ᶠ n in U, ∃ i o v, Fr (J n) (L.word n) (c n) (E n) i o v ∧
    JoinedIn (W (J n) (G n) z ε) (x n) v) : S.Fro z x := by
  have : Nonempty (ℕ × Occurrence) := ⟨(0, ⟨.left, 0⟩)⟩
  obtain ⟨y, hy⟩ := diag (Y := fun _ => ℕ × Occurrence) S.ultra (Q := fun k n y => (y.1 ≤ (L.word n).length ∧ y.2.height ≤ (c n y.1).get y.2.side) ∧
      JoinedIn (W (J n) (G n) z (1 / ((k:ℝ) + 1))) (x n) (fr (J n) (L.word n) (c n) (E n) y.1 y.2))
    (fun k n y h1 => ⟨h1.1, h1.2.mono (W_mono (by push_cast; gcongr; linarith))⟩) (fun k => by
      filter_upwards [h (1 / ((k:ℝ) + 1)) (by positivity)] with n ⟨i, o, v, h1, h2⟩
      exact ⟨(i, o), ⟨h1.1, h1.2.1⟩, by rw [Front.fr_eq h1]; exact h2⟩)
  obtain ⟨a, ha⟩ : ∃ a, ∀ᶠ n in U, (y n).2.side = a := by
    rcases U.em fun n => (y n).2.side = .left with h1 | h1
    · exact ⟨_, h1⟩
    · exact ⟨.right, h1.mono fun n hn => by cases h2 : (y n).2.side <;> simp_all⟩
  refine ⟨fun n => (y n).1, a, fun n => (y n).2.height, ?_, fun r hr => ?_⟩
  · filter_upwards [hy 0, ha] with n h1 h2 using ⟨h1.1.1, h2 ▸ h1.1.2⟩
  · obtain ⟨k, hk⟩ := exists_nat_one_div_lt hr
    filter_upwards [hy k, ha] with n h1 h2
    have h3 : (⟨a, (y n).2.height⟩ : Occurrence) = (y n).2 := by rw [← h2]
    unfold vx; rw [h3]
    exact h1.2.mono (W_mono hk.le)

variable (K : KidsNear T ω L F 𝒦)
include S

theorem agree {j : ℕ} (hj : (T.piece ω j).isSome) {ε : ℝ} (hε : 0 < ε) : ∀ᶠ n in U, ∀ P (h : (L.pieces n)[L.step j n]? = some P) (hp : 0 < P.filling.1),
    ∀ v y, Rel (J n) P (F n _ P h hp).cap v y → dist (G n y) (T.map ω j (plane ((F n _ P h hp).place v))) < ε := by
  filter_upwards [S.ultra (S.map.2.2.1 j hj ε hε)] with n hn P h hp v y
  rintro ⟨t, t', p, h1, rfl, rfl⟩
  exact (hn P h hp).1 t t' h1 p

omit S in
theorem small {j : ℕ} {w₀ : ℂ} (hw₀ : w₀ ∈ closedBall (0:ℂ) 1) {ε : ℝ} (hε : 0 < ε) : ∃ δ > 0, ∀ u ∈ closedBall (0:ℂ) 1, dist u w₀ < δ →
    dist (T.map ω j u) (T.map ω j w₀) < ε :=
  Metric.continuousOn_iff.1 (map_cont (T.step ω) j) w₀ hw₀ ε hε

theorem child_lim {j : ℕ} (hj : (T.piece ω j).isSome) {x : ∀ n, Cap (J n)} {w : ℕ → ℂ} {w₀ : ℂ}
    (h : ∀ᶠ n in U, ChildPt L F J j n (x n) (w n)) (hw : Tendsto w U (𝓝 w₀)) (hw₀ : w₀ ∈ closedBall (0:ℂ) 1) :
    Tendsto (fun n => G n (x n)) U (𝓝 (T.map ω j w₀)) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨δ, hδ, h1⟩ := small (T := T) (ω := ω) (j := j) hw₀ (half_pos hε)
  filter_upwards [h, S.agree hj (half_pos hε), Metric.tendsto_nhds.1 hw δ hδ] with n h2 h3 h4
  have h5 := h1 _ h2.mem h4
  obtain ⟨P, h6, hp, v, h7, h8, h9⟩ := h2
  have := h3 P h6 hp v _ h8
  rw [h9] at this
  exact (dist_triangle _ _ _).trans_lt (by linarith)

include K

theorem rings {j : ℕ} (hj : (T.piece ω j).isSome) {δ : ℝ} (hδ : 0 < δ) : ∀ᶠ n in U, ∀ P (h : (L.pieces n)[L.step j n]? = some P) (hp : 0 < P.filling.1),
    RingNear δ (F n _ P h hp) := by
  obtain ⟨δ', h1, h2⟩ := ring_near hδ
  have hreg : RegularDisk (T.disk (T.shift j ω)) := S.lvl.2.2.2.2.1 j
  filter_upwards [S.ultra (K.2 j hj δ' h1)] with n hn P h hp
  refine h2 _ _ _ (fun t => ?_) (hn P h hp).1
  exact P91.label_mem (x := (T.disk (T.shift j ω)).1.2) _ (mem_sphere_zero_iff_norm.1 hreg.1) t

/-- A sequence in one piece whose frame coordinate tends to the circle reaches the frontier. -/
theorem child_fro {j : ℕ} (hj : (T.piece ω j).isSome) {x : ∀ n, Cap (J n)} {w : ℕ → ℂ} {w₀ : ℂ}
    (h : ∀ᶠ n in U, ChildPt L F J j n (x n) (w n)) (hw : Tendsto w U (𝓝 w₀)) (hw₀ : ‖w₀‖ = 1) : S.Fro (T.map ω j w₀) x := by
  refine S.to_fro fun ε hε => ?_
  have hε' : 0 < ε / 4 := by linarith
  obtain ⟨δ, hδ, h1⟩ := small (T := T) (ω := ω) (j := j) (w₀ := w₀) (by simp [hw₀]) hε'
  have hδ' : 0 < δ / 3 := by linarith
  filter_upwards [h, S.agree hj hε', S.rings K hj hδ', Metric.tendsto_nhds.1 hw _ hδ', S.free_small hε'] with n h2 h3 h4 h5 h6
  obtain ⟨P, h7, hp, v, h8, h9, h10⟩ := h2
  have hP := (S.track n).piece (Sub.whole _) (whole_turn (S.ex n) (S.track n)) h7
  obtain ⟨b, hb, y, hy, h11⟩ := frame_exit (S.ex n) hP.2 (F n _ P h7 hp) (map_cont (T.step ω) j) (h3 P h7 hp) hw₀
    (δ := δ / 3) (fun u hu h => h1 u hu (by linarith)) (h4 P h7 hp) h8 (h10 ▸ h5) h9
  obtain ⟨i, o, v', h12, h13⟩ := slot_piece (S.ex n) (S.track n) h6 h7 hε' hb hy h11.target_mem.1 h11.target_mem.2
  exact ⟨i, o, v', h12, (h11.mono (W_mono (by linarith))).trans (h13.mono (W_mono (by linarith)))⟩

/-- Two sequences in one piece with the same limit in the open disc. -/
theorem child_join {j : ℕ} (hj : (T.piece ω j).isSome) {x x' : ∀ n, Cap (J n)} {w w' : ℕ → ℂ} {w₀ : ℂ}
    (h : ∀ᶠ n in U, ChildPt L F J j n (x n) (w n)) (h' : ∀ᶠ n in U, ChildPt L F J j n (x' n) (w' n))
    (hw : Tendsto w U (𝓝 w₀)) (hw' : Tendsto w' U (𝓝 w₀)) (hw₀ : ‖w₀‖ < 1) : Near J G U (T.map ω j w₀) x x' := by
  intro ε hε
  obtain ⟨δ, hδ, h1⟩ := small (T := T) (ω := ω) (j := j) (w₀ := w₀) (by simpa using hw₀.le) (half_pos hε)
  have hδ' : 0 < min δ ((1 - ‖w₀‖) / 2) := lt_min hδ (by linarith)
  filter_upwards [h, h', S.agree hj (half_pos hε), S.rings K hj hδ', Metric.tendsto_nhds.1 hw _ hδ', Metric.tendsto_nhds.1 hw' _ hδ']
    with n h2 h2' h3 h4 h5 h5'
  obtain ⟨P, h7, hp, v, h8, h9, h10⟩ := h2
  obtain ⟨P', h7', hp', v', h8', h9', h10'⟩ := h2'
  obtain rfl := Option.some.inj (h7.symm.trans h7')
  have hP := (S.track n).piece (Sub.whole _) (whole_turn (S.ex n) (S.track n)) h7
  have := frame_inside (S.ex n) hP.2 (F n _ P h7 hp) (h3 P h7 hp) (δ := min δ ((1 - ‖w₀‖) / 2))
    (by linarith [min_le_right δ ((1 - ‖w₀‖) / 2)]) (fun u hu h => h1 u hu (h.trans_le (min_le_left _ _))) (h4 P h7 hp)
    h8 h8' (h10 ▸ h5) (h10' ▸ h5') h9 h9'
  rwa [add_halves] at this

/-- **Every sequence of points** reaches the frontier or stays inside of one piece. -/
theorem split {x : ∀ n, Cap (J n)} (hx : ∀ n, x n ∈ capSide (J n)) {z : ℂ} (hz : Tendsto (fun n => G n (x n)) U (𝓝 z)) :
    S.Fro z x ∨ ∃ (j : ℕ) (w : ℕ → ℂ) (w₀ : ℂ), (T.piece ω j).isSome ∧ (∀ᶠ n in U, ChildPt L F J j n (x n) (w n)) ∧ Tendsto w U (𝓝 w₀) ∧
      ‖w₀‖ < 1 ∧ z = T.map ω j w₀ := by
  by_cases hj : ∃ (j : ℕ) (w : ℕ → ℂ), (T.piece ω j).isSome ∧ ∀ᶠ n in U, ChildPt L F J j n (x n) (w n)
  · obtain ⟨j, w, hj, h⟩ := hj
    obtain ⟨w₀, h1, h2⟩ := (isCompact_closedBall (0:ℂ) 1).ultrafilter_le_nhds (U.map w) (by
      simp only [le_principal_iff, Ultrafilter.mem_coe, Ultrafilter.mem_map]
      exact h.mono fun n hn => hn.mem)
    have h2 : Tendsto w U (𝓝 w₀) := h2
    have h3 := tendsto_nhds_unique hz (S.child_lim hj h h2 h1)
    rcases (mem_closedBall_zero_iff.1 h1).eq_or_lt with h4 | h4
    · left; rw [h3]; exact S.child_fro K hj h h2 h4
    · exact .inr ⟨j, w, w₀, hj, h, h2, h4, h3⟩
  left
  refine S.to_fro fun ε hε => ?_
  have hε' : 0 < ε / 4 := by linarith
  obtain ⟨N, hN⟩ := S.map.2.2.2.2.2.2 (ε / 4) hε'
  have hno : ∀ᶠ n in U, ∀ j ∈ Set.Iio N, (T.piece ω j).isSome → ∀ w, ¬ ChildPt L F J j n (x n) w := by
    rw [Filter.eventually_all_finite (finite_Iio N)]
    intro j _
    by_cases h1 : (T.piece ω j).isSome
    · by_contra h2
      have h3 := Ultrafilter.eventually_not.2 h2
      refine hj ⟨j, fun n => if h : ∃ w, ChildPt L F J j n (x n) w then h.choose else 0, h1, ?_⟩
      filter_upwards [h3] with n h4
      have h5 : ∃ w, ChildPt L F J j n (x n) w := by
        by_contra h5; push Not at h5; exact h4 fun _ => h5
      simp only [h5, dite_true]; exact h5.choose_spec
    · exact Eventually.of_forall fun n h => (h1 h).elim
  filter_upwards [hno, S.ultra hN, S.free_small hε', Metric.tendsto_nhds.1 hz _ hε'] with n h1 h2 h3 h4
  obtain ⟨⟨t, p⟩, hp⟩ := Quotient.exists_rep (x n)
  have hp : spot (J n) t p = x n := hp
  have h5 := hx n
  rw [← hp] at h4 h5 ⊢
  by_cases hf : Free (J n) (L.pieces n) t
  · obtain ⟨i, o, v, h6, h7⟩ := free_front (S.ex n) (S.track n) h3 hf hε' h5 h4
    exact ⟨i, o, v, h6, h7.mono (W_mono (by linarith))⟩
  · unfold Free at hf; push Not at hf
    obtain ⟨i, P, hP, a, ha⟩ := hf
    have hsub := (S.track n).piece (Sub.whole _) (whole_turn (S.ex n) (S.track n)) hP
    have h6 : ∀ j < N, (T.piece ω j).isSome → L.step j n ≠ i := by
      rintro j hj hj' rfl
      have h7 : S03.diskCrossed P.filling.2 a := by
        have := ((S.ex n).2.2.2.1 (.inl t)).1 ⟨_, rfl⟩
        rw [ha] at this; exact (hsub.2.cross a).2 this
      have hpos := pos_of_dart a
      obtain ⟨t₁, h8⟩ := darts_inl h7 (F n _ P hP hpos).exact
      refine h1 j hj hj' _ ⟨P, hP, hpos, spot _ t₁ (samePoint t₁ t p), spot_side (F n _ P hP hpos).exact h8 _,
        ⟨t₁, t, _, ⟨a, h8, ha⟩, rfl, ?_⟩, rfl⟩
      rw [same_invol]; exact hp
    obtain ⟨i', o, v, h7, h8⟩ := piece_front (S.ex n) (S.track n) h3 hP hε' (cells_side (S.ex n) P) (fun u hu v hv => by
      obtain ⟨a, hu⟩ := mem_iUnion.1 hu
      obtain ⟨a', hv⟩ := mem_iUnion.1 hv
      exact h2 i P hP h6 a a' u hu v hv) ha rfl h4
    exact ⟨i', o, v, h7, h8.mono (W_mono (by linarith))⟩

/-- **Two sequences with the same limit are joined near it.** -/
theorem join_all {x x' : ∀ n, Cap (J n)} (hx : ∀ n, x n ∈ capSide (J n)) (hx' : ∀ n, x' n ∈ capSide (J n)) {z : ℂ}
    (hz : Tendsto (fun n => G n (x n)) U (𝓝 z)) (hz' : Tendsto (fun n => G n (x' n)) U (𝓝 z)) : Near J G U z x x' := by
  obtain ⟨-, -, -, hgeo, -⟩ := S.lvl
  obtain ⟨-, -, -, -, -, -, -, -, -, hpg, hdis, hocc, -⟩ := hgeo
  have hball : ∀ {w : ℂ}, ‖w‖ < 1 → w ∈ ball (0:ℂ) 1 := fun h => by simpa using h
  rcases S.split K hx hz with ⟨i, a, m, h1, h2⟩ | ⟨j, w, w₀, h1, h2, h3, h4, h5⟩ <;>
    rcases S.split K hx' hz' with ⟨i', a', m', h1', h2'⟩ | ⟨j', w', w₀', h1', h2', h3', h4', h5'⟩
  · exact (h2.trans (S.frontier_join h1 h1' h2.symm.lim h2'.symm.lim)).trans h2'.symm
  · obtain ⟨u, hu⟩ := S.frontier_image h1 h2.symm.lim
    exact (hocc j' h1' u ⟨w₀', hball h4', h5'.symm.trans hu⟩).elim
  · obtain ⟨u, hu⟩ := S.frontier_image h1' h2'.symm.lim
    exact (hocc j h1 u ⟨w₀, hball h4, h5.symm.trans hu⟩).elim
  · obtain rfl : j = j' := by
      by_contra hne
      exact disjoint_left.1 (hdis j j' hne h1 h1') ⟨w₀, hball h4, h5.symm⟩ ⟨w₀', hball h4', h5'.symm⟩
    obtain ⟨p, hp⟩ := Option.isSome_iff_exists.1 h1
    obtain rfl := (hpg j p hp).2.2.1.2.1 (hball h4) (hball h4') (h5.symm.trans h5')
    rw [h5]; exact S.child_join K h1 h2 h2' h3 h3' h4

end Setup
end CriticalFK.P490
