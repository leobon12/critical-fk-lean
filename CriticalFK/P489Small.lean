import CriticalFK.P489Paints
import CriticalFK.P489Rings

/-! P489: uniform statements in the disk: the values along loose crossed darts and along the boundary change little. -/
noncomputable section
open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal Classical
namespace CriticalFK.P489
open S03 S08 S09 S48 P187 F14 R I01

variable {Ω : Type} [MeasurableSpace Ω] {T : TreeSpace Ω} {ω : Ω} {L : LevelData} {F : ChildFrames L} {V : Vals T ω L}

theorem ultra {Q : ℕ → Prop} (h : ¬ ∀ᶠ n in atTop, Q n) : ∃ 𝒱 : Ultrafilter ℕ, (𝒱 : Filter ℕ) ≤ atTop ∧ ∀ᶠ n in 𝒱, ¬ Q n := by
  have h1 : ∃ᶠ n in atTop, n ∈ {n | ¬ Q n} := not_eventually.1 h
  have h2 := frequently_mem_iff_neBot.1 h1
  exact ⟨Ultrafilter.of _, (Ultrafilter.of_le _).trans inf_le_left, ((Ultrafilter.of_le _).trans inf_le_right) (mem_principal_self _)⟩

/-- A dart in no matched piece. -/
def Loose (T : TreeSpace Ω) (ω : Ω) (L : LevelData) (F : ChildFrames L) (n : ℕ) (d : DiskDart (L.x n).1.2) : Prop :=
  ∀ j P, Used T ω L F n j → (L.pieces n)[L.step j n]? = some P → ∀ a, P.dart a ≠ d

theorem Loose.step {n i : ℕ} {P : Piece (L.x n).1} (hP : (L.pieces n)[i]? = some P) {a : DiskDart P.filling.2}
    (h : Loose T ω L F n (P.dart a)) : ∀ j, Used T ω L F n j → L.step j n ≠ i := fun j hj e => by
  subst e; exact h j P hj hP a rfl

theorem pt_of (hg : V.g = gv T ω L F) {n i : ℕ} {P : Piece (L.x n).1} (hP : (L.pieces n)[i]? = some P)
    (h : ∀ j, Used T ω L F n j → L.step j n ≠ i) (a : DiskDart P.filling.2) : V.f n (P.dart a) = pt T ω L n i := by
  rw [(V.fill n).piece _ _ a hP, hg]; exact gv_free h P a

/-- **Along loose crossed darts the values change little.** -/
theorem flips_small (hL : Level T ω L) (hC : Consistent T ω L) (hg : V.g = gv T ω L F) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n in atTop, ∀ d, diskCrossed (L.x n).1.2 d → Loose T ω L F n d → dist (V.f n d) (V.f n (diskFlip _ d)) < ε := by
  by_contra hcon
  obtain ⟨𝒱, h𝒱, h1⟩ := ultra hcon
  have h2 : ∀ᶠ n in 𝒱, ∃ z : ℂ × ℂ, (∃ s t runs m, LinkAt V n s t runs m z.1 z.2) ∧ ε ≤ dist z.1 z.2 := by
    filter_upwards [h1] with n hn
    push Not at hn
    obtain ⟨d, hd, hu, h3⟩ := hn
    rcases (V.fill n).free d hd with ⟨i, P, a, hP, rfl⟩ | ⟨s, P, t, runs, m, a', v, e1, e2, e3, e4, e5, e6, e7⟩
    · exfalso
      rw [((V.fill n).emb _ _ hP).flip, pt_of hg hP (hu.step hP), pt_of hg hP (hu.step hP), dist_self] at h3
      exact absurd h3 (not_le.2 hε)
    · have h0 : 0 < runs.length := by
        have := (V.fill n).steps s _ e1
        simp only [lengthStep] at this
        split_ifs at this with h
        exact h.1
      refine ⟨(V.f n a', v), ⟨s, t, runs, m, P, a', e1, e2, h0, e3, e4, e5, rfl, e6⟩, ?_⟩
      rcases e7 with ⟨k1, k2⟩ | ⟨k1, k2⟩
      · rw [k1, k2] at h3; exact h3
      · rw [k1, k2, dist_comm] at h3; exact h3
  obtain ⟨z, hz⟩ := pick h2
  have h3 := V.link hL hC h𝒱 (x := fun n => (z n).1) (y := fun n => (z n).2) (hz.mono fun n hn => hn.1)
  obtain ⟨n, k1, k2⟩ := (hz.and (h3.eventually (gt_mem_nhds hε))).exists
  exact absurd k2 (not_lt.2 k1.2)

/-- **The slots of the disk are near its boundary labels.** -/
theorem slots_small (hL : Level T ω L) (hC : Consistent T ω L) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n in atTop, ∀ i < L.size n, dist (V.f n (slot (L.x n).1.2 (level_pos hL n) i)) ((T.disk ω).label (i / L.size n)) < ε := by
  by_contra hcon
  obtain ⟨𝒱, h𝒱, h1⟩ := ultra hcon
  have h2 : ∀ᶠ n in 𝒱, ∃ i, i < L.size n ∧
      ε ≤ dist (V.f n (slot (L.x n).1.2 (level_pos hL n) i)) ((T.disk ω).label (i / L.size n)) := by
    filter_upwards [h1] with n hn
    push Not at hn
    exact hn
  obtain ⟨i, hi⟩ := pick h2
  have h3 := V.root hL hC h𝒱 (hi.mono fun n hn => hn.1)
  obtain ⟨n, k1, k2⟩ := (hi.and (h3.eventually (gt_mem_nhds hε))).exists
  exact absurd k2 (not_lt.2 k1.2)

theorem steps_small (hL : Level T ω L) (hC : Consistent T ω L) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n in atTop, ∀ i < L.size n, dist (V.f n (slot (L.x n).1.2 (level_pos hL n) i)) ((T.disk ω).label (i / L.size n)) < ε ∧
      dist (V.f n (slot (L.x n).1.2 (level_pos hL n) i)) (V.f n (slot (L.x n).1.2 (level_pos hL n) (i + 1))) < 3 * ε := by
  have hR := hL.2.2.2.1.1
  have hcont : Continuous (T.disk ω).label := P91.label_cont one_pos hR.2.1 (root_circle hR)
  obtain ⟨δ, hδ, h1⟩ := Metric.uniformContinuousOn_iff.1
    ((isCompact_Icc (a := (0 : ℝ)) (b := 1)).uniformContinuousOn_of_continuous hcont.continuousOn) ε hε
  have hP0 : Tendsto (fun n => 1 / (L.size n : ℝ)) atTop (𝓝 0) := tendsto_const_nhds.div_atTop (size_lim hL)
  filter_upwards [slots_small (V := V) hL hC hε, hP0.eventually (gt_mem_nhds hδ)] with n h2 h3 i hi
  have hS : (0 : ℝ) < L.size n := zero_lt_one.trans (size_one hL n)
  refine ⟨h2 i hi, ?_⟩
  have h4 : dist (V.f n (slot (L.x n).1.2 (level_pos hL n) (i + 1))) ((T.disk ω).label ((i + 1 : ℕ) / L.size n)) < ε := by
    rcases lt_or_eq_of_le (Nat.succ_le_of_lt hi) with h5 | h5
    · exact h2 _ h5
    · have h6 := h2 0 (by omega)
      have e1 : slot (L.x n).1.2 (level_pos hL n) (i + 1) = slot (L.x n).1.2 (level_pos hL n) 0 := by
        rw [← slot_mod _ _ (i + 1)]; congr 1
        rw [show i + 1 = (L.x n).1.1 from h5]; exact Nat.mod_self _
      have e2 : (T.disk ω).label ((i + 1 : ℕ) / L.size n) = (T.disk ω).label ((0 : ℕ) / L.size n) := by
        rw [show i + 1 = L.size n from h5, div_self hS.ne', Nat.cast_zero, zero_div]
        have := P91.label_add_one (T.disk ω).length (T.disk ω).1.2 0
        rwa [zero_add] at this
      rw [e1, e2]; exact h6
  have h5 : dist ((T.disk ω).label (i / L.size n)) ((T.disk ω).label ((i + 1 : ℕ) / L.size n)) < ε := by
    refine h1 _ ⟨by positivity, (div_le_one hS).2 (by exact_mod_cast hi.le)⟩ _ ⟨by positivity, (div_le_one hS).2 (by exact_mod_cast hi)⟩ ?_
    rw [Real.dist_eq, ← sub_div, abs_div, abs_of_pos hS]
    push_cast
    rw [sub_add_cancel_left, abs_neg, abs_one]; exact h3
  have h6 := h2 i hi
  rw [dist_comm] at h4
  have h7 := dist_triangle4 (V.f n (slot (L.x n).1.2 (level_pos hL n) i)) ((T.disk ω).label (i / L.size n))
    ((T.disk ω).label ((i + 1 : ℕ) / L.size n)) (V.f n (slot (L.x n).1.2 (level_pos hL n) (i + 1)))
  linarith

variable {J : ∀ n, JoinedDisk (L.x n).1.1 (L.x n).1.2} {G : ∀ n, Cap (J n) → ℂ}

theorem err_ev (hL : Level T ω L) {𝒦 : ℕ → Set (Set ℂ)} (hK : KidsNear T ω L F 𝒦) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n in atTop, err T ω L F n < ε := (err_lim hL hK).eventually (gt_mem_nhds hε)

/-- The ring of the disk. -/
theorem rim_small (hL : Level T ω L) (hC : Consistent T ω L) {𝒦 : ℕ → Set (Set ℂ)} (hK : KidsNear T ω L F 𝒦)
    (hG : ∀ n, Painted T ω L F V n (J n) (level_pos hL n) (G n)) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n in atTop, ∀ i b t, RFlag (J n) i b t → ∀ p, ST1.barycentric p 2 ≤ 1 / 3 →
      dist (G n (spot (J n) t p)) ((T.disk ω).label (i.val / L.size n)) < ε := by
  filter_upwards [err_ev hL hK (show 0 < ε / 20 by positivity), steps_small (V := V) hL hC (show 0 < ε / 20 by positivity)] with n h1 h2 i b t ht p hp
  have h3 := (hG n).rim i b t ht p hp
  obtain ⟨h4, h5⟩ := h2 i.val i.isLt
  have := dist_triangle (G n (spot (J n) t p)) (V.f n (slot (L.x n).1.2 (level_pos hL n) i.val)) ((T.disk ω).label (i.val / L.size n))
  linarith

/-- The loose flags of the disk. -/
theorem loose_small (hL : Level T ω L) (hC : Consistent T ω L) {𝒦 : ℕ → Set (Set ℂ)} (hK : KidsNear T ω L F 𝒦)
    (hg : V.g = gv T ω L F) (hJ : ∀ n, (J n).Exact)
    (hG : ∀ n, Painted T ω L F V n (J n) (level_pos hL n) (G n)) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n in atTop, ∀ t' d, (J n).darts (.inl t') = .inl (.inl d) → Loose T ω L F n d → ∀ p, dist (G n (spot (J n) t' p)) (V.f n d) < ε := by
  filter_upwards [err_ev hL hK (show 0 < ε / 20 by positivity), flips_small hL hC hg (show 0 < ε / 20 by positivity)] with n h1 h2 t' d hd hu p
  obtain ⟨d', h3, h4, h5⟩ := (hG n).free t' d hd hu
  have h6 := h2 d (dart_crossed (hJ n) hd) hu
  have h7 := h2 d' h3 h4
  have h8 := h5 p
  linarith

end CriticalFK.P489
