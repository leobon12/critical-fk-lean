import CriticalFK.P489Fill
import CriticalFK.P489Ball
import CriticalFK.P489Pos

/-! P489: values on the disks of a level. On the pieces of finitely many jumps they come from the jump disks, on every
other piece they are one point of the trunk. Along an ultrafilter the values of small pieces tend to the trunk. -/
noncomputable section
open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal Classical
namespace CriticalFK.P489
open S03 S08 S48 R

variable {Ω : Type} [MeasurableSpace Ω] {T : TreeSpace Ω} {ω : Ω} {L : LevelData}

/-- The trunk point of the state `i`. -/
def pt (T : TreeSpace Ω) (ω : Ω) (L : LevelData) (n i : ℕ) : ℂ := S07.completedTrunk (T.branch ω) (ut L n i).toNNReal

/-- The values `g` on a piece come from the jump disk `j`, and the slots carry its boundary labels. -/
def OnJump (T : TreeSpace Ω) (ω : Ω) (e : ℝ) (j : ℕ) {P : Filling} (g : DiskDart P.2 → ℂ) (x₀ : ℂ) : Prop :=
  0 < P.1 ∧ (∀ a, g a ∈ T.map ω j '' Metric.closedBall 0 1) ∧
    ∀ m : ℕ, dist (sv P.2 g x₀ m) (T.map ω j ((T.disk (T.shift j ω)).label (m / P.1))) < e

structure Vals (T : TreeSpace Ω) (ω : Ω) (L : LevelData) where
  e : ℕ → ℝ
  e0 : Tendsto e atTop (𝓝 0)
  c : ∀ _ : ℕ, ℕ → SideLengths
  g : ∀ n, ℕ → (P : Piece (L.x n).1) → DiskDart P.filling.2 → ℂ
  f : ∀ n, DiskDart (L.x n).1.2 → ℂ
  fill : ∀ n, Filled (L.x n) (L.split n) (L.word n) (L.pieces n) (c n) (g n) (pt T ω L n) (f n)
  dom : ∀ n i P, (L.pieces n)[i]? = some P →
    (∃ j d, T.piece ω j = some d ∧ L.step j n = i ∧ |stepTime (L.size n) i - d.time| < e n ∧
      OnJump T ω (e n) j (g n i P) (pt T ω L n i)) ∨ ∀ a, g n i P a = pt T ω L n i
  fixed : ∀ j d, T.piece ω j = some d → ∀ᶠ n in atTop, ∀ P, (L.pieces n)[L.step j n]? = some P →
    OnJump T ω (e n) j (g n (L.step j n) P) (pt T ω L n (L.step j n))

/-- A value on the piece `i`. -/
def Vals.Vl (V : Vals T ω L) (n i : ℕ) (x : ℂ) : Prop :=
  ∃ P, (L.pieces n)[i]? = some P ∧ ((∃ a, x = V.g n i P a) ∨ ∃ m, x = sv P.filling.2 (V.g n i P) (pt T ω L n i) m)

theorem Vals.cases (V : Vals T ω L) {n i : ℕ} {x : ℂ} (h : V.Vl n i x) :
    (∃ j d, T.piece ω j = some d ∧ L.step j n = i ∧ |stepTime (L.size n) i - d.time| < V.e n ∧
      x ∈ T.map ω j '' Metric.closedBall 0 1) ∨ x = pt T ω L n i := by
  obtain ⟨P, hP, hx⟩ := h
  rcases V.dom n i P hP with ⟨j, d, h1, h2, h3, h4, h5, -⟩ | h1
  · refine .inl ⟨j, d, h1, h2, h3, ?_⟩
    rcases hx with ⟨a, rfl⟩ | ⟨m, rfl⟩
    · exact h5 a
    · obtain ⟨a, ha⟩ := bd_exists P.filling.2 h4 m
      rw [sv_some ha]; exact h5 a
  · right
    rcases hx with ⟨a, rfl⟩ | ⟨m, rfl⟩
    · exact h1 a
    · rcases ha : boundaryDart P.filling.2 m with _ | a
      · rw [sv_none ha]
      · rw [sv_some ha, h1]

theorem life_ne (hL : Level T ω L) : (T.path ω).1 ≠ ⊤ := hL.2.2.2.1.2.2.1.1.2.1.ne

/-- The end of the time. -/
def fin (T : TreeSpace Ω) (ω : Ω) : ℝ≥0 := (T.path ω).1.toNNReal

theorem fin_coe (hL : Level T ω L) : (fin T ω : ℝ≥0∞) = (T.path ω).1 := ENNReal.coe_toNNReal (life_ne hL)

theorem pt_min (hL : Level T ω L) (n i : ℕ) :
    pt T ω L n i = S07.completedTrunk (T.branch ω) (min (ut L n i).toNNReal (fin T ω)) := by
  unfold pt
  rcases le_total (ut L n i).toNNReal (fin T ω) with h | h
  · rw [min_eq_left h]
  · have h1 : (T.branch ω).exploration.lifetime ≤ (fin T ω : ℝ≥0∞) := (fin_coe hL).ge
    rw [min_eq_right h, S07.completedTrunk_after (T.branch ω) _ h1, S07.completedTrunk_after (T.branch ω) _ (h1.trans (by exact_mod_cast h))]

theorem image_bounded (hL : Level T ω L) {j : ℕ} (hj : (T.piece ω j).isSome) :
    Bornology.IsBounded (T.map ω j '' Metric.closedBall 0 1) :=
  Metric.isBounded_closedBall.subset (P484.map_mapsTo hL.2.2.2.1 hj).image_subset

/-- The trunk point of a jump lies in the image of its disk. -/
theorem trunk_image (hL : Level T ω L) {j : ℕ} {d : S05.PinchDisk S05.D} (hj : T.piece ω j = some d) :
    (d.time : ℝ≥0∞) < (T.path ω).1 ∧ S07.completedTrunk (T.branch ω) d.time ∈ T.map ω j '' Metric.closedBall 0 1 := by
  have h := hL.2.2.2.1
  obtain ⟨a, -, hJ⟩ := exists_isJ h hj
  refine ⟨hJ.jump.2.1, ?_⟩
  rw [S07.completedTrunk_before (T.branch ω) d.time hJ.jump.2.1,
    show (T.branch ω).exploration.geometry.trunk d.time = d.image 0 from (trunk_jump h.2.2.1 hJ).1]
  obtain ⟨h1, -, -, h2, -⟩ := h.2.2.2.2.2.2.2.2.2.1 j d hj
  have := h2 0 ⟨le_rfl, zero_le_one⟩
  rw [zero_mul] at this
  rw [← this]
  exact ⟨_, label_ball (hL.2.2.2.2.1 j) _, rfl⟩

variable {𝒱 : Ultrafilter ℕ}

/-- **Values of small pieces.** If the state `s` is not the step of a fixed jump, all values on its piece tend to the
trunk point of the limit time. -/
theorem Vals.small (V : Vals T ω L) (hL : Level T ω L) (h𝒱 : (𝒱 : Filter ℕ) ≤ atTop) {s : ℕ → ℕ} {σ : ℝ≥0}
    (hs : Tendsto (fun n => min (ut L n (s n)).toNNReal (fin T ω)) 𝒱 (𝓝 σ))
    (hj : ∀ j, (T.piece ω j).isSome → ∀ᶠ n in 𝒱, L.step j n ≠ s n) {x : ℕ → ℂ}
    (hx : ∀ᶠ n in 𝒱, V.Vl n (s n) (x n)) : Tendsto x 𝒱 (𝓝 (S07.completedTrunk (T.branch ω) σ)) := by
  have h := hL.2.2.2.1
  have hK : Continuous (S07.completedTrunk (T.branch ω)) := trunk_continuous h.2.2.2.2.1 h.2.2.1.1.2.1.ne
  rw [Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨δ, hδ, hc⟩ := Metric.continuous_iff.1 hK σ (ε / 2) (half_pos hε)
  have hfin := h.2.2.2.2.2.2.2.2.2.2.2.2.1 (ε / 2) (half_pos hε)
  have h1 : ∀ᶠ n in 𝒱, ∀ j ∈ {j | (T.piece ω j).isSome ∧ ε / 2 ≤ Metric.diam (T.map ω j '' Metric.closedBall 0 1)}, L.step j n ≠ s n :=
    (hfin.eventually_all).2 fun j hj' => hj j hj'.1
  have h2 := (V.e0.mono_left h𝒱).eventually (gt_mem_nhds (show (0 : ℝ) < δ / 3 by positivity))
  have h3 := ((mesh hL).mono_left h𝒱).eventually (gt_mem_nhds (show (0 : ℝ) < δ / 3 by positivity))
  have h4 := (Metric.tendsto_nhds.1 hs) (δ / 3) (by positivity)
  filter_upwards [hx, h1, h2, h3, h4] with n e0 e1 e2 e3 e4
  have h5 : 0 ≤ ut L n (s n) := div_nonneg (Nat.cast_nonneg _) (P165.time_pos (size_one hL n)).le
  rcases V.cases e0 with ⟨j, d, k1, k2, k3, k4⟩ | k1
  · have hj' : (T.piece ω j).isSome := by rw [k1]; rfl
    have hd : Metric.diam (T.map ω j '' Metric.closedBall 0 1) < ε / 2 := by
      by_contra hlt
      exact e1 j ⟨hj', not_lt.1 hlt⟩ k2
    obtain ⟨t1, t2⟩ := trunk_image hL k1
    have k5 := (Metric.dist_le_diam_of_mem (image_bounded hL hj') k4 t2).trans_lt hd
    have k6 : d.time ≤ fin T ω := by rw [← ENNReal.coe_le_coe, fin_coe hL]; exact t1.le
    have k7 : dist d.time σ < δ := by
      rw [NNReal.dist_eq] at e4 ⊢
      rw [NNReal.coe_min, Real.coe_toNNReal _ h5] at e4
      have k8 : |ut L n (s n) - d.time| < 2 * (δ / 3) := by
        have : stepTime (L.size n) (s n) = ut L n (s n) + 1 / F05.peelingTime (L.size n) := by
          unfold stepTime ut; ring
        rw [this] at k3
        have := P165.time_pos (size_one hL n)
        have e5 : 0 < 1 / F05.peelingTime (L.size n) := by positivity
        rw [abs_lt] at k3 ⊢; constructor <;> linarith [k3.1, k3.2]
      have k9 : (d.time : ℝ) ≤ fin T ω := by exact_mod_cast k6
      rw [abs_lt] at e4 k8 ⊢
      rcases min_cases (ut L n (s n)) (fin T ω : ℝ) with ⟨m1, m2⟩ | ⟨m1, m2⟩ <;> rw [m1] at e4 <;>
        constructor <;> linarith [k8.1, k8.2, e4.1, e4.2]
    calc dist (x n) _ ≤ dist (x n) (S07.completedTrunk (T.branch ω) d.time) + dist (S07.completedTrunk (T.branch ω) d.time) _ := dist_triangle _ _ _
      _ < ε / 2 + ε / 2 := add_lt_add k5 (hc _ k7)
      _ = ε := add_halves ε
  · rw [k1, pt_min hL]
    exact (hc _ (e4.trans (by linarith))).trans (half_lt_self hε)

end CriticalFK.P489
