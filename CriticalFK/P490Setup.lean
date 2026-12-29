import CriticalFK.P490Walk
import CriticalFK.P490Coord
import CriticalFK.P187Survive
import CriticalFK.S48DefsLevel

/-! P490: one level along an ultrafilter. Labels of frontier vertices, late vertices, small flags. -/
noncomputable section
open Set Filter Topology MeasureTheory
open scoped ENNReal NNReal Classical
namespace CriticalFK.P490
open S48 S08 S09 F14

variable {Ω : Type} [MeasurableSpace Ω]

/-- All data of one level along an ultrafilter. -/
structure Setup (T : TreeSpace Ω) (ω : Ω) (L : LevelData) (F : ChildFrames L)
    (J : ∀ n, I01.JoinedDisk (L.x n).1.1 (L.x n).1.2) (G : ∀ n, Cap (J n) → ℂ) (U : Ultrafilter ℕ)
    (c : ℕ → ℕ → SideLengths) (E : ∀ n, ℕ → Piece (L.x n).1) (l : ℕ → ℝ≥0 ≃o ℝ≥0) : Prop where
  lvl : Level T ω L
  ex : ∀ n, (J n).Exact
  map : IsLevelMap T ω L J F G
  ultra : (U : Filter ℕ) ≤ atTop
  track : ∀ n, Track (L.x n).1 (wholePiece (L.x n).1) (L.split n) (L.word n) (L.pieces n) (c n) (E n)
  frame : ∀ H : ℝ≥0, (H : ℝ≥0∞) < (T.path ω).1 → P187.Frame U (fun n => (L.size n : ℝ)) L.split
    (fun n => asSequence (L.word n)) (T.path ω) H l

/-- `i n` tends to the copy `p` of the time `t`. -/
def Mid (L : LevelData) (v : S07.CornerPath) (U : Ultrafilter ℕ) (l : ℕ → ℝ≥0 ≃o ℝ≥0) (i : ℕ → ℕ) (t : ℝ≥0) (p : Bool) : Prop :=
  (t : ℝ≥0∞) < v.1 ∧ Tendsto (fun n => P187.clock (l n) (L.size n) (i n)) U (𝓝 t) ∧
  ((p = true ∧ ∀ᶠ n in U, t ≤ P187.clock (l n) (L.size n) (i n)) ∨
    (p = false ∧ ∀ᶠ n in U, P187.clock (l n) (L.size n) (i n) < t))

variable {T : TreeSpace Ω} {ω : Ω} {L : LevelData} {F : ChildFrames L}
  {J : ∀ n, I01.JoinedDisk (L.x n).1.1 (L.x n).1.2} {G : ∀ n, Cap (J n) → ℂ} {U : Ultrafilter ℕ}
  {c : ℕ → ℕ → SideLengths} {E : ∀ n, ℕ → Piece (L.x n).1} {l : ℕ → ℝ≥0 ≃o ℝ≥0}

/-- Frontier vertices of a sequence of occurrences on the side `a`. -/
def vx (L : LevelData) (J : ∀ n, I01.JoinedDisk (L.x n).1.1 (L.x n).1.2) (c : ℕ → ℕ → SideLengths)
    (E : ∀ n, ℕ → Piece (L.x n).1) (i : ℕ → ℕ) (a : Side) (m : ℕ → ℕ) (n : ℕ) : Cap (J n) :=
  fr (J n) (L.word n) (c n) (E n) (i n) ⟨a, m n⟩

/-- The occurrences exist. -/
def Ok (L : LevelData) (c : ℕ → ℕ → SideLengths) (U : Ultrafilter ℕ) (i : ℕ → ℕ) (a : Side) (m : ℕ → ℕ) : Prop :=
  ∀ᶠ n in U, i n ≤ (L.word n).length ∧ m n ≤ (c n (i n)).get a

/-- A choice against the worst case. -/
theorem worst {Q R : ℕ → ℕ → Prop} (h : ∀ k : ℕ → ℕ, (∀ᶠ n in U, Q n (k n)) → ∀ᶠ n in U, R n (k n)) :
    ∀ᶠ n in U, ∀ k, Q n k → R n k := by
  by_contra hcon
  have h1 := Ultrafilter.eventually_not.2 hcon
  let k : ℕ → ℕ := fun n => if h : ∃ k, Q n k ∧ ¬ R n k then h.choose else 0
  have h2 : ∀ᶠ n in U, Q n (k n) ∧ ¬ R n (k n) := by
    filter_upwards [h1] with n hn
    push Not at hn
    obtain ⟨k0, h3, h4⟩ := hn
    have h5 : ∃ k, Q n k ∧ ¬ R n k := ⟨k0, h3, h4⟩
    simp only [k, h5, dite_true]; exact h5.choose_spec
  obtain ⟨n, h3, h4⟩ := (h2.and (h k (h2.mono fun n hn => hn.1))).exists
  exact h3.2 h4

/-- A subsequence with finitely many convergences along `U`. -/
theorem extract (hU : (U : Filter ℕ) ≤ atTop) {Q : ℕ → ℕ → Prop} (h : ∀ k, ∀ᶠ n in U, Q k n) :
    ∃ r : ℕ → ℕ, StrictMono r ∧ ∀ k, Q k (r k) :=
  extraction_forall_of_frequently fun k => (h k).frequently.filter_mono hU

namespace Setup
variable (S : Setup T ω L F J G U c E l)
include S

theorem label : LabelInput (T.branch ω) := by
  obtain ⟨-, -, -, h, -⟩ := S.lvl; exact h.2.2.1
theorem polar : S07.Polarity (T.path ω) := by
  obtain ⟨-, -, -, h, -⟩ := S.lvl; exact h.2.2.2.1

theorem size_lim : Tendsto (fun n => (L.size n : ℝ)) U atTop :=
  tendsto_natCast_atTop_atTop.comp (S.lvl.1.mono_left S.ultra)

theorem ht_eq {n i : ℕ} (hi : i ≤ (L.word n).length) (a : Side) :
    ((c n i).get a : ℤ) = P187.ht (L.split n) (asSequence (L.word n)) a i := P187.ht_eq ((S.track n).lens hi) a

theorem sd_eq {n i : ℕ} (hi : i ≤ (L.word n).length) (a : Side) :
    P187.sd (L.size n) (L.split n) (asSequence (L.word n)) a i = ((c n i).get a : ℝ) / L.size n := by
  unfold P187.sd; rw [← S.ht_eq hi a]; simp

theorem alive {n i : ℕ} (h : P187.Alive (L.split n) (asSequence (L.word n)) i) : i ≤ (L.word n).length := by
  rcases i with _ | i
  · exact Nat.zero_le _
  · obtain ⟨_, _, a, -, h1, -⟩ := P187.alive_succ h
    exact (List.getElem?_eq_some_iff.1 h1).1

theorem legal (n : ℕ) : P187.Legal (L.split n) (asSequence (L.word n)) := by
  constructor
  · intro i j hij h
    have h1 := List.getElem?_eq_none_iff.1 h
    exact List.getElem?_eq_none_iff.2 (h1.trans hij)
  · intro i d a hd ha
    have hi := (List.getElem?_eq_some_iff.1 ha).1
    obtain ⟨C, E', -, -, h1, -⟩ := (S.track n).step i hi
    have h2 := (S.track n).lens hi.le
    rw [hd] at h2
    obtain rfl := Option.some.inj h2
    rw [← (List.getElem?_eq_some_iff.1 ha).2, h1]; rfl

/-- States before a horizon exist. -/
theorem survive {H : ℝ≥0} (hH : (H : ℝ≥0∞) < (T.path ω).1) :
    ∀ᶠ n in U, ∀ i, P187.clock (l n) (L.size n) i ≤ H → i ≤ (L.word n).length := by
  obtain ⟨H', h1, h2⟩ := ENNReal.lt_iff_exists_nnreal_btwn.1 hH
  have := P187.survive (S.frame H' h2) S.label S.polar S.legal (ENNReal.coe_lt_coe.1 h1)
  filter_upwards [this] with n hn i hi using S.alive (hn i hi)

omit S in
theorem mid_at {i : ℕ → ℕ} {t : ℝ≥0} {p : Bool} (h : Mid L (T.path ω) U l i t p) {H : ℝ≥0} (hH : t < H) :
    P187.At U (fun n => (L.size n : ℝ)) H l i t p := ⟨hH, h.2⟩

theorem mid_ok {i : ℕ → ℕ} {t : ℝ≥0} {p : Bool} (h : Mid L (T.path ω) U l i t p) :
    ∀ᶠ n in U, i n ≤ (L.word n).length := by
  obtain ⟨H, h1, h2⟩ := ENNReal.lt_iff_exists_nnreal_btwn.1 h.1
  filter_upwards [S.survive h2, h.2.1.eventually (gt_mem_nhds (ENNReal.coe_lt_coe.1 h1))] with n h3 h4 using h3 _ h4.le

theorem mid_side {i : ℕ → ℕ} {t : ℝ≥0} {p : Bool} (h : Mid L (T.path ω) U l i t p) (a : Side) :
    Tendsto (fun n => ((c n (i n)).get a : ℝ) / L.size n) U (𝓝 (stateHeight (T.path ω) (continuumSide a) t p)) := by
  obtain ⟨H, h1, h2⟩ := ENNReal.lt_iff_exists_nnreal_btwn.1 h.1
  refine ((S.frame H h2).at_limit (mid_at h (ENNReal.coe_lt_coe.1 h1)) a).congr' ?_
  filter_upwards [S.mid_ok h] with n hn using S.sd_eq hn a

omit S in
theorem mid_pos {i : ℕ → ℕ} {t : ℝ≥0} {p : Bool} (h : Mid L (T.path ω) U l i t p) : p = false → 0 < t :=
  (mid_at h (lt_add_one t)).pos

theorem mid_time {i : ℕ → ℕ} {t : ℝ≥0} {p : Bool} (h : Mid L (T.path ω) U l i t p) :
    Tendsto (fun n => (i n : ℝ) / F05.peelingTime (L.size n)) U (𝓝 (t : ℝ)) := by
  obtain ⟨H, h1, h2⟩ := ENNReal.lt_iff_exists_nnreal_btwn.1 h.1
  exact ((S.frame H h2).time_limit (ENNReal.coe_lt_coe.1 h1)).1 h.2.1

theorem occ {n i : ℕ} {o : Occurrence} (hi : i ≤ (L.word n).length) (ho : o.height ≤ (c n i).get o.side) :
    ∃ a, OccAt (L.x n) (L.split n) (L.word n) i o a ∧ origin (J n) a = fr (J n) (L.word n) (c n) (E n) i o := by
  obtain ⟨-, -, a, h1, h2⟩ := fr_spec (J := J n) (S.track n) hi ho
  exact ⟨_, ⟨c n i, _, E n i, (S.track n).lens hi, P187.valid_get.2 ho, (S.track n).run i hi, by simp, by rw [h1]; rfl⟩, h2⟩

theorem height_le {i m : ℕ → ℕ} {t : ℝ≥0} {p : Bool} {a : Side} {h : ℝ} (hi : Mid L (T.path ω) U l i t p)
    (hm : Ok L c U i a m) (hh : Tendsto (fun n => (m n : ℝ) / L.size n) U (𝓝 h)) :
    0 ≤ h ∧ h ≤ stateHeight (T.path ω) (continuumSide a) t p := by
  refine ⟨ge_of_tendsto' hh fun n => by positivity, le_of_tendsto_of_tendsto hh (S.mid_side hi a) ?_⟩
  filter_upwards [hm] with n hn
  exact div_le_div_of_nonneg_right (by exact_mod_cast hn.2) (by positivity)

/-- **Labels**: the fifth clause of `IsLevelMap` along the ultrafilter. -/
theorem label_limit {i m : ℕ → ℕ} {t : ℝ≥0} {p : Bool} {a : Side} {h : ℝ} (hi : Mid L (T.path ω) U l i t p)
    (hm : Ok L c U i a m) (hh : Tendsto (fun n => (m n : ℝ) / L.size n) U (𝓝 h)) :
    Tendsto (fun n => G n (vx L J c E i a m n)) U (𝓝 (Bstate (T.branch ω) (continuumSide a) t p h)) := by
  set z := Bstate (T.branch ω) (continuumSide a) t p h
  rw [Metric.tendsto_nhds]
  intro ε hε
  by_contra hcon
  have h1 := Ultrafilter.eventually_not.2 hcon
  have h2 := S.mid_side hi a
  have h3 := S.mid_time hi
  rw [Metric.tendsto_nhds] at hh h2 h3
  have hk : ∀ k : ℕ, (0 : ℝ) < 1 / ((k : ℝ) + 1) := fun k => by positivity
  obtain ⟨r, hr, hQ⟩ := extract S.ultra (fun k => (h1.and (hm.and ((hh _ (hk k)).and ((h2 _ (hk k)).and (h3 _ (hk k)))))))
  have lim : ∀ {f : ℕ → ℝ} {y : ℝ}, (∀ k, dist (f k) y < 1 / ((k : ℝ) + 1)) → Tendsto f atTop (𝓝 y) := fun h =>
    tendsto_iff_dist_tendsto_zero.2 (squeeze_zero (fun _ => dist_nonneg) (fun k => (h k).le)
      tendsto_one_div_add_atTop_nhds_zero_nat)
  choose d hd hd' using fun k => S.occ (o := ⟨a, m (r k)⟩) (hQ k).2.1.1 (hQ k).2.1.2
  obtain ⟨h0, hle⟩ := S.height_le hi hm (Metric.tendsto_nhds.2 hh)
  have hprop : Proposed T ω (L.sub r) (i ∘ r) (fun k => ⟨a, m (r k)⟩) z := by
    refine ⟨t, p, a, h, hi.1, mid_pos hi, h0, hle, Eventually.of_forall fun k => ⟨?_, rfl⟩,
      lim fun k => (hQ k).2.2.2.2, lim fun k => (hQ k).2.2.1, ⟨fun k => c (r k) (i (r k)), ?_, lim fun k => (hQ k).2.2.2.1⟩, rfl⟩
    · exact ⟨_, (S.track (r k)).lens (hQ k).2.1.1, P187.valid_get.2 (hQ k).2.1.2⟩
    · exact Eventually.of_forall fun k => (S.track (r k)).lens (hQ k).2.1.1
  have h4 := S.map.2.2.2.2.1 r hr (i ∘ r) _ d z hprop (Eventually.of_forall hd)
  obtain ⟨k, h5⟩ := ((Metric.tendsto_nhds.1 h4) ε hε).exists
  rw [hd' k] at h5
  exact (hQ k).1 h5

/-- States which leave every horizon. -/
def Late (L : LevelData) (v : S07.CornerPath) (U : Ultrafilter ℕ) (i : ℕ → ℕ) : Prop :=
  ∀ H : ℝ≥0, (H : ℝ≥0∞) < v.1 → ∀ᶠ n in U, (H : ℝ) * F05.peelingTime (L.size n) ≤ i n

theorem late_limit {i m : ℕ → ℕ} {a : Side} (hi : Late L (T.path ω) U i) (hm : Ok L c U i a m) :
    Tendsto (fun n => G n (vx L J c E i a m n)) U (𝓝 ((T.branch ω).parent.chart (T.branch ω).parent.target)) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨H, hH, h1⟩ := S.map.2.2.2.2.2.1 ε hε
  filter_upwards [hm, hi H hH, S.ultra h1] with n h2 h3 h4
  obtain ⟨d, h5, h6⟩ := S.occ (o := ⟨a, m n⟩) h2.1 h2.2
  have := h4 (i n) _ d h3 h5
  rwa [h6] at this

theorem free_small {ε : ℝ} (hε : 0 < ε) : ∀ᶠ n in U, FreeSmall (J n) (L.pieces n) (G n) ε := by
  filter_upwards [S.ultra (S.map.2.2.2.1 ε hε)] with n hn t ht
  rcases hn t with h | ⟨j, -, P, h, -, t', a, -, h1⟩
  · rintro _ ⟨⟨p, rfl⟩, hp⟩ _ ⟨⟨q, rfl⟩, hq⟩
    exact h p q hp hq
  · exact (ht _ P h a h1).elim

end Setup
end CriticalFK.P490
