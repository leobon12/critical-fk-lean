import CriticalFK.P1772Cut
import CriticalFK.P1772Clean
import CriticalFK.P1624Defs

/-! P1772: a window of a clean path is a route in the sense of `P1624.IsRoute`, with constant 1. The clock and the compensated sums of the
window are differences of those of the whole path; each of the two sides gives half of the time. -/
noncomputable section
open Set MeasureTheory Filter Topology
open scoped ENNReal NNReal Classical
namespace CriticalFK.P1772
open I01 S08 P1153 P966 P229 P151

variable {w : S12.SidePath} {ℓ : ℝ≥0∞}

/-- The side which jumps. -/
def sideAt (w : S12.SidePath) (u : ℝ≥0) : Fin 2 := if V w u 1 = 0 then 0 else 1

theorem Route.zero (R : Route w ℓ) (u : ℝ≥0) : V w u 0 = 0 ∨ V w u 1 = 0 := by
  rw [← jump_coord, ← jump_coord]; exact R.one u

theorem Route.side (R : Route w ℓ) (u : ℝ≥0) : EuclideanSpace.single (sideAt w u) (G w u) = V w u := by
  rw [G_eq]
  unfold sideAt
  ext a
  split_ifs with h
  · fin_cases a <;> simp [h]
  · have h0 := (R.zero u).resolve_right h
    fin_cases a <;> simp [h0]

/-- The size of a coordinate which jumps. -/
theorem Route.coord (R : Route w ℓ) {u : ℝ≥0} {a : Fin 2} (h : V w u a ≠ 0) : V w u a = G w u := by
  rw [G_eq]
  rcases R.zero u with h0 | h0 <;> fin_cases a <;> simp_all

/-- Jumps in (s,r] with size above ε. -/
def Big (w : S12.SidePath) (s r : ℝ≥0) (ε : ℝ) : Set ℝ≥0 := {u | (s < u ∧ u ≤ r) ∧ ε < |G w u|}

/-- Upward jumps in (s,r] with size above ε. -/
def Up (w : S12.SidePath) (s r : ℝ≥0) (ε : ℝ) : Set ℝ≥0 := {u | (s < u ∧ u ≤ r) ∧ ε < G w u}

theorem big_finite (w : S12.SidePath) (s r : ℝ≥0) {ε : ℝ} (hε : 0 < ε) : (Big w s r ε).Finite :=
  (finite_big w r hε).subset fun _ hu => ⟨hu.1.2, hu.2.le⟩

theorem up_card (R : Route w ℓ) {s r : ℝ≥0} (hsr : s ≤ r) {ε : ℝ} (hε : 0 < ε) : ((Up w s r ε).ncard : ℝ) =
    ∑ a : Fin 2, (((bigJumps (fun t => w t a) ε r).ncard : ℝ) - (bigJumps (fun t => w t a) ε s).ncard) := by
  have fin : ∀ a r, (bigJumps (fun t => w t a) ε r).Finite := fun a r => finite_bigJumps (coord_cadlag w a) hε r
  have part : ∀ a, ((bigJumps (fun t => w t a) ε r \ bigJumps (fun t => w t a) ε s).ncard : ℝ) =
      ((bigJumps (fun t => w t a) ε r).ncard : ℝ) - (bigJumps (fun t => w t a) ε s).ncard := fun a => by
    have hsub : bigJumps (fun t => w t a) ε s ⊆ bigJumps (fun t => w t a) ε r := fun u hu => ⟨⟨hu.1.1, hu.1.2.trans hsr⟩, hu.2⟩
    rw [ncard_sdiff hsub (fin a s), Nat.cast_sub (ncard_le_ncard hsub (fin a r))]
  have mem : ∀ a u, u ∈ bigJumps (fun t => w t a) ε r \ bigJumps (fun t => w t a) ε s ↔ (s < u ∧ u ≤ r) ∧ ε < V w u a := fun a u => by
    unfold bigJumps
    simp only [Set.mem_sdiff, mem_ofPred_eq, mem_Ioc, jump_coord]
    constructor
    · rintro ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩
      exact ⟨⟨by by_contra h5; exact h4 ⟨⟨h1, not_lt.1 h5⟩, h3⟩, h2⟩, h3⟩
    · rintro ⟨⟨h1, h2⟩, h3⟩
      exact ⟨⟨⟨zero_le.trans_lt h1, h2⟩, h3⟩, fun h => absurd h.1.2 (not_le.2 h1)⟩
  have e : Up w s r ε = (bigJumps (fun t => w t 0) ε r \ bigJumps (fun t => w t 0) ε s) ∪
      (bigJumps (fun t => w t 1) ε r \ bigJumps (fun t => w t 1) ε s) := by
    ext u
    rw [mem_union, mem, mem, ← and_or_left]
    refine and_congr_right fun _ => ?_
    rw [G_eq]
    rcases R.zero u with h | h <;> rw [h]
    · simp [not_lt.2 hε.le]
    · simp [not_lt.2 hε.le]
  have hd : Disjoint (bigJumps (fun t => w t 0) ε r \ bigJumps (fun t => w t 0) ε s)
      (bigJumps (fun t => w t 1) ε r \ bigJumps (fun t => w t 1) ε s) := by
    refine disjoint_left.2 fun u h1 h2 => ?_
    have h1 := ((mem 0 u).1 h1).2
    have h2 := ((mem 1 u).1 h2).2
    rcases R.zero u with h | h
    · rw [h] at h1; linarith
    · rw [h] at h2; linarith
  rw [e, ncard_union_eq hd ((fin 0 r).sdiff) ((fin 1 r).sdiff), Nat.cast_add, part, part, Fin.sum_univ_two]

/-- **The clock of a window.** -/
theorem up_clock (R : Route w ℓ) {s r : ℝ≥0} (hsr : s ≤ r) (hr : (r : ℝ≥0∞) < ℓ) :
    Tendsto (fun ε : ℝ => ε * ((Up w s r ε).ncard : ℝ)) (𝓝[>] 0) (𝓝 (r - s : ℝ)) := by
  have one : ∀ a : Fin 2, ∀ u ≤ r, Tendsto (fun ε : ℝ => 2 * ε * ((bigJumps (fun t => w t a) ε u).ncard : ℝ)) (𝓝[>] 0) (𝓝 (u : ℝ)) :=
    fun a u hu => (R.clean r hr a).2.tendsto_at hu
  have h : Tendsto (fun ε : ℝ => ∑ a : Fin 2, (1 / 2 * (2 * ε * ((bigJumps (fun t => w t a) ε r).ncard : ℝ)) -
      1 / 2 * (2 * ε * ((bigJumps (fun t => w t a) ε s).ncard : ℝ)))) (𝓝[>] 0) (𝓝 (∑ a : Fin 2, (1 / 2 * (r : ℝ) - 1 / 2 * s))) :=
    tendsto_finsetSum _ fun a _ => ((one a r le_rfl).const_mul _).sub ((one a s hsr).const_mul _)
  have e : (∑ a : Fin 2, (1 / 2 * (r : ℝ) - 1 / 2 * s)) = r - s := by rw [Fin.sum_univ_two]; ring
  rw [e] at h
  refine h.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with ε hε
  rw [up_card R hsr hε, Fin.sum_univ_two, Fin.sum_univ_two]
  ring

theorem big_sum (R : Route w ℓ) {s r : ℝ≥0} (hsr : s ≤ r) {ε : ℝ} (hε : 0 < ε) (a : Fin 2) :
    (∑ᶠ u ∈ Big w s r ε, V w u) a = largeSum (fun t => w t a) ε r - largeSum (fun t => w t a) ε s := by
  have fin : ∀ r, (largeJumps (fun t => w t a) ε r).Finite := fun r => finite_largeJumps (coord_cadlag w a) hε r
  have hsub : largeJumps (fun t => w t a) ε s ⊆ largeJumps (fun t => w t a) ε r := fun u hu => ⟨⟨hu.1.1, hu.1.2.trans hsr⟩, hu.2⟩
  have mem : ∀ u, u ∈ largeJumps (fun t => w t a) ε r \ largeJumps (fun t => w t a) ε s ↔ (s < u ∧ u ≤ r) ∧ ε < |V w u a| := fun u => by
    unfold largeJumps
    simp only [Set.mem_sdiff, mem_ofPred_eq, mem_Ioc, jump_coord]
    constructor
    · rintro ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩
      exact ⟨⟨by by_contra h5; exact h4 ⟨⟨h1, not_lt.1 h5⟩, h3⟩, h2⟩, h3⟩
    · rintro ⟨⟨h1, h2⟩, h3⟩
      exact ⟨⟨⟨zero_le.trans_lt h1, h2⟩, h3⟩, fun h => absurd h.1.2 (not_le.2 h1)⟩
  have h1 : largeSum (fun t => w t a) ε r - largeSum (fun t => w t a) ε s =
      ∑ᶠ u ∈ largeJumps (fun t => w t a) ε r \ largeJumps (fun t => w t a) ε s, V w u a := by
    unfold largeSum
    rw [← finsum_mem_inter_add_sdiff (largeJumps (fun t => w t a) ε s) (s := largeJumps (fun t => w t a) ε r) (fin r),
      inter_eq_self_of_subset_right hsub, add_sub_cancel_left]
    exact finsum_mem_congr rfl fun u _ => jump_coord w u a
  let φ : E2 →+ ℝ := { toFun := fun z => z a, map_zero' := rfl, map_add' := fun _ _ => rfl }
  have h2 : (∑ᶠ u ∈ Big w s r ε, V w u) a = ∑ᶠ u ∈ Big w s r ε, V w u a := φ.map_finsum_mem (fun u => V w u) (big_finite w s r hε)
  rw [h1, h2]
  refine finsum_mem_inter_support_eq' _ _ _ fun u hu => ?_
  have hu : V w u a ≠ 0 := hu
  rw [mem, R.coord hu]
  rfl

/-- **The compensated sum of a window.** -/
theorem big_limit (R : Route w ℓ) {s r : ℝ≥0} (hsr : s ≤ r) (hr : (r : ℝ≥0∞) < ℓ) :
    Tendsto (fun ε : ℝ => ∑ᶠ u ∈ Big w s r ε, V w u) (𝓝[>] 0) (𝓝 (w r - w s)) := by
  have one : ∀ a : Fin 2, ∀ u ≤ r, Tendsto (fun ε : ℝ => largeSum (fun t => w t a) ε u) (𝓝[>] 0) (𝓝 (w u a - w 0 a)) := fun a u hu => by
    refine Metric.tendsto_nhds.2 fun η hη => ((R.clean r hr a).1 η hη).mono fun δ hδ => ?_
    rw [dist_comm, Real.dist_eq]; exact hδ u hu
  have h : Tendsto (fun ε : ℝ => (WithLp.toLp 2 fun a => (∑ᶠ u ∈ Big w s r ε, V w u) a : E2)) (𝓝[>] 0) (𝓝 (WithLp.toLp 2 fun a => (w r - w s) a)) := by
    refine ((PiLp.continuous_toLp 2 _).tendsto _).comp (tendsto_pi_nhds.2 fun a => ?_)
    have h1 := (one a r le_rfl).sub (one a s hsr)
    have e : w r a - w 0 a - (w s a - w 0 a) = (w r - w s) a := by rw [PiLp.sub_apply]; ring
    rw [e] at h1
    refine h1.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with ε hε using (big_sum R hsr hε a).symm
  exact h

/-- **A window of a clean path is a route.** -/
theorem window_route (R : Route w ℓ) {s t : ℝ≥0} (hst : s < t) (ht : (t : ℝ≥0∞) ≤ ℓ)
    (dense : ∀ u τ : ℝ≥0, u < τ → τ ≤ t → ∃ σ ∈ Ioo u τ, G w σ ≠ 0) (ties : ∀ σ τ, G w σ ≠ 0 → |G w σ| = |G w τ| → σ = τ)
    {own : Set ℕ} {pos : ℕ → Prop} {p : ℕ → ℝ} {T : ℕ → ℝ≥0}
    (hT : ∀ k ∈ own, (s < T k ∧ T k < t) ∧ G w (T k) ≠ 0 ∧ p k = |G w (T k)| ∧ (pos k ↔ 0 < G w (T k))) (inj : InjOn T own)
    (all : ∀ τ, s < τ → τ < t → G w τ ≠ 0 → ∃ k ∈ own, T k = τ) :
    P1624.IsRoute 1 own pos p (t - s) (cutPath w s t) (fun k => T k - s) (fun k => sideAt w (T k)) := by
  have sg : ∀ k ∈ own, P1624.signed (pos k) (p k) = G w (T k) := fun k hk => by
    obtain ⟨-, h0, h1, h2⟩ := hT k hk
    unfold P1624.signed
    split_ifs with h
    · rw [h1, abs_of_pos (h2.1 h)]
    · rw [h1, abs_of_nonpos (not_lt.1 fun h' => h (h2.2 h')), neg_neg]
  have vec : ∀ k ∈ own, EuclideanSpace.single (sideAt w (T k)) (P1624.signed (pos k) (p k)) = V w (T k) := fun k hk => by
    rw [sg k hk, R.side]
  have back : ∀ k ∈ own, s + (T k - s) = T k := fun k hk => add_tsub_cancel_of_le (hT k hk).1.1.le
  have le_iff : ∀ k ∈ own, ∀ l ∈ own, T l - s ≤ T k - s ↔ T l ≤ T k := fun k hk l hl => by
    rw [tsub_le_tsub_iff_right (hT k hk).1.1.le]
  have life : ∀ k ∈ own, ((T k : ℝ≥0) : ℝ≥0∞) < ℓ := fun k hk => (ENNReal.coe_lt_coe.2 (hT k hk).1.2).trans_le ht
  have val : ∀ k ∈ own, cutPath w s t (T k - s) = w (T k) - w s := fun k hk => by
    rw [cut_in (by rw [back k hk]; exact (hT k hk).1.2), back k hk]
  have start : cutPath w s t 0 = 0 := by rw [cut_in (by rwa [add_zero]), add_zero, sub_self]
  refine ⟨fun k hk => ?_, fun k hk l hl h => ?_, fun k hk => ?_, fun u hu e he => ?_, fun k hk => ?_, fun k hk => ?_, fun k hk => ?_, fun u hu => ?_, fun _ => ?_⟩
  · rw [(hT k hk).2.2.1]; exact abs_pos.2 (hT k hk).2.1
  · refine inj hk hl (ties _ _ (hT k hk).2.1 ?_)
    rw [← (hT k hk).2.2.1, ← (hT l hl).2.2.1]; exact h
  · exact ⟨tsub_pos_of_lt (hT k hk).1.1, (tsub_lt_tsub_iff_right (hT k hk).1.1.le).2 (hT k hk).1.2⟩
  · have h1 : s + u < t := by rw [add_comm]; exact lt_tsub_iff_right.1 hu
    obtain ⟨τ, ⟨h2, h3⟩, h4⟩ := dense (s + u) (min (s + e) t) (lt_min (add_lt_add_right he s) h1) (min_le_right _ _)
    have h5 : s < τ := le_self_add.trans_lt h2
    obtain ⟨k, hk, rfl⟩ := all τ h5 (h3.trans_le (min_le_right _ _)) h4
    refine ⟨k, hk, lt_tsub_iff_left.2 h2, ?_⟩
    rw [tsub_lt_iff_left h5.le]
    exact h3.trans_le (min_le_left _ _)
  · rw [vec k hk, val k hk]
    have h1 := cut_left (w := w) (s := s) (t := t) (u := T k - s) (by rw [back k hk]; exact (hT k hk).1.2.le)
    rw [back k hk] at h1
    have e : w (T k) - w s - V w (T k) = lft w (T k) - w s := by unfold V; abel
    rw [e]; exact h1
  · have h1 := up_clock R (hT k hk).1.1.le (life k hk)
    rw [NNReal.coe_sub (hT k hk).1.1.le]
    refine h1.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with ε hε
    have hε : 0 < ε := hε
    rw [one_mul]
    congr 2
    have e : Up w s (T k) ε = T '' {l | l ∈ own ∧ pos l ∧ T l - s ≤ T k - s ∧ ε < p l} := by
      ext u
      constructor
      · rintro ⟨⟨h2, h3⟩, h4⟩
        obtain ⟨l, hl, rfl⟩ := all u h2 (h3.trans_lt (hT k hk).1.2) (hε.trans h4).ne'
        obtain ⟨-, -, h5, h6⟩ := hT l hl
        exact ⟨l, ⟨hl, h6.2 (hε.trans h4), (le_iff k hk l hl).2 h3, by rw [h5]; exact h4.trans_le (le_abs_self _)⟩, rfl⟩
      · rintro ⟨l, ⟨hl, h2, h3, h4⟩, rfl⟩
        obtain ⟨h5, -, h6, h7⟩ := hT l hl
        rw [h6, abs_of_pos (h7.1 h2)] at h4
        exact ⟨⟨h5.1, (le_iff k hk l hl).1 h3⟩, h4⟩
    rw [e, (inj.mono fun l hl => hl.1 : InjOn T {l | l ∈ own ∧ pos l ∧ T l - s ≤ T k - s ∧ ε < p l}).ncard_image]
  · have h1 := big_limit R (hT k hk).1.1.le (life k hk)
    rw [val k hk, start, sub_zero]
    refine h1.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with ε hε
    have hε : 0 < ε := hε
    have e : Big w s (T k) ε = T '' {l | l ∈ own ∧ T l - s ≤ T k - s ∧ ε < p l} := by
      ext u
      constructor
      · rintro ⟨⟨h2, h3⟩, h4⟩
        obtain ⟨l, hl, rfl⟩ := all u h2 (h3.trans_lt (hT k hk).1.2) (abs_pos.1 (hε.trans h4))
        exact ⟨l, ⟨hl, (le_iff k hk l hl).2 h3, by rw [(hT l hl).2.2.1]; exact h4⟩, rfl⟩
      · rintro ⟨l, ⟨hl, h3, h4⟩, rfl⟩
        obtain ⟨h5, -, h6, -⟩ := hT l hl
        rw [h6] at h4
        exact ⟨⟨h5.1, (le_iff k hk l hl).1 h3⟩, h4⟩
    rw [e, finsum_mem_image (inj.mono fun l hl => hl.1)]
    exact finsum_mem_congr rfl fun l hl => (vec l hl.1).symm
  · rw [cut_out (tsub_le_iff_left.1 hu), cut_out (add_tsub_cancel_of_le hst.le).ge]
  · have e : s + (t - s) = t := add_tsub_cancel_of_le hst.le
    have h1 := cut_left (w := w) (s := s) (t := t) (u := t - s) e.le
    rw [cut_out e.ge]
    rwa [e] at h1

end CriticalFK.P1772
#print axioms CriticalFK.P1772.window_route
