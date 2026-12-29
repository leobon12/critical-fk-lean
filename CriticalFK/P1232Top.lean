import CriticalFK.P1232Root

/-! P1232: all numbers at the root. -/
noncomputable section
open Set Filter Topology MeasureTheory
open scoped ENNReal NNReal Classical
namespace CriticalFK.P1232
open I01 S08 S48 P656 P658 P842 P909

variable {Ω Z : Type} [MeasurableSpace Ω] [MeasurableSpace Z] {T : TreeSpace Ω}
  {Φ : FanSpace T Z} {M : Master T} {d : ℕ} {X : ℕ → FanInput} {w : ℕ → Window} {z : Z} {A : ℕ → Tapes} {ν : ℕ → M.N}

/-- Finitely many labels at a time. -/
theorem eventually_labels {P : ℕ → ℕ → Prop} (h : ∀ j, ∀ᶠ n in atTop, P n j) (ε : ℝ) : ∀ᶠ n in atTop, ∀ j : ℕ, (j : ℝ) < 1 / ε → P n j := by
  have h1 : ∀ᶠ n in atTop, ∀ j ∈ Finset.range ⌈1 / ε⌉₊, P n j := (Filter.eventually_all_finset _).2 fun j _ => h j
  exact h1.mono fun n hn j hj => hn j (Finset.mem_range.2 (Nat.lt_ceil.2 hj))

theorem Setup.start_iff (h : Setup Φ M d X w z A ν) (n : ℕ) : (w n).isNone = Φ.start.isNone := by
  have h1 := h.fits n
  cases hw : w n with
  | none => rw [hw] at h1; rw [show Φ.start = none from h1]; rfl
  | some q =>
    rw [hw] at h1
    obtain ⟨-, -, p, hp, -⟩ := h1
    rw [hp]; rfl

/-- Two slots one after the other on the circle. -/
theorem place_sum {k s σ : ℕ} (hk : 0 < k) (hs : s < k) (hσ : σ < k) {m q δ : ℝ} (hm : m ∈ Ioo (0 : ℝ) 1) (hq : q ∈ Ioo (0 : ℝ) 1)
    (h1 : |(s : ℝ) / k - m| < δ) (h2 : |(σ : ℝ) / k - q| < δ) (hd : 2 * δ ≤ |q + m - 1|) :
    |(((s + σ) % k : ℕ) : ℝ) / k - Int.fract (m + q)| < 2 * δ := by
  have hk' : (0 : ℝ) < k := by exact_mod_cast hk
  have e : ((s + σ : ℕ) : ℝ) / k = s / k + σ / k := by push_cast; ring
  rw [abs_lt] at h1 h2
  rcases le_total 0 (q + m - 1) with h | h
  · rw [abs_of_nonneg h] at hd
    have h3 : k ≤ s + σ := by
      have h5 : (1 : ℝ) ≤ ((s + σ : ℕ) : ℝ) / k := by rw [e]; linarith [h1.1, h2.1]
      rw [le_div_iff₀ hk', one_mul] at h5
      exact_mod_cast h5
    have h4 : (s + σ) % k = s + σ - k := by rw [Nat.mod_eq_sub_mod h3, Nat.mod_eq_of_lt (by omega)]
    have h6 : Int.fract (m + q) = m + q - 1 := by
      rw [Int.fract_eq_iff]
      exact ⟨by linarith, by linarith [hm.2, hq.2], 1, by push_cast; ring⟩
    rw [h4, h6, Nat.cast_sub h3, sub_div, e, div_self hk'.ne', abs_lt]
    constructor <;> linarith [h1.1, h1.2, h2.1, h2.2]
  · rw [abs_of_nonpos h] at hd
    have h3 : s + σ < k := by
      have h5 : ((s + σ : ℕ) : ℝ) / k < 1 := by rw [e]; linarith [h1.2, h2.2]
      rw [div_lt_iff₀ hk', one_mul] at h5
      exact_mod_cast h5
    have hδ : 0 < δ := by linarith [h1.1, h1.2]
    have h6 : Int.fract (m + q) = m + q := Int.fract_eq_self.2 ⟨by linarith [hm.1, hq.1], by linarith⟩
    rw [Nat.mod_eq_of_lt h3, h6, e, abs_lt]
    constructor <;> linarith [h1.1, h1.2, h2.1, h2.2]

theorem slot_close {k : ℕ} (hk : 0 < k) {u m δ : ℝ} (hu : u ∈ Ico (0 : ℝ) 1) (h : |u - m| < δ) (hk' : 1 / (k : ℝ) < δ) :
    |(slot k u : ℝ) / k - m| < 2 * δ := by
  obtain ⟨h1, h2⟩ := slot_near hk hu
  rw [abs_lt] at h ⊢
  constructor <;> linarith [h.1, h.2]

theorem Setup.mesh (h : Setup Φ M d X w z A ν) {δ : ℝ} (hδ : 0 < δ) : ∀ᶠ n in atTop, 1 / ((X n).1.1 : ℝ) < δ :=
  (tendsto_one_div_atTop_nhds_zero_nat.comp h.root.size).eventually_lt_const hδ

/-- The entry `j` of the root list and its place on the rim. -/
theorem Setup.root_entry (h : Setup Φ M d X w z A ν) (j : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n in atTop, ∀ J, joinedDisk (X n).1.2 = some J → EntryNear Φ ε (seeded J (X n).2) (startCaller J (X n).2 (w n)) z [] j := by
  have hd := abs_pos.2 (sub_ne_zero.2 (h.turn j))
  obtain ⟨δ, hδ, h3, h4⟩ : ∃ δ > 0, 4 * δ < ε ∧ 4 * δ ≤ |Φ.marks z [] 0 + Φ.marks z [] (j + 1) - 1| :=
    ⟨min ε |Φ.marks z [] 0 + Φ.marks z [] (j + 1) - 1| / 8, by have := lt_min hε hd; positivity,
      by have := min_le_left ε |Φ.marks z [] 0 + Φ.marks z [] (j + 1) - 1|; linarith,
      by have := min_le_right ε |Φ.marks z [] 0 + Φ.marks z [] (j + 1) - 1|; have := lt_min hε hd; linarith⟩
  filter_upwards [h.root_target j hδ, h.root.source δ hδ, h.mesh hδ, h.root.fit] with n h5 h6 h7 hf J hJ hstart
  have hk : 0 < (X n).1.1 := by have := hf.1; omega
  obtain ⟨t, h8, h9, h10⟩ := start_entry J (X n).2 (w n) hk j
  have hin := hstart (start_std Φ.start).1
  refine ⟨t, h8, ?_⟩
  have hrim : Φ.rim z [] = startRim Φ.start := rfl
  have he : entryAt Φ z [] j = Φ.marks z [] (j + 1) := by unfold entryAt; rw [hrim, (start_std Φ.start).1]
  rw [hrim, ite_eq_left hin]
  refine ⟨by rw [start_disk]; exact h9, ?_⟩
  rw [start_disk]
  change |(J.interior.boundary.idxOf t : ℝ) / (X n).1.1 - _| < ε
  have hslot := slot_close hk (((h.good n).1).2 (2, J.interior.key, j)) (h5 J hJ) h7
  change |(slot (X n).1.1 (targetSeed (X n).2 J.interior.key j) : ℝ) / _ - _| < _ at hslot
  have hnone := h.start_iff n
  cases hw : w n with
  | none =>
    rw [hw] at hnone h10
    have hs0 : Φ.start = none := Option.isNone_iff_eq_none.1 hnone.symm
    have hfresh : Φ.Fresh z [] := ⟨by rw [hrim, (start_std Φ.start).1], fun _ => hs0⟩
    unfold placeAt
    rw [ite_eq_left hfresh, he]
    rw [rich_eq hJ] at h6
    have hσ : (startCaller J (X n).2 none).sourceIndex = slot (X n).1.1 (sourceSeed (X n).2 J.interior.key) := rfl
    have hsrc := slot_close hk (((h.good n).1).2 (1, J.interior.key, 0)) h6 h7
    change |(slot (X n).1.1 (sourceSeed (X n).2 J.interior.key) : ℝ) / _ - _| < _ at hsrc
    have hs1 := P957.slot_lt hk (targetSeed (X n).2 J.interior.key j)
    have hs2 := P957.slot_lt hk (sourceSeed (X n).2 J.interior.key)
    have hlen : J.interior.boundary.length = (X n).1.1 := boundary_length _
    have hidx : J.interior.boundary.idxOf t = (slot (X n).1.1 (targetSeed (X n).2 J.interior.key j) +
        slot (X n).1.1 (sourceSeed (X n).2 J.interior.key)) % (X n).1.1 := by
      refine idx_of (boundary_nodup _ (interior_inj J)) ?_
      have h11 := List.getElem?_idxOf (List.mem_rotate (n := (startCaller J (X n).2 none).sourceIndex).2 h9)
      rw [h10, List.getElem?_rotate (by omega), hσ, hlen] at h11
      exact h11
    rw [hidx]
    have := place_sum hk hs1 hs2 (h.reg.2.2.2.2.1 [] (j + 1)) (h.reg.2.2.2.2.1 [] 0) hslot hsrc (by linarith)
    linarith
  | some q =>
    rw [hw] at hnone h10
    have hs0 : Φ.start ≠ none := fun h0 => by rw [h0] at hnone; exact absurd hnone (by simp)
    have hfresh : ¬ Φ.Fresh z [] := fun h0 => hs0 (h0.2 rfl)
    unfold placeAt
    rw [ite_eq_right hfresh, he, hrim]
    have e : (startRim Φ.start).own (Φ.marks z [] (j + 1)) = Φ.marks z [] (j + 1) := by
      unfold Rim.own; rw [(start_std Φ.start).2.1, (start_std Φ.start).2.2]; ring
    rw [show (startCaller J (X n).2 (some q)).sourceIndex = 0 from rfl, List.rotate_zero] at h10
    rw [e, h10]
    linarith

/-- **The root.** -/
theorem Setup.top (h : Setup Φ M d X w z A ν) {ε : ℝ} (hε : 0 < ε) (p : Prop) :
    ∀ᶠ n in atTop, ∃ J, joinedDisk (X n).1.2 = some J ∧ ∃ c, fanFrom J (X n).2 (w n) [] = some c ∧
      Numbers Φ ε (X n).1.1 (seeded J (X n).2) c z [] p := by
  filter_upwards [eventually_labels (fun j => h.root_target j hε) ε, eventually_labels (fun j => h.root_entry j hε) ε, h.root.fit,
    h.root.source ε hε, h.root.path ε hε] with n h1 h2 hf h3 h4
  obtain ⟨hg, hraw, hdense⟩ := h.good n
  obtain ⟨J, hJ⟩ := exists_cap hf hg hraw hdense
  have hk : ((X n).1.1 : ℝ) ≠ 0 := by have := hf.1; exact_mod_cast (by omega : (X n).1.1 ≠ 0)
  have hrim : Φ.rim z [] = startRim Φ.start := rfl
  rw [rich_eq hJ] at h3 h4
  refine ⟨J, hJ, _, rfl, ?_, ?_, ?_, fun h0 => absurd rfl h0, ?_, fun j hj => ?_, fun j hj => h2 j hj J hJ, fun _ => ?_⟩
  · rw [start_disk]
    change |((X n).1.1 : ℝ) / (X n).1.1 - 1| < ε
    rw [div_self hk]; simpa using hε
  · rw [start_fresh, h.start_iff n]
    unfold FanSpace.Fresh
    rw [hrim, (start_std Φ.start).1]
    cases Φ.start <;> simp
  · have : (startCaller J (X n).2 (w n)).positive = (w n).isNone := by cases w n <;> rfl
    rw [this, h.start_iff n]; rfl
  · rw [start_disk]; exact h3
  · rw [start_pool, hrim, (start_std Φ.start).1]; exact h1 j hj J hJ
  · rw [start_disk]; exact h4

/-- Finally an entry in the start window is eligible at the root. -/
theorem Setup.root_open (h : Setup Φ M d X w z A ν) {j : ℕ} (hj : Φ.marks z [] (j + 1) ∈ Ioo (startRim Φ.start).lo (startRim Φ.start).hi) :
    ∀ᶠ n in atTop, ∀ J, joinedDisk (X n).1.2 = some J → Open J (X n).2 (w n) j := by
  obtain ⟨δ, hδ, h3, h4⟩ : ∃ δ > 0, 4 * δ ≤ Φ.marks z [] (j + 1) - (startRim Φ.start).lo ∧ 4 * δ ≤ (startRim Φ.start).hi - Φ.marks z [] (j + 1) :=
    ⟨min (Φ.marks z [] (j + 1) - (startRim Φ.start).lo) ((startRim Φ.start).hi - Φ.marks z [] (j + 1)) / 4,
      by have := lt_min (sub_pos.2 hj.1) (sub_pos.2 hj.2); positivity,
      by have := min_le_left (Φ.marks z [] (j + 1) - (startRim Φ.start).lo) ((startRim Φ.start).hi - Φ.marks z [] (j + 1)); linarith,
      by have := min_le_right (Φ.marks z [] (j + 1) - (startRim Φ.start).lo) ((startRim Φ.start).hi - Φ.marks z [] (j + 1)); linarith⟩
  filter_upwards [h.root_target j hδ, h.mesh hδ, h.root.fit, tendsto_one_div_add_atTop_nhds_zero_nat.eventually_lt_const hδ]
    with n h5 h6 hf h7 J hJ
  have hk : 0 < (X n).1.1 := by have := hf.1; omega
  have hk' : (0 : ℝ) < (X n).1.1 := by exact_mod_cast hk
  have hfit := h.fits n
  cases hw : w n with
  | none =>
    obtain ⟨t, h8, h9, -⟩ := start_entry J (X n).2 none hk j
    exact ⟨t, h8, h9⟩
  | some q =>
    rw [hw] at hfit
    obtain ⟨-, -, p, hp, h8, h9⟩ := hfit
    rw [hp] at h3 h4
    change 4 * δ ≤ _ - p.1 at h3
    change 4 * δ ≤ p.2 - _ at h4
    obtain ⟨h10, h11⟩ := slot_near hk (((h.good n).1).2 (2, J.interior.key, j))
    change (slot _ (targetSeed (X n).2 J.interior.key j) : ℝ) / _ ≤ targetSeed (X n).2 J.interior.key j at h10
    change targetSeed (X n).2 J.interior.key j < (slot _ (targetSeed (X n).2 J.interior.key j) : ℝ) / _ + _ at h11
    have h12 := abs_lt.1 (h5 J hJ)
    rw [abs_lt] at h8 h9
    refine (P1232.open_iff J (X n).2 hk q.1 q.2 j).2 ⟨?_, ?_⟩
    · have : (q.1 : ℝ) / (X n).1.1 ≤ slot (X n).1.1 (targetSeed (X n).2 J.interior.key j) / (X n).1.1 := by linarith [h8.2, h12.1]
      rw [div_le_div_iff_of_pos_right hk'] at this
      exact_mod_cast this
    · have : (slot (X n).1.1 (targetSeed (X n).2 J.interior.key j) : ℝ) / (X n).1.1 < q.2 / (X n).1.1 := by linarith [h9.1, h12.2]
      rw [div_lt_div_iff_of_pos_right hk'] at this
      exact_mod_cast this

end CriticalFK.P1232
#print axioms CriticalFK.P1232.Setup.top
#print axioms CriticalFK.P1232.Setup.root_open
