import CriticalFK.P421Windows
import CriticalFK.S22DefsIntegrationWeights
import CriticalFK.P582Shell

/-! The integer geometry of a valid plan: end points of windows, cores and chunks,
and their nesting (U11.5a), with room for the last move of an interval. -/
noncomputable section
open scoped Classical
namespace CriticalFK.P582
open S22

variable {n e k w f H : ℕ} (p : IntegrationPlan n e k w f H)

abbrev rad (i : Fin w) : ℝ := p.scales.r (p.tests i).level
abbrev inn (i : Fin w) : ℝ := p.scales.r ((p.tests i).level + 1)
abbrev mid (i : Fin w) : ℤ := p.equalities.leaves.time (p.tests i).center

/-- End points of one window and of its core. -/
structure Win (i : Fin w) (wl cl cr wr : ℕ) : Prop where
  h1 : wl ≤ cl
  h2 : cl ≤ cr
  h3 : cr ≤ wr
  h4 : wr ≤ H
  win : ∀ q : ℤ, q ∈ p.window i ↔ (wl : ℤ) ≤ q ∧ q ≤ wr
  core : ∀ q : ℤ, q ∈ p.core i ↔ (cl : ℤ) ≤ q ∧ q ≤ cr
  len : Lengths (rad p i) (p.tests i).bits (wr - cr) (cl - wl)
  coreLen : ((cr - cl : ℕ) : ℝ) ≤ 9 * inn p i
  anchor0 : shellAnchor (mid p i) (inn p i) 0 = cr
  anchor1 : ∀ b ∈ (p.tests i).bits, b.1 ≠ 0 → shellAnchor (mid p i) (inn p i) 1 = cl
  near : ∀ q : ℤ, 0 ≤ q → |(q : ℝ) - mid p i| ≤ 2 * inn p i → (cl : ℤ) ≤ q ∧ q + 1 ≤ cr
  small : ∀ q : ℤ, (wl : ℤ) ≤ q → q ≤ wr → |(q : ℝ) - mid p i| ≤ rad p i

variable {p} {r₀ κ : ℝ}

theorem inn_large (hv : p.Valid r₀ κ) (i : Fin w) : r₀ ≤ inn p i :=
  (hv.2.1 _ (by have := (hv.2.2.2.2.2.2.1 i).1; omega)).1

theorem rad_ge (hv : p.Valid r₀ κ) (h0 : 64 ≤ r₀) (i : Fin w) : 64 * inn p i ≤ rad p i := by
  have h := P421.scale_step p.scales (by have := hv.1; omega) (p.tests i).level
  have h1 := inn_large hv i
  have h2 : (64 : ℝ) ≤ p.scales.R := by exact_mod_cast hv.1
  change _ ≤ p.scales.r _
  rw [h]
  exact mul_le_mul_of_nonneg_right h2 (by linarith)

theorem tiny (hv : p.Valid r₀ κ) (h0 : 64 ≤ r₀) (i : Fin w) :
    rad p i / (p.scales.R : ℝ) ^ 4 ≤ inn p i :=
  (P421.scale_bounds p.scales _ hv.1 (by linarith [inn_large hv i])).2.2

theorem win_exists (hv : p.Valid r₀ κ) (h0 : 64 ≤ r₀) (i : Fin w) :
    ∃ wl cl cr wr, Win p i wl cl cr wr := by
  have hr := inn_large hv i
  have hR := rad_ge hv h0 i
  obtain ⟨-, -, hq, hf0, hfb, -⟩ := hv.2.2.2.2.2.2.1 i
  set c : ℤ := mid p i with hc
  set r : ℝ := rad p i with hrr
  set r' : ℝ := inn p i with hr'
  have hwin (q : ℤ) : q ∈ p.window i ↔ (c : ℝ) - r ≤ q ∧ (q : ℝ) ≤ c + r ∧
      ((p.tests i).forward = true → 0 ≤ q) := P421.mem_testWindow _ _ _ _
  have hcore (q : ℤ) : q ∈ p.core i ↔ (c : ℝ) - 4 * r' ≤ q ∧ (q : ℝ) ≤ c + 4 * r' ∧
      ((p.tests i).forward = true → 0 ≤ q) := P421.mem_testWindow _ _ _ _
  have a1 := Int.floor_le ((c : ℝ) + r)
  have a2 := Int.lt_floor_add_one ((c : ℝ) + r)
  have a3 := Int.floor_le ((c : ℝ) + 4 * r')
  have a4 := Int.lt_floor_add_one ((c : ℝ) + 4 * r')
  have b1 := Int.le_ceil ((c : ℝ) - r)
  have b2 := Int.ceil_lt_add_one ((c : ℝ) - r)
  have b3 := Int.le_ceil ((c : ℝ) - 4 * r')
  have b4 := Int.ceil_lt_add_one ((c : ℝ) - 4 * r')
  have hcin : c ∈ p.window i := (hwin c).mpr ⟨by linarith, by linarith, fun h => (hf0 h).ge⟩
  have hc0 := (hq c hcin).1
  have hc0' : (0 : ℝ) ≤ c := by exact_mod_cast hc0
  have hwr0 : 0 ≤ ⌊(c : ℝ) + r⌋ := Int.floor_nonneg.mpr (by linarith)
  have hcr0 : 0 ≤ ⌊(c : ℝ) + 4 * r'⌋ := Int.floor_nonneg.mpr (by linarith)
  have hwrH : ⌊(c : ℝ) + r⌋ ≤ H :=
    (hq _ ((hwin _).mpr ⟨by linarith, a1, fun _ => hwr0⟩)).2
  have hcw : ⌊(c : ℝ) + 4 * r'⌋ ≤ ⌊(c : ℝ) + r⌋ := Int.floor_le_floor (by linarith)
  obtain ⟨wr, hwr⟩ := Int.eq_ofNat_of_zero_le hwr0
  obtain ⟨cr, hcr⟩ := Int.eq_ofNat_of_zero_le hcr0
  rw [hwr] at a1 a2 hwrH hcw
  rw [hcr] at a3 a4 hcw
  push_cast at a1 a2 a3 a4
  have hcw' : cr ≤ wr := by exact_mod_cast hcw
  have hcwr : (cr : ℝ) ≤ wr := by exact_mod_cast hcw'
  by_cases hfw : (p.tests i).forward = true
  · have hc00 : c = 0 := hf0 hfw
    have hcz : (c : ℝ) = 0 := by exact_mod_cast hc00
    refine ⟨0, 0, cr, wr, ⟨le_rfl, Nat.zero_le _, hcw', by exact_mod_cast hwrH, fun q => ?_,
      fun q => ?_, ⟨⟨?_, ?_⟩, .inr ⟨rfl, hfb hfw⟩⟩, ?_, ?_, fun b hb h => absurd (hfb hfw b hb) h,
      fun q hq0 h => ?_, fun q h1 h2 => ?_⟩⟩
    · rw [hwin, ← hwr, Int.le_floor]
      constructor
      · rintro ⟨h1, h2, h3⟩; exact ⟨by simpa using h3 hfw, h2⟩
      · rintro ⟨h1, h2⟩
        have h1' : (0 : ℝ) ≤ q := by exact_mod_cast h1
        exact ⟨by linarith, h2, fun _ => by simpa using h1⟩
    · rw [hcore, ← hcr, Int.le_floor]
      constructor
      · rintro ⟨h1, h2, h3⟩; exact ⟨by simpa using h3 hfw, h2⟩
      · rintro ⟨h1, h2⟩
        have h1' : (0 : ℝ) ≤ q := by exact_mod_cast h1
        exact ⟨by linarith, h2, fun _ => by simpa using h1⟩
    · rw [Nat.cast_sub hcw']; linarith
    · rw [Nat.cast_sub hcw']; linarith
    · rw [Nat.sub_zero]; linarith
    · simpa [shellAnchor] using hcr
    · refine ⟨by simpa using hq0, ?_⟩
      have := (abs_le.mp h).2
      have h3 : (q : ℝ) + 1 < cr + 1 := by linarith
      have h4 : q + 1 < (cr : ℤ) + 1 := by exact_mod_cast h3
      omega
    · have h1' : (0 : ℝ) ≤ q := by exact_mod_cast h1
      have h2' : (q : ℝ) ≤ wr := by exact_mod_cast h2
      exact abs_le.mpr ⟨by linarith, by linarith⟩
  · have hwl0 : 0 ≤ ⌈(c : ℝ) - r⌉ :=
      (hq _ ((hwin _).mpr ⟨b1, by linarith, fun h => absurd h hfw⟩)).1
    have hlc : ⌈(c : ℝ) - r⌉ ≤ ⌈(c : ℝ) - 4 * r'⌉ := Int.ceil_le_ceil (by linarith)
    obtain ⟨wl, hwl⟩ := Int.eq_ofNat_of_zero_le hwl0
    obtain ⟨cl, hcl⟩ := Int.eq_ofNat_of_zero_le (hwl0.trans hlc)
    rw [hwl] at b1 b2 hlc
    rw [hcl] at b3 b4 hlc
    push_cast at b1 b2 b3 b4
    have hlc' : wl ≤ cl := by exact_mod_cast hlc
    have hlcr : (wl : ℝ) ≤ cl := by exact_mod_cast hlc'
    have hcc : cl ≤ cr := by
      have : (cl : ℝ) ≤ cr := by linarith
      exact_mod_cast this
    refine ⟨wl, cl, cr, wr, ⟨hlc', hcc, hcw', by exact_mod_cast hwrH, fun q => ?_,
      fun q => ?_, ⟨⟨?_, ?_⟩, .inl ⟨?_, ?_⟩⟩, ?_, ?_, fun _ _ _ => ?_,
      fun q hq0 h => ?_, fun q h1 h2 => ?_⟩⟩
    · rw [hwin, ← hwr, ← hwl, Int.le_floor, Int.ceil_le]
      simp [hfw]
    · rw [hcore, ← hcr, ← hcl, Int.le_floor, Int.ceil_le]
      simp [hfw]
    · rw [Nat.cast_sub hcw']; linarith
    · rw [Nat.cast_sub hcw']; linarith
    · rw [Nat.cast_sub hlc']; linarith
    · rw [Nat.cast_sub hlc']; linarith
    · rw [Nat.cast_sub hcc]; linarith
    · simpa [shellAnchor] using hcr
    · simpa [shellAnchor] using hcl
    · obtain ⟨h1, h2⟩ := abs_le.mp h
      have h3 : (q : ℝ) + 1 < cr + 1 := by linarith
      have h4 : q + 1 < (cr : ℤ) + 1 := by exact_mod_cast h3
      have h5 : (cl : ℝ) < q + 1 := by linarith
      have h6 : (cl : ℤ) < q + 1 := by exact_mod_cast h5
      omega
    · have h1' : (wl : ℝ) ≤ q := by exact_mod_cast h1
      have h2' : (q : ℝ) ≤ wr := by exact_mod_cast h2
      exact abs_le.mpr ⟨by linarith, by linarith⟩

variable (p) in
/-- All end points of a plan, and the relations which the integration needs. -/
structure Layout where
  wl : Fin w → ℕ
  cl : Fin w → ℕ
  cr : Fin w → ℕ
  wr : Fin w → ℕ
  xl : Fin k → ℕ
  xr : Fin k → ℕ
  isWin : ∀ i, Win p i (wl i) (cl i) (cr i) (wr i)
  pair : ∀ i j, i ≠ j → wr i < wl j ∨ wr j < wl i ∨
    (cl j ≤ wl i ∧ wr i ≤ cr j) ∨ (cl i ≤ wl j ∧ wr j ≤ cr i)
  chunkMem : ∀ l (q : ℤ), q ∈ p.chunk l ↔ (xl l : ℤ) ≤ q ∧ q < xr l
  chunkLen : ∀ l, xl l + 4 ≤ xr l
  chunkH : ∀ l, xr l ≤ H
  chunkWin : ∀ l i, xr l ≤ wl i ∨ wr i ≤ xl l ∨ (cl i ≤ xl l ∧ xr l ≤ cr i)
  chunkPair : ∀ l m, l ≠ m → xr l ≤ xl m ∨ xr m ≤ xl l
  forcedWin : ∀ t i, (p.forcedTime t).val < wl i ∨ wr i ≤ (p.forcedTime t).val ∨
    (cl i ≤ (p.forcedTime t).val ∧ (p.forcedTime t).val < cr i)
  forcedChunk : ∀ t l, (p.forcedTime t).val < xl l ∨ xr l ≤ (p.forcedTime t).val
  leafChunk : ∀ a l, (p.equalities.leaves.time a).toNat ≤ xl l ∨
    xr l ≤ (p.equalities.leaves.time a).toNat

theorem layout_exists (hv : p.Valid r₀ κ) (h0 : 64 ≤ r₀) : Nonempty (Layout p) := by
  choose wl cl cr wr hw using win_exists hv h0
  have hv' := hv
  obtain ⟨hR, -, hleaf, -, hch, hchd, htest, hnode, -, hforced⟩ := hv'
  let L := p.equalities.leaves
  let a := fun l => L.time (p.chunkLeft l)
  let b := fun l => L.time (p.chunkRight l)
  have hab (l) : a l + 32 ≤ b l := (hch l).1
  have ha0 (l) : 0 ≤ a l := (hleaf _).1
  have hbH (l) : b l ≤ H := (hleaf _).2
  let xl : Fin k → ℕ := fun l => (a l + (3 * (b l - a l) + 7) / 8).toNat
  let xr : Fin k → ℕ := fun l => (a l + 5 * (b l - a l) / 8).toNat
  have hxl (l) : (xl l : ℤ) = a l + (3 * (b l - a l) + 7) / 8 :=
    Int.toNat_of_nonneg (by have := hab l; have := ha0 l; omega)
  have hxr (l) : (xr l : ℤ) = a l + 5 * (b l - a l) / 8 :=
    Int.toNat_of_nonneg (by have := hab l; have := ha0 l; omega)
  have hmem (l) (q : ℤ) : q ∈ p.chunk l ↔ (xl l : ℤ) ≤ q ∧ q < xr l := by
    rw [hxl, hxr]
    simp [IntegrationPlan.chunk, middleChunk, a, b, L]
  have hsplit (l) (c) : L.time c ≤ a l ∨ b l ≤ L.time c := by
    have := (hch l).2 c
    by_contra! h
    exact this h
  have hlen (l) : xl l + 4 ≤ xr l := by
    have := hab l; have := hxl l; have := hxr l; omega
  refine ⟨⟨wl, cl, cr, wr, xl, xr, hw, fun i j hij => ?_, hmem, hlen, fun l => ?_,
    fun l i => ?_, fun l m hlm => ?_, fun t i => ?_, fun t l => ?_, fun c l => ?_⟩⟩
  · -- laminar windows
    have hi := hw i
    have hj := hw j
    have hr (i) : 32 ≤ p.scales.r ((p.tests i).level + 1) := by
      have := inn_large hv i; change _ ≤ inn p i; linarith
    have hin (i) (q : ℤ) (hq : q ∈ p.window i) :
        q ∈ testWindow (mid p i) (rad p i) := by
      have := (P421.mem_testWindow _ _ _ _).mp hq
      exact (P421.mem_testWindow _ _ _ _).mpr ⟨this.1, this.2.1, by simp⟩
    have hcor (i j) (hsub : testWindow (mid p i) (rad p i) ⊆ innerCore (mid p j) (inn p j)) :
        cl j ≤ wl i ∧ wr i ≤ cr j := by
      have hm (q : ℤ) (hq : (wl i : ℤ) ≤ q ∧ q ≤ wr i) : (cl j : ℤ) ≤ q ∧ q ≤ cr j := by
        have h1 := (P421.mem_testWindow _ _ _ _).mp (hsub (hin i q (((hw i).win q).mpr hq)))
        exact ((hw j).core q).mp ((P421.mem_testWindow _ _ _ _).mpr
          ⟨h1.1, h1.2.1, fun _ => by omega⟩)
      have := (hw i).h1; have := (hw i).h2; have := (hw i).h3
      have h1 := hm (wl i) ⟨le_rfl, by omega⟩
      have h2 := hm (wr i) ⟨by omega, le_rfl⟩
      omega
    rcases (P421.U11_5a_pair_of n L p.scales hR _ _ _ _ (htest i).2.1 (htest j).2.1
      (hr i) (hr j) (fun h => by have := hnode i j hij h; rwa [← h] at this)).1 with h | h | h
    · have := (hw i).h1; have := (hw i).h2; have := (hw i).h3
      have := (hw j).h1; have := (hw j).h2; have := (hw j).h3
      by_contra! hc
      have h1 : ((max (wl i) (wl j) : ℕ) : ℤ) ∈ p.window i := (hi.win _).mpr (by omega)
      have h2 : ((max (wl i) (wl j) : ℕ) : ℤ) ∈ p.window j := (hj.win _).mpr (by omega)
      exact Finset.disjoint_left.mp h (hin i _ h1) (hin j _ h2)
    · exact .inr (.inr (.inl (hcor i j h)))
    · exact .inr (.inr (.inr (hcor j i h)))
  · have := hab l; have := hxr l; have := hbH l; omega
  · -- a chunk and a window
    have hi := hw i
    have hr := inn_large hv i
    have hrR := rad_ge hv h0 i
    have ht := tiny hv h0 i
    have hreg := (htest i).2.1.2
    have h1 := hreg (p.chunkLeft l)
    have h2 := hreg (p.chunkRight l)
    have h3 := hsplit l (p.tests i).center
    have eab : (a l : ℝ) + 32 ≤ b l := by exact_mod_cast hab l
    have el : (5 * (a l : ℝ) + 3 * b l) / 8 ≤ xl l := by
      have : 5 * a l + 3 * b l ≤ 8 * (xl l : ℤ) := by have := hxl l; omega
      have : 5 * (a l : ℝ) + 3 * b l ≤ 8 * xl l := by exact_mod_cast this
      linarith
    have er : (xr l : ℝ) ≤ (3 * (a l : ℝ) + 5 * b l) / 8 := by
      have : 8 * (xr l : ℤ) ≤ 3 * a l + 5 * b l := by have := hxr l; omega
      have : 8 * (xr l : ℝ) ≤ 3 * a l + 5 * b l := by exact_mod_cast this
      linarith
    have ew := hi.h1; have ew2 := hi.h2; have ew3 := hi.h3
    have s1 := abs_le.mp (hi.small (wl i) le_rfl (by omega))
    have s2 := abs_le.mp (hi.small (wr i) (by omega) le_rfl)
    push_cast at s1 s2
    change |(a l : ℝ) - mid p i| < rad p i / _ ∨ 40 * rad p i < |(a l : ℝ) - mid p i| at h1
    change |(b l : ℝ) - mid p i| < rad p i / _ ∨ 40 * rad p i < |(b l : ℝ) - mid p i| at h2
    by_cases hnear : |(a l : ℝ) - mid p i| ≤ inn p i ∧ |(b l : ℝ) - mid p i| ≤ inn p i
    · right; right
      obtain ⟨n1, n2⟩ := hnear
      have n1 := abs_le.mp n1
      have n2 := abs_le.mp n2
      have elr : (xl l : ℝ) + 4 ≤ xr l := by exact_mod_cast hlen l
      have m1 := hi.near (xl l) (by omega) (by push_cast; exact abs_le.mpr ⟨by linarith, by linarith⟩)
      have m2 := hi.near ((xr l : ℤ) - 1) (by have := hlen l; omega)
        (by push_cast; exact abs_le.mpr ⟨by linarith, by linarith⟩)
      omega
    · have hfar : 40 * rad p i < |(a l : ℝ) - mid p i| ∨ 40 * rad p i < |(b l : ℝ) - mid p i| := by
        by_contra! hc
        exact hnear ⟨((h1.resolve_right (not_lt.mpr hc.1)).le.trans ht),
          ((h2.resolve_right (not_lt.mpr hc.2)).le.trans ht)⟩
      rcases h3 with h3 | h3
      · have h3' : (mid p i : ℝ) ≤ a l := by exact_mod_cast h3
        rw [abs_of_nonneg (by linarith), abs_of_nonneg (by linarith)] at hfar
        right; left
        have : (wr i : ℝ) ≤ xl l := by rcases hfar with h | h <;> linarith
        exact_mod_cast this
      · have h3' : (b l : ℝ) ≤ mid p i := by exact_mod_cast h3
        rw [abs_of_nonpos (by linarith), abs_of_nonpos (by linarith)] at hfar
        left
        have : (xr l : ℝ) ≤ wl i := by rcases hfar with h | h <;> linarith
        exact_mod_cast this
  · have hd := hchd hlm
    have h1 := hlen l
    have h2 := hlen m
    by_contra! hc
    have m1 : ((max (xl l) (xl m) : ℕ) : ℤ) ∈ p.chunk l := (hmem _ _).mpr (by omega)
    have m2 : ((max (xl l) (xl m) : ℕ) : ℤ) ∈ p.chunk m := (hmem _ _).mpr (by omega)
    exact Finset.disjoint_left.mp hd m1 m2
  · obtain ⟨-, -, c, hc⟩ := hforced t
    have hi := hw i
    have hr := inn_large hv i
    have hrR := rad_ge hv h0 i
    have ht := tiny hv h0 i
    have hc' : |((p.forcedTime t).val : ℝ) - L.time c| ≤ 1 := by exact_mod_cast hc
    have h1 : |(L.time c : ℝ) - mid p i| < rad p i / _ ∨ 40 * rad p i < |(L.time c : ℝ) - mid p i| :=
      (htest i).2.1.2 c
    have hc' := abs_le.mp hc'
    rcases h1 with h1 | h1
    · right; right
      have h1 := abs_le.mp (h1.le.trans ht)
      have := hi.near (p.forcedTime t).val (by omega)
        (by push_cast; exact abs_le.mpr ⟨by linarith, by linarith⟩)
      omega
    · by_contra! hn
      have := abs_le.mp (hi.small (p.forcedTime t).val (by omega) (by omega))
      push_cast at this
      rcases lt_abs.mp h1 with h | h <;> linarith
  · obtain ⟨-, -, c, hc⟩ := hforced t
    have := abs_le.mp hc
    have := hsplit l c
    have := hab l; have := hxl l; have := hxr l
    change |((p.forcedTime t).val : ℤ) - L.time c| ≤ 1 at hc
    have := abs_le.mp hc
    omega
  · have := hsplit l c
    have := hab l; have := hxl l; have := hxr l
    have : 0 ≤ L.time c := (hleaf c).1
    change (L.time c).toNat ≤ _ ∨ _ ≤ (L.time c).toNat
    omega

end CriticalFK.P582
