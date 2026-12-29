import CriticalFK.P2132Free
import CriticalFK.P1338Kid

/-! P2228: **families of constants** at one caller. Two members of a family differ, up to any multiple of the rim of the caller, by 0 from some size on or by at least ρ P (`Ap`),
and their difference is a multiple of the rim plus a reading from above the caller. This passes to a bridge child (`Fm.child`, by `P2132.rim_free`), and any multiple of the
size of the disk at a later cut may be added (`Fm.size`, by `P2132.size_free`). -/
noncomputable section
open Set MeasureTheory Filter Topology
open scoped Classical ENNReal NNReal
namespace CriticalFK.P2228
open I01 S08 P799 P965 P1153 P1374 P1645 P1647 P1680 P1338 P2132

variable {Ω : Type} [MeasurableSpace Ω] {p : PrimaryData Ω} {ω : Ω} {m : MosaicMarks} {n n' : S12.Address} {h : ℕ}

/-- 0 from some size on, or at least ρ P. -/
def Ap (p : PrimaryData Ω) (x : ℕ → ℤ) : Prop := (∀ᶠ j in atTop, x j = 0) ∨ ∃ ρ : ℝ, 0 < ρ ∧ ∀ᶠ j in atTop, ρ * p.scale j ≤ |(x j : ℝ)|

theorem Ap.congr {x y : ℕ → ℤ} (H : Ap p x) (e : ∀ᶠ j in atTop, x j = y j) : Ap p y := by
  rcases H with H | ⟨ρ, h, H⟩
  · exact .inl (by filter_upwards [H, e] with j a b; rw [← b, a])
  · exact .inr ⟨ρ, h, by filter_upwards [H, e] with j a b; rwa [← b]⟩

/-- A reading which is not small is of the order P. -/
theorem ap_of (Z : Setting p ω h m) {x : ℕ → ℤ} (hx : KK p ω h m n x) (h0 : ¬ Tiny p x) : Ap p x := by
  have hP := Z.ready.base.scale
  obtain ⟨c, hc⟩ := (Z.tame n _ hx).limit hP
  have hc0 : c ≠ 0 := fun h => h0 (by rw [h] at hc; exact hc)
  refine .inr ⟨|c| / 2, by positivity, ?_⟩
  filter_upwards [hc.abs.eventually (lt_mem_nhds (half_lt_self (abs_pos.2 hc0))), hP.eventually_gt_atTop 0] with j h1 h2
  rw [abs_div, abs_of_pos h2, lt_div_iff₀ h2] at h1
  exact h1.le

/-- The rim as a sequence. -/
abbrev rm (p : PrimaryData Ω) (ω : Ω) (n : S12.Address) : ℕ → ℤ := fun j => rimLen (p.finite j ω) n

/-- **A family of constants at the caller n.** -/
structure Fm (p : PrimaryData Ω) (ω : Ω) (h : ℕ) (m : MosaicMarks) (n : S12.Address) (L : List (ℕ → ℤ)) : Prop where
  kk : ∀ a ∈ L, KK p ω h m n a
  ap : ∀ a ∈ L, ∀ b ∈ L, ∀ f : ℤ, Ap p fun j => a j - b j + f * rm p ω n j
  ab : ∀ a ∈ L, ∀ b ∈ L, ∃ g : ℤ, Above p ω h m n fun j => a j - b j + g * rm p ω n j

theorem Fm.nil : Fm p ω h m n [] := ⟨by simp, by simp, by simp⟩

theorem rim_ap (Z : Setting p ω h m) (hn : Here p ω n) (f : ℤ) : Ap p fun j => f * rm p ω n j := by
  by_cases hf : f = 0
  · exact .inl (.of_forall fun j => by simp [hf])
  refine ap_of Z ((seen_rim Z hn).zsmul f) fun h1 => ?_
  obtain ⟨l, hl, h2⟩ := rim_limit Z.ready hn
  have h3 : Tendsto (fun j => ((f * rm p ω n j : ℤ) : ℝ) / p.scale j) atTop (𝓝 (f * l)) := (h2.const_mul (f : ℝ)).congr fun j => by push_cast; ring
  have := tendsto_nhds_unique h3 h1
  rcases mul_eq_zero.1 this with h | h
  · exact hf (by exact_mod_cast h)
  · exact hl.ne' h

theorem Fm.one (Z : Setting p ω h m) (hn : Here p ω n) {a : ℕ → ℤ} (ha : KK p ω h m n a) : Fm p ω h m n [a] := by
  refine ⟨by simpa using ha, fun b hb c hc f => ?_, fun b hb c hc => ⟨0, ?_⟩⟩
  all_goals
    obtain rfl := List.mem_singleton.1 hb
    obtain rfl := List.mem_singleton.1 hc
  · exact (rim_ap Z hn f).congr (.of_forall fun j => by ring)
  · exact (Above.const 0).congr (.of_forall fun j => by ring)

/-- One common shift, and multiples of the rim. -/
theorem Fm.lifts (Z : Setting p ω h m) (hn : Here p ω n) {L : List (ℕ → ℤ)} (F : Fm p ω h m n L) {x : ℕ → ℤ} (hx : KK p ω h m n x) (ks : List ℤ) :
    Fm p ω h m n (L.flatMap fun a => ks.map fun k j => a j + x j + k * rm p ω n j) := by
  have C := cls Z n
  have get : ∀ {b}, b ∈ (L.flatMap fun a => ks.map fun k j => a j + x j + k * rm p ω n j) → ∃ a ∈ L, ∃ k : ℤ, b = fun j => a j + x j + k * rm p ω n j := fun {b} hb => by
    obtain ⟨a, ha, h1⟩ := List.mem_flatMap.1 hb
    obtain ⟨k, -, rfl⟩ := List.mem_map.1 h1
    exact ⟨a, ha, k, rfl⟩
  refine ⟨fun b hb => ?_, fun b hb c hc f => ?_, fun b hb c hc => ?_⟩
  · obtain ⟨a, ha, k, rfl⟩ := get hb
    exact C.add (C.add (F.kk a ha) hx) ((seen_rim Z hn).zsmul k)
  · obtain ⟨a, ha, k, rfl⟩ := get hb
    obtain ⟨a', ha', k', rfl⟩ := get hc
    exact (F.ap a ha a' ha' (k - k' + f)).congr (.of_forall fun j => by ring)
  · obtain ⟨a, ha, k, rfl⟩ := get hb
    obtain ⟨a', ha', k', rfl⟩ := get hc
    obtain ⟨g, hg⟩ := F.ab a ha a' ha'
    exact ⟨g - k + k', hg.congr (.of_forall fun j => by ring)⟩

/-- **To a bridge child.** -/
theorem Fm.child (G : Good p ω h m) (P : Parent p ω h m n n') {L : List (ℕ → ℤ)} (F : Fm p ω h m n L) {s : F14.Side} {t u : MosaicTime} (ht : IsCut h n t)
    (hu : IsCut h n u) (e : ∀ᶠ j in atTop, rm p ω n' j = (sideLen (p.finite j ω) n (stp p ω h m n t j) s : ℤ) - sideLen (p.finite j ω) n (stp p ω h m n u j) s - 2) :
    Fm p ω h m n' L := by
  have Z := G.env.set
  have hP := Z.ready.base.scale
  obtain ⟨hn, hn'⟩ := P.here
  have up : ∀ y, KK p ω h m n y → KK p ω h m n' y := fun y hy => by
    obtain ⟨i, r, hr, ha, hj, hb⟩ := P
    exact .up hr ha hj hy hb
  refine ⟨fun a ha => up a (F.kk a ha), fun a ha b hb f => ?_, fun a ha b hb => ⟨0, ?_⟩⟩
  · by_cases hf : f = 0
    · exact (F.ap a ha b hb 0).congr (.of_forall fun j => by simp [hf])
    obtain ⟨g, hg⟩ := F.ab a ha b hb
    refine ap_of Z (n := n') ((cls Z n').add (up _ (.sub (F.kk a ha) (F.kk b hb))) ((seen_rim Z hn').zsmul f)) fun h1 => ?_
    refine rim_free G hn ht hu (s := s) (fun h2 => ?_) hf (g := -g) (hg.sub G.line.ready G.env.adm (.const (2 * f))) (h1.congr' ?_)
    · obtain ⟨l, hl, h3⟩ := rim_limit Z.ready hn'
      have h4 := h2.sub (tendsto_const_nhds (x := (2 : ℝ)).div_atTop hP)
      rw [sub_zero] at h4
      refine hl.ne' (tendsto_nhds_unique h3 (h4.congr' ?_))
      filter_upwards [e] with j hj
      rw [show rimLen (p.finite j ω) n' = _ from hj]; push_cast; ring
    · filter_upwards [e] with j hj
      rw [hj]; push_cast; ring
  · exact (Above.up G.line.ready P (.sub (F.kk a ha) (F.kk b hb))).congr (.of_forall fun j => by ring)

/-- The size of the disk of n at the cut t. -/
def sz (p : PrimaryData Ω) (ω : Ω) (h : ℕ) (m : MosaicMarks) (n : S12.Address) (t : MosaicTime) (j : ℕ) : ℤ :=
  (sideLen (p.finite j ω) n (stp p ω h m n t j) .left : ℤ) + sideLen (p.finite j ω) n (stp p ω h m n t j) .right + 2

/-- **Multiples of the size at a cut.** -/
theorem Fm.size (G : Good p ω h m) (hn : Here p ω n) {L : List (ℕ → ℤ)} (F : Fm p ω h m n L) {t : MosaicTime} (ht : IsCut h n t) {a b : ℕ → ℤ} (ha : a ∈ L) (hb : b ∈ L)
    (i : ℤ) : Ap p fun j => a j - b j + i * sz p ω h m n t j := by
  have Z := G.env.set
  have C := cls Z n
  by_cases hi : i = 0
  · exact (F.ap a ha b hb 0).congr (.of_forall fun j => by simp [hi])
  by_cases h0 : Tiny p fun j => a j - b j + i * sz p ω h m n t j
  · obtain ⟨g, hg⟩ := F.ab a ha b hb
    have := size_free G hn ht hi (g := -g) (hg.sub G.line.ready G.env.adm (.const (-(2 * i)))) (h0.congr fun j => by simp only [sz]; push_cast; ring)
    refine (F.ap a ha b hb i).congr ?_
    filter_upwards [this .left, this .right, rim_ev Z.ready hn] with j h1 h2 h3
    simp only [sz, h1, h2, rm, h3.1]
  · have kz : KK p ω h m n (sz p ω h m n t) := C.addc (C.add (seen_len ht .left) (seen_len ht .right)) 2
    exact ap_of Z (n := n) (C.add (C.sub (F.kk a ha) (F.kk b hb)) (Seen.zsmul kz i)) h0

end CriticalFK.P2228
