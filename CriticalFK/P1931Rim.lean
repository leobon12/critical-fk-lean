import CriticalFK.P1931Nums
import CriticalFK.P1931Home
import CriticalFK.P1927Sides

/-! P1931: the rim of the disk in use. `Rim` is what the helper needs from the outside: the classes of the triangles behind
the slots near the label, compared through the anchors, and far classes for the other slots. -/
noncomputable section
open Set
open scoped Classical
namespace CriticalFK.P1931
open I01 S03 ST1 P490 P506 P579 P1487 P1492 P1488 P1927

variable {n n' : ℕ+} {M : ST1.Decorated n} {M' : ST1.Decorated n'}

theorem slotAt_sd (T : EmbeddedDisk M) (k : ℤ) : P1488.slotAt T k = sd T (k % (T.filling.1 : ℤ)).toNat := rfl

theorem slotAt_mk {T : EmbeddedDisk M} {i : ℕ} (hi : i < T.filling.1) {k m : ℤ} (h : k = i + T.filling.1 * m) : P1488.slotAt T k = sd T i := by
  rw [slotAt_sd]; congr 1
  rw [h, Int.add_mul_emod_self_left, Int.emod_eq_of_lt (by omega) (by omega)]; rfl

theorem slotAt_some {T : EmbeddedDisk M} (hp : 0 < T.filling.1) (k : ℤ) : ∃ s, P1488.slotAt T k = some s := by
  rw [slotAt_sd]
  have h1 := Int.emod_nonneg k (show (T.filling.1 : ℤ) ≠ 0 by omega)
  have h2 := Int.emod_lt_of_pos k (show (0:ℤ) < T.filling.1 by omega)
  exact sd_exists T (by omega)

theorem slotAt_index {T : EmbeddedDisk M} (hp : 0 < T.filling.1) (k : ℤ) : ∃ i < T.filling.1, ∃ m : ℤ, k = i + T.filling.1 * m ∧ P1488.slotAt T k = sd T i := by
  have h1 := Int.emod_nonneg k (show (T.filling.1 : ℤ) ≠ 0 by omega)
  have h2 := Int.emod_lt_of_pos k (show (0:ℤ) < T.filling.1 by omega)
  have h3 := Int.emod_add_mul_ediv k T.filling.1
  exact ⟨(k % (T.filling.1 : ℤ)).toNat, by omega, k / T.filling.1, by omega, rfl⟩

theorem emod_le {k q : ℤ} (hq : 0 < q) (h : 0 ≤ k) : k % q ≤ k := by
  have h1 := Int.emod_add_mul_ediv k q
  have h2 := mul_nonneg hq.le (Int.ediv_nonneg h hq.le)
  omega

section Arc
variable {T : EmbeddedDisk M} {x i : ℕ} {k m : ℤ}

theorem arc_num (hi : i < T.filling.1) (h : (x:ℤ) + k = i + T.filling.1 * m) :
    (((i+(T.filling.1-x%T.filling.1))%T.filling.1 : ℕ) : ℤ) = k % T.filling.1 ∧ (((x+(T.filling.1-i))%T.filling.1 : ℕ) : ℤ) = (-k) % T.filling.1 := by
  have h1 := Nat.mod_lt x (show 0 < T.filling.1 by omega)
  have h2 : ((x % T.filling.1 : ℕ) : ℤ) + T.filling.1 * (x / T.filling.1 : ℕ) = x := by exact_mod_cast Nat.mod_add_div x _
  constructor
  · rw [Int.natCast_mod]
    refine Int.ModEq.symm (Int.modEq_iff_dvd.2 ⟨1 + (x / T.filling.1 : ℕ) - m, ?_⟩)
    push_cast [Nat.cast_sub h1.le]
    push_cast at h2
    linear_combination -h - h2
  · rw [Int.natCast_mod]
    refine Int.ModEq.symm (Int.modEq_iff_dvd.2 ⟨m + 1, ?_⟩)
    push_cast [Nat.cast_sub hi.le]
    linear_combination h

theorem arc_near {q : ℝ} (hp : 0 < T.filling.1) {s} (hs : P1488.slotAt T (x + k) = some s) (hk : ((|k| : ℤ) : ℝ) ≤ q) :
    tutteSideTrace M s ⊆ T.arc x {j | (j:ℝ) ≤ q} := by
  obtain ⟨i, hi, m, h1, h2⟩ := slotAt_index hp (x + k)
  obtain ⟨e1, e2⟩ := arc_num hi h1
  rw [← sd_trace (h2.symm.trans hs)]
  refine subset_iUnion₂_of_subset i ⟨hi, ?_⟩ subset_rfl
  refine le_trans ?_ hk
  have h3 : ((min ((i+(T.filling.1-x%T.filling.1))%T.filling.1) ((x+(T.filling.1-i))%T.filling.1) : ℕ) : ℤ) ≤ |k| := by
    rw [Nat.cast_min, e1, e2]
    rcases le_total 0 k with h | h
    · refine (min_le_left _ _).trans ?_
      rw [abs_of_nonneg h]; exact emod_le (Int.natCast_pos.2 hp) h
    · refine (min_le_right _ _).trans ?_
      rw [abs_of_nonpos h]; exact emod_le (Int.natCast_pos.2 hp) (neg_nonneg.2 h)
  have h4 : ((((min ((i+(T.filling.1-x%T.filling.1))%T.filling.1) ((x+(T.filling.1-i))%T.filling.1) : ℕ) : ℤ)) : ℝ) ≤ ((|k| : ℤ) : ℝ) := by exact_mod_cast h3
  rwa [Int.cast_natCast] at h4

theorem arc_far {q : ℝ} {c : ℤ} (hc : ∀ k, c ≤ k → q ≤ (k:ℝ)) {s} (hs : P1488.slotAt T (x + k) = some s) (h0 : 0 < c) (h1 : c ≤ k) (h2 : k ≤ T.filling.1 - c) :
    tutteSideTrace M s ⊆ T.arc x {j | q ≤ (j:ℝ)} := by
  obtain ⟨i, hi, m, h3, h4⟩ := slotAt_index (T := T) (by omega) (x + k)
  obtain ⟨e1, e2⟩ := arc_num hi h3
  rw [← sd_trace (h4.symm.trans hs)]
  refine subset_iUnion₂_of_subset i ⟨hi, ?_⟩ subset_rfl
  rw [Int.emod_eq_of_lt (by omega) (by omega)] at e1
  rw [show -k = (T.filling.1 - k) + T.filling.1 * (-1) by ring, Int.add_mul_emod_self_left, Int.emod_eq_of_lt (by omega) (by omega)] at e2
  have h5 : c ≤ ((min ((i+(T.filling.1-x%T.filling.1))%T.filling.1) ((x+(T.filling.1-i))%T.filling.1) : ℕ) : ℤ) := by
    rw [Nat.cast_min, e1, e2]; exact le_min h1 (by omega)
  have := hc _ h5
  exact_mod_cast this
end Arc

section One
variable {W : Stage M} {e : PassageCase} {r P : ℝ} {N F κ d Λ : ℤ} (hs : Sizes e r P N F κ d Λ) (hk : W.Ok e r P)
include hs hk

theorem used_pos (h : 0 < W.poly.filling.1) : 0 < W.used.filling.1 := by
  obtain ⟨s, h1⟩ := sd_exists W.poly h
  obtain ⟨t, h2, h3, h4⟩ := slot_behind hk.polyGeo h1
  by_contra h0
  have g := P1927.used_geo hk
  have h5 := hk.arc (-W.offset) (by
    have := hs.dN; have := hs.N0; have := hs.far
    refine hs.arc _ ?_
    rw [abs_neg]
    have h6 : 10 * |W.offset| ≤ N := by
      have h7 := hk.offset
      have h8 : ((10 * |W.offset| : ℤ) : ℝ) < ((N : ℤ) : ℝ) + 1 := by
        have : (e.regime.v:ℝ)*P ≤ (seamNear e P : ℝ) := Nat.le_ceil _
        rw [hs.eN]; push_cast; linarith
      have : 10 * |W.offset| < N + 1 := by exact_mod_cast h8
      omega
    omega)
  rw [add_neg_cancel, slotAt_mk h (m := 0) (by simp), h1, slotAt_sd] at h5
  obtain ⟨a, ha, -⟩ := Option.map_eq_some_iff.1 h5.symm
  exact h0 (pos_of_dart a)

omit hk in
theorem near_arc (hp : 0 < W.used.filling.1) {k : ℤ} (hk : |k| ≤ 2*N - 2) {s} (h : P1488.slotAt W.used (W.slot + k) = some s) : tutteSideTrace M s ⊆ W.near e r P :=
  (arc_near hp h (hs.near _ hk)).trans fun _ hx => .inl (.inl (.inr (.inl hx)))

omit hk in
theorem far_arc {k : ℤ} (h1 : F - N + 2 ≤ k) (h2 : k ≤ W.used.filling.1 - (F - N + 2)) {s} (h : P1488.slotAt W.used (W.slot + k) = some s) :
    tutteSideTrace M s ⊆ W.far e r P :=
  (arc_far (fun k => hs.farr k) h (by have := hs.N0; have := hs.far; omega) h1 h2).trans fun _ hx => .inl (.inl (.inr (.inl hx)))

/-- A slot of the polygon near the label is a slot of the disk in use. -/
theorem intact {i : ℕ} (hi : i < W.poly.filling.1) {k m : ℤ} (h : W.offset + k = i + W.poly.filling.1 * m) (h1 : |k| ≤ F) :
    P1488.slotAt W.used (W.slot + k) = sd W.poly i := by
  rw [← hk.arc k (hs.arc k h1), slotAt_mk hi h]
end One

theorem whole_per {W : Stage M} {e : PassageCase} {r P : ℝ} (hk : W.Ok e r P) (hw : W.Whole) (hp : 0 < W.poly.filling.1) (hq : 0 < W.used.filling.1) :
    W.used.filling.1 = W.poly.filling.1 := by
  obtain ⟨-, -, h⟩ := hw
  have key : ∀ {T T' : EmbeddedDisk M} (_ : DiskGeometry T') (_ : 0 < T'.filling.1) (x x' : ℤ), (∀ k : ℤ, P1488.slotAt T (x+k) = P1488.slotAt T' (x'+k)) →
      T'.filling.1 ∣ T.filling.1 := by
    intro T T' g hp x x' h
    have h1 : P1488.slotAt T (x + T.filling.1) = P1488.slotAt T (x+0) := by
      rw [slotAt_sd, slotAt_sd, Int.add_emod_right, add_zero]
    rw [h, h] at h1
    obtain ⟨i, hi, m, e1, e2⟩ := slotAt_index hp (x' + T.filling.1)
    obtain ⟨i', hi', m', e1', e2'⟩ := slotAt_index hp (x' + 0)
    obtain ⟨s, hs⟩ := sd_exists T' hi
    rw [e2, e2'] at h1
    obtain rfl := sd_inj g hi hi' hs (h1 ▸ hs)
    refine Int.natCast_dvd_natCast.1 ⟨m - m', ?_⟩
    linear_combination e1 - e1'
  exact Nat.dvd_antisymm (key (P1927.used_geo hk) hq W.offset W.slot h) (key hk.polyGeo hp W.slot W.offset fun k => (h k).symm)

/-- What is known behind the slots of the disk in use. The distance `k` in the first stage is found through the anchors. -/
structure Rim (W : Stage M) (W' : Stage M') (e : PassageCase) (r P : ℝ) (c δ₀ δ₁ δ₀' δ₁' : ℤ) : Prop where
  blue : W.used.blue = W'.used.blue
  left : ∀ k' : ℤ, 0 ≤ k' → k' < c → ∀ s s', P1488.slotAt W.used (W.slot + (k' + δ₀ - δ₀')) = some s → P1488.slotAt W'.used (W'.slot + k') = some s' →
    V (W.near e r P) (W.far e r P) (RelS W W' e r P) (W'.Gap e r P) (OutS W W' e r P) s s'
  right : ∀ k' : ℤ, k' ≤ 0 → -c < k' → ∀ s s', P1488.slotAt W.used (W.slot + (k' + δ₁' - δ₁)) = some s → P1488.slotAt W'.used (W'.slot + k') = some s' →
    V (W.near e r P) (W.far e r P) (RelS W W' e r P) (W'.Gap e r P) (OutS W W' e r P) s s'
  far : ∀ k' : ℤ, c ≤ k' → k' ≤ W'.used.filling.1 - c → ∀ s', P1488.slotAt W'.used (W'.slot + k') = some s' →
    Cls (W.far e r P) (RelS W W' e r P) (OutS W W' e r P) s'

section Two
variable {W : Stage M} {W' : Stage M'} {e : PassageCase} {r P : ℝ} {N F κ d Λ c δ₀ δ₁ δ₀' δ₁' : ℤ} (hs : Sizes e r P N F κ d Λ)
  (hk' : W'.Ok e r P) (H : Rim W W' e r P c δ₀ δ₁ δ₀' δ₁') (hc : 0 < c ∧ c ≤ F)
include hs hk' H hc

/-- A slot of the disk in use which is not a slot of the polygon is far. -/
theorem used_far {i : ℕ} (hi : i < W'.used.filling.1) {s'} (h : sd W'.used i = some s')
    (h1 : ∀ k m : ℤ, |k| < c → ∀ j < W'.poly.filling.1, W'.offset + k = j + W'.poly.filling.1 * m → sd W'.poly j ≠ some s') (hp : 0 < W'.poly.filling.1) :
    Cls (W.far e r P) (RelS W W' e r P) (OutS W W' e r P) s' := by
  have hq : (0:ℤ) < W'.used.filling.1 := by omega
  obtain ⟨k, m, hk0, hk1, e1⟩ : ∃ k m : ℤ, 0 ≤ k ∧ k < W'.used.filling.1 ∧ W'.slot + k = i + W'.used.filling.1 * m := by
    refine ⟨((i:ℤ) - W'.slot) % W'.used.filling.1, -(((i:ℤ) - W'.slot) / W'.used.filling.1), Int.emod_nonneg _ hq.ne', Int.emod_lt_of_pos _ hq, ?_⟩
    linear_combination Int.emod_add_mul_ediv ((i:ℤ) - W'.slot) W'.used.filling.1
  have e2 : P1488.slotAt W'.used (W'.slot + k) = some s' := (slotAt_mk hi e1).trans h
  by_cases h2 : c ≤ k ∧ k ≤ W'.used.filling.1 - c
  · exact H.far k h2.1 h2.2 s' e2
  exfalso
  by_cases h3 : k < c
  · obtain ⟨j, hj, m, e3, e4⟩ := slotAt_index hp (W'.offset + k)
    refine h1 k m (by rw [abs_of_nonneg hk0]; exact h3) j hj e3 ?_
    rw [← intact hs hk' hj e3 (by rw [abs_of_nonneg hk0]; omega)]; exact e2
  · obtain ⟨j, hj, m', e3, e4⟩ := slotAt_index hp (W'.offset + (k - W'.used.filling.1))
    refine h1 _ m' (by rw [abs_of_neg (by omega)]; omega) j hj e3 ?_
    rw [← intact hs hk' hj e3 (by rw [abs_of_neg (by omega)]; omega), slotAt_mk hi (m := m - 1) (by linear_combination e1)]; exact h

variable (hb : Big e r P)
include hb

/-- A slot of the polygon away from the label is far. -/
theorem poly_far {j : ℕ} (hj : j < W'.poly.filling.1) {s'} (h : sd W'.poly j = some s') (h1 : c ≤ j - W'.offset) (h2 : j - W'.offset ≤ W'.poly.filling.1 - c) :
    Cls (W.far e r P) (RelS W W' e r P) (OutS W W' e r P) s' := by
  obtain ⟨t, rfl, h4, h5⟩ := slot_behind hk'.polyGeo h
  by_cases h6 : .inl t ∈ range W'.used.dart
  · exact .inl ⟨t, rfl, outs_poly hk' hb h6 h4⟩
  · obtain ⟨i, hi, h7⟩ := rim_side (P1927.used_geo hk') (used_pos hs hk' (by omega)) h6 (h5.trans hk'.polyCell)
    refine used_far hs hk' H hc hi h7 (fun k m hk j' hj' e1 h8 => ?_) (by omega)
    obtain rfl := sd_inj hk'.polyGeo hj hj' h h8
    have h9 := abs_lt.1 hk
    have a1 : (0:ℤ) < W'.poly.filling.1 * -m := by linarith [e1]
    have a2 : (W'.poly.filling.1 : ℤ) * -m < W'.poly.filling.1 * 1 := by linarith [e1]
    have b1 := (mul_pos_iff_of_pos_left (by omega : (0:ℤ) < W'.poly.filling.1)).1 a1
    have b2 := lt_of_mul_lt_mul_left a2 (by omega)
    omega

/-- Every side of the disk in use which is not in the polygon is far. -/
theorem side_far {q : TutteTriangle M'} (h1 : .inr q ∈ range W'.used.dart) (h2 : .inr q ∉ range W'.poly.dart) (hp : 0 < W'.poly.filling.1) :
    Cls (W.far e r P) (RelS W W' e r P) (OutS W W' e r P) (.inr q) := by
  rcases behind_last (P1927.used_geo hk') h1 with ⟨t, h3, h4⟩ | ⟨i, hi, h3⟩
  · exact .inl ⟨t, h3, outs_poly hk' hb h4 fun h => h2 (h3 ▸ (has_seam hk'.polyGeo h).2)⟩
  · exact used_far hs hk' H hc hi h3 (fun k m _ j _ _ h => h2 (sd_mem h)) hp
end Two

end CriticalFK.P1931
