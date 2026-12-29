import CriticalFK.S48DefsFan
import CriticalFK.P656Boundary
import CriticalFK.P911Cell

/-! P655: the root caller of the finite fan with the same numbers as the limit: every clause of `S48.CallerNear` at the root. -/
noncomputable section
open Set Filter Topology MeasureTheory
open scoped ENNReal NNReal Classical
namespace CriticalFK.P655
open S48 I01

variable {Ω Z : Type} [MeasurableSpace Ω] [MeasurableSpace Z] {T : TreeSpace Ω}

theorem slot_val {k : ℕ} {e : ℝ} (hk : 0 < k) (h0 : 0 ≤ e) (h1 : e < 1) : ∃ i : Fin k, cyclicSlot k e = some i ∧ (i : ℕ) = ⌊e * k⌋₊ := by
  have hkR : (0 : ℝ) < k := by exact_mod_cast hk
  have : ⌊e * k⌋₊ < k := (Nat.floor_lt (by positivity)).2 (by nlinarith)
  exact ⟨⟨⌊e * k⌋₊ % k, Nat.mod_lt _ hk⟩, by rw [cyclicSlot, dite_eq_left hk], Nat.mod_eq_of_lt this⟩

/-- Rounding down twice and adding modulo `k` is addition modulo 1, away from the jump. -/
theorem round_add {k : ℕ} (hk : 0 < k) {e s : ℝ} (he : 0 ≤ e) (hs : 0 ≤ s) (h : 2 / (k : ℝ) ≤ Int.fract (e + s)) :
    |(((⌊e * k⌋₊ + ⌊s * k⌋₊) % k : ℕ) : ℝ) / k - Int.fract (e + s)| ≤ 2 / k := by
  have hkR : (0 : ℝ) < k := by exact_mod_cast hk
  set i := ⌊e * k⌋₊ + ⌊s * k⌋₊ with hi
  have a1 := Nat.floor_le (show 0 ≤ e * k by positivity)
  have a2 := Nat.lt_floor_add_one (e * k)
  have b1 := Nat.floor_le (show 0 ≤ s * k by positivity)
  have b2 := Nat.lt_floor_add_one (s * k)
  have hiR : (i : ℝ) = ⌊e * k⌋₊ + ⌊s * k⌋₊ := by rw [hi]; push_cast; ring
  have c1 : (i : ℝ) / k ≤ e + s := by rw [div_le_iff₀ hkR]; linarith
  have c2 : e + s - 2 / k < (i : ℝ) / k := by
    have : e + s - 2 / k = ((e + s) * k - 2) / k := by field_simp
    rw [this]
    gcongr
    linarith
  have hd : ((i % k : ℕ) : ℝ) / k = Int.fract ((i : ℝ) / k) := (Int.fract_div_natCast_eq_div_natCast_mod).symm
  have hf : ⌊(i : ℝ) / k⌋ = ⌊e + s⌋ := by
    rw [Int.floor_eq_iff]
    have := Int.floor_add_fract (e + s)
    have h2 := Int.lt_floor_add_one (e + s)
    constructor <;> linarith
  rw [hd, ← Int.self_sub_floor, ← Int.self_sub_floor, hf, abs_le]
  constructor <;> linarith

variable {D : S08.Filling} (J : JoinedDisk D.1 D.2)

theorem interior_nodup : J.interior.boundary.Nodup :=
  P656.boundary_nodup _ fun _ _ h => Sum.inl_injective (Sum.inl_injective (J.darts.symm.injective h))

theorem interior_length : J.interior.boundary.length = D.1 := P656.boundary_length _

theorem idx_get {l : List ℕ} (hl : l.Nodup) {i t : ℕ} (h : l[i]? = some t) : t ∈ l ∧ l.idxOf t = i := by
  obtain ⟨hi, rfl⟩ := List.getElem?_eq_some_iff.1 h
  exact ⟨List.getElem_mem hi, hl.idxOf_getElem _ _⟩

/-- The numbers of the root agree. -/
def SameNumbers (Φ : FanSpace T Z) (u : Seeds) (z : Z) : Prop :=
  sourceSeed u J.interior.key = Φ.marks z [] 0 ∧ ∀ j, targetSeed u J.interior.key j = Φ.marks z [] (j + 1)

/-- The entries of the list are not cut by the seam at the source. -/
def Unwrapped (Φ : FanSpace T Z) (N m : ℕ) (z : Z) : Prop :=
  Φ.marks z [] 0 ∈ Ico (0 : ℝ) 1 ∧ ∀ j < N, 2 / ((m : ℝ) + 1) ≤ Int.fract (Φ.marks z [] (j + 1) + Φ.marks z [] 0)

theorem entry_root {Φ : FanSpace T Z} (hstart : ∀ p, Φ.start = some p → 0 ≤ p.1 ∧ p.1 < p.2 ∧ p.2 ≤ 1) {ε : ℝ} {u : Seeds} {z : Z}
    (hs : SameNumbers J Φ u z) {N m : ℕ} (hu : Unwrapped Φ N m z) (hk : m + 1 ≤ D.1) (hε : 2 / (D.1 : ℝ) < ε)
    (w : Option (ℕ × ℕ)) (hw : w = none ↔ Φ.start = none) {j : ℕ} (hj : j < N) :
    EntryNear Φ ε (seeded J u) (startCaller J u w) z [] j := by
  have hk0 : 0 < D.1 := by omega
  have hkR : (0 : ℝ) < D.1 := by exact_mod_cast hk0
  intro he
  cases hst : Φ.start with
  | none =>
    obtain rfl := hw.2 hst
    have hrim : Φ.rim z [] = Rim.whole [] := by change startRim Φ.start = _; rw [hst]; rfl
    have hfr : Φ.Fresh z [] := ⟨by rw [hrim]; rfl, fun _ => hst⟩
    have hen : entryAt Φ z [] j = Φ.marks z [] (j + 1) := by rw [entryAt, hrim]; rfl
    rw [hrim, hen, hst] at he
    have he' : Φ.marks z [] (j + 1) ∈ Ioo (0 : ℝ) 1 := he rfl
    obtain ⟨i, hi, hi'⟩ := slot_val hk0 he'.1.le he'.2
    obtain ⟨s, h1, h2⟩ := slot_val hk0 hu.1.1 hu.1.2
    have hor : (startCaller J u none).originalRim = J.interior.boundary.rotate ⌊Φ.marks z [] 0 * D.1⌋₊ := by
      change J.interior.boundary.rotate (((cyclicSlot D.1 (sourceSeed u J.interior.key)).map Fin.val).getD 0) = _
      rw [hs.1, h1, ← h2]; rfl
    have hgx : (⌊Φ.marks z [] (j + 1) * D.1⌋₊ + ⌊Φ.marks z [] 0 * D.1⌋₊) % D.1 < J.interior.boundary.length := by
      rw [interior_length]; exact Nat.mod_lt _ hk0
    have ht : (startCaller J u none).targetAt (seeded J u) j = some (J.interior.boundary[(⌊Φ.marks z [] (j + 1) * D.1⌋₊ + ⌊Φ.marks z [] 0 * D.1⌋₊) % D.1]) := by
      unfold FanCaller.targetAt
      have hl : (startCaller J u none).originalRim.length = D.1 := by rw [hor, List.length_rotate, interior_length]
      have hq : targetSeed (seeded J u).2 (startCaller J u none).poolKey j = Φ.marks z [] (j + 1) := hs.2 j
      have hc : cyclicSlot (startCaller J u none).originalRim.length (targetSeed (seeded J u).2 (startCaller J u none).poolKey j) =
          some ⟨i, by rw [hl]; exact i.2⟩ := by
        rw [hq]
        have key : ∀ n (hn : n = D.1), cyclicSlot n (Φ.marks z [] (j + 1)) = some ⟨i, by rw [hn]; exact i.2⟩ := by
          rintro _ rfl; exact hi
        exact key _ hl
      rw [hc]
      change (startCaller J u none).originalRim[(i : ℕ)]? = _
      rw [hor, List.getElem?_rotate (by rw [interior_length]; exact i.2), hi', interior_length]
      exact List.getElem?_eq_getElem _
    refine ⟨_, ht, ?_⟩
    obtain ⟨g1, g2⟩ := idx_get (interior_nodup J) (List.getElem?_eq_getElem hgx)
    rw [hrim, hen, ite_eq_left (show Φ.marks z [] (j + 1) ∈ Ioo (Rim.whole []).lo (Rim.whole []).hi from he')]
    refine ⟨g1, ?_⟩
    change |((J.interior.boundary.idxOf _ : ℕ) : ℝ) / (D.1 : ℝ) - _| < ε
    rw [g2, placeAt, ite_eq_left hfr, hen]
    refine (round_add hk0 he'.1.le hu.1.1 (le_trans ?_ (hu.2 j hj))).trans_lt hε
    have : (m : ℝ) + 1 ≤ D.1 := by exact_mod_cast hk
    gcongr
  | some p =>
    obtain ⟨p1, p2, p3⟩ := hstart p hst
    obtain ⟨q, rfl⟩ : ∃ q, w = some q := Option.ne_none_iff_exists'.1 fun h => by
      rw [hw.1 h] at hst; cases hst
    have hrim : Φ.rim z [] = ⟨[], p.1, p.2, 0, 1⟩ := by change startRim Φ.start = _; rw [hst]; rfl
    have hfr : ¬ Φ.Fresh z [] := fun h => by rw [h.2 rfl] at hst; cases hst
    have hen : entryAt Φ z [] j = Φ.marks z [] (j + 1) := by rw [entryAt, hrim]
    rw [hrim, hen, hst] at he
    have he' : Φ.marks z [] (j + 1) ∈ Ioo p.1 p.2 := he rfl
    have h0 : 0 ≤ Φ.marks z [] (j + 1) := p1.trans he'.1.le
    obtain ⟨i, hi, hi'⟩ := slot_val hk0 h0 (he'.2.trans_le p3)
    have hgx : ⌊Φ.marks z [] (j + 1) * D.1⌋₊ < J.interior.boundary.length := by rw [interior_length, ← hi']; exact i.2
    have ht : (startCaller J u (some q)).targetAt (seeded J u) j = some (J.interior.boundary[⌊Φ.marks z [] (j + 1) * D.1⌋₊]) := by
      unfold FanCaller.targetAt
      have hl : (startCaller J u (some q)).originalRim.length = D.1 := interior_length J
      have hq : targetSeed (seeded J u).2 (startCaller J u (some q)).poolKey j = Φ.marks z [] (j + 1) := hs.2 j
      have hc : cyclicSlot (startCaller J u (some q)).originalRim.length (targetSeed (seeded J u).2 (startCaller J u (some q)).poolKey j) =
          some ⟨i, by rw [hl]; exact i.2⟩ := by
        rw [hq]
        have key : ∀ n (hn : n = D.1), cyclicSlot n (Φ.marks z [] (j + 1)) = some ⟨i, by rw [hn]; exact i.2⟩ := by
          rintro _ rfl; exact hi
        exact key _ hl
      rw [hc]
      change J.interior.boundary[(i : ℕ)]? = _
      rw [hi']
      exact List.getElem?_eq_getElem _
    refine ⟨_, ht, ?_⟩
    obtain ⟨g1, g2⟩ := idx_get (interior_nodup J) (List.getElem?_eq_getElem hgx)
    rw [hrim, hen, ite_eq_left (show _ ∈ Ioo p.1 p.2 from he')]
    refine ⟨g1, ?_⟩
    change |((J.interior.boundary.idxOf _ : ℕ) : ℝ) / (D.1 : ℝ) - _| < ε
    rw [g2, placeAt, ite_eq_right hfr, hen, hrim]
    simp only [Rim.own, sub_zero, mul_one]
    have a1 := Nat.floor_le (show 0 ≤ Φ.marks z [] (j + 1) * D.1 by positivity)
    have a2 := Nat.lt_floor_add_one (Φ.marks z [] (j + 1) * D.1)
    have b1 : (⌊Φ.marks z [] (j + 1) * D.1⌋₊ : ℝ) / D.1 ≤ Φ.marks z [] (j + 1) := by rwa [div_le_iff₀ hkR]
    have b2 : Φ.marks z [] (j + 1) - 2 / D.1 < (⌊Φ.marks z [] (j + 1) * D.1⌋₊ : ℝ) / D.1 := by
      have : Φ.marks z [] (j + 1) - 2 / D.1 = (Φ.marks z [] (j + 1) * D.1 - 2) / D.1 := by field_simp
      rw [this]; gcongr; linarith
    rw [abs_lt]; constructor <;> linarith

/-- **The root caller is near.** -/
theorem callers_root (hcap : CapSphere) {Φ : FanSpace T Z} (hstart : ∀ p, Φ.start = some p → 0 ≤ p.1 ∧ p.1 < p.2 ∧ p.2 ≤ 1) {ε : ℝ} (hε0 : 0 < ε)
    {u : Seeds} {z : Z} (F : Frame D) (hs : SameNumbers F.cap Φ u z) {m : ℕ} (hu : Unwrapped Φ ⌈1 / ε⌉₊ m z) (hk : m + 1 ≤ D.1)
    (hε : 2 / (D.1 : ℝ) < ε) (ha : |S03.diskVolume D.2 * areaUnit D.1 - (T.disk (Φ.node z [])).totalArea| < ε)
    (w : Option (ℕ × ℕ)) (hw : w = none ↔ Φ.start = none) : CallersNear Φ w 0 ε (D, u) F z := by
  have hk0 : 0 < D.1 := by omega
  have hkR : (0 : ℝ) < D.1 := by exact_mod_cast hk0
  intro a h1 _
  obtain rfl : a = [] := List.length_eq_zero_iff.1 (Nat.le_zero.1 h1)
  have hb : (Φ.rim z []).birth = [] := by change (startRim Φ.start).birth = []; cases Φ.start <;> rfl
  have hd : (startCaller F.cap u w).disk = F.cap.interior := by cases w <;> rfl
  have hp : (startCaller F.cap u w).poolKey = F.cap.interior.key := by cases w <;> rfl
  refine ⟨startCaller F.cap u w, rfl, ?_, ?_, ?_, ?_, ?_, fun h => absurd rfl h, ?_, fun j _ => ?_, fun j hj => ?_, fun h => absurd h (Nat.not_lt_zero _)⟩
  · rw [hd]
    change |(D.1 : ℝ) / D.1 - 1 * 1| < ε
    rw [div_self hkR.ne']; simpa using hε0
  · rw [hd]
    change |areaUnit D.1 * S03.diskVolume D.2 - (1 * 1) ^ 2 * _| < ε
    rw [mul_comm (areaUnit D.1)]
    simpa using ha
  · rw [hd]
    intro p hp
    obtain ⟨v, hv, h⟩ := P911.cell_closed hcap F.cap.interior hk0 (g := id)
      ⟨Function.injective_id, fun _ => rfl, fun _ => Iff.rfl, fun _ _ => rfl⟩ (fun _ => rfl) hp
    refine ⟨v, hv, ?_⟩
    change dist (F.place p) (OnePoint.some v) < ε
    rw [← h, dist_self]; exact hε0
  · have hf : Φ.Fresh z [] ↔ w = none := by rw [hw]; simp [FanSpace.Fresh, hb]
    rw [show decide (Φ.Fresh z []) = decide (w = none) from decide_eq_decide.2 hf]
    cases w <;> rfl
  · change _ = Φ.start.isNone
    cases w with
    | none => rw [hw.1 rfl]; rfl
    | some q =>
      have : Φ.start ≠ none := fun h => by cases hw.2 h
      cases h : Φ.start with
      | none => exact absurd h this
      | some _ => rfl
  · rw [hd]
    change |sourceSeed u F.cap.interior.key - _| < ε
    rw [hs.1, sub_self, abs_zero]; exact hε0
  · rw [hp, hb]
    change |targetSeed u F.cap.interior.key j - _| < ε
    rw [hs.2, sub_self, abs_zero]; exact hε0
  · exact entry_root F.cap hstart hs hu hk hε w hw (Nat.lt_ceil.2 hj)

end CriticalFK.P655
#print axioms CriticalFK.P655.callers_root
