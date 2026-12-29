import CriticalFK.P1494Read

/-! P1929: a code of at most four lines runs on four flags, two from each end. -/
noncomputable section
open Set
open scoped Classical
namespace CriticalFK.P1929
open I01 S03 ST1

/-- At time `k / length` the path is at the start of line `k`. -/
theorem poly_start {n : ℕ} (s : ST1.Sample (ST4.size n)) (b : ST1.Sphere) {w : PolygonalCode} {k : ℕ} (hk : k < w.length) :
    polygonalPoint s b w ((k : ℝ)/w.length) = flagLinePoint s (w[k]?.getD (0,(0,0),(0,0))) 0 := by
  have hw : w ≠ [] := by rintro rfl; simp at hk
  have hl : (0 : ℝ) < w.length := by exact_mod_cast (Nat.zero_le k).trans_lt hk
  have h1 : (k : ℝ)/w.length ≤ 1 := by rw [div_le_one hl]; exact_mod_cast hk.le
  have h0 : (0 : ℝ) ≤ (k : ℝ)/w.length := by positivity
  have h2 : max 0 (min 1 ((k : ℝ)/w.length)) * w.length = k := by
    rw [min_eq_right h1, max_eq_right h0, div_mul_cancel₀ _ hl.ne']
  simp only [polygonalPoint, ite_eq_right hw, h2, Nat.floor_natCast]
  rw [min_eq_left (by omega), sub_self]

/-- Every point of the path lies on one of the lines. -/
theorem poly_line {n : ℕ} (s : ST1.Sample (ST4.size n)) (b : ST1.Sphere) {w : PolygonalCode} (hw : w ≠ []) (t : ℝ) :
    ∃ k < w.length, ∃ v, polygonalPoint s b w t = flagLinePoint s (w[k]?.getD (0,(0,0),(0,0))) v := by
  have h : 1 ≤ w.length := List.length_pos_iff.mpr hw
  simp only [polygonalPoint, ite_eq_right hw]
  exact ⟨_, by omega, _, rfl⟩

theorem origin_flag {n : ℕ+} {M : ST1.Decorated n} (T : EmbeddedDisk M) : ∃ t, T.tip ∈ range (flagInclusion M.1.val t) := by
  unfold EmbeddedDisk.tip
  cases boundaryDart T.filling.2 0 with
  | none => exact ⟨T.anchor, _, rfl⟩
  | some a =>
    change ∃ t, sideOrigin M (T.dart a) ∈ _
    cases T.dart a with
    | inl t => exact ⟨t, _, rfl⟩
    | inr q => exact ⟨_, _, rfl⟩

theorem four {p : ℕ} {D : Disk p} (J : JoinedDisk p D) {w : PolygonalCode} (hl : w.length ≤ 4) (hv : w.Valid J.sample)
    {x y : FlagSphere (representative J.sample.1).1.val} {S : Set (FlagSphere (representative J.sample.1).1.val)}
    (h0 : polygonalPoint J.sample (J.place x) w 0 = J.place x) (h1 : polygonalPoint J.sample (J.place x) w 1 = J.place y)
    (hS : ∀ t ∈ Icc (0:ℝ) 1, polygonalPoint J.sample (J.place x) w t ∈ J.place '' S)
    (ht : ∃ t, x ∈ range (flagInclusion (representative J.sample.1).1.val t)) :
    let R := fun t => range (flagInclusion (representative J.sample.1).1.val t)
    ∃ f : Fin 4 → Flag (ST4.size J.index),
      (∀ t ∈ Icc (0:ℝ) 1, ∃ z ∈ S, z ∈ ⋃ i, R (f i) ∧ polygonalPoint J.sample (J.place x) w t = J.place z) ∧
      x ∈ R (f 0) ∧ y ∈ R (f 3) ∧ (R (f 0) ∩ R (f 1) ∩ S).Nonempty ∧ (R (f 3) ∩ R (f 2) ∩ S).Nonempty := by
  intro R
  have inj := P1494.place_inj (J := J)
  by_cases hw : w = []
  · obtain ⟨t, ht⟩ := ht
    subst hw
    have hxy : y = x := by rw [polygonalPoint_empty] at h1; exact (inj h1).symm
    have hx : x ∈ S := by
      obtain ⟨z, hz, h⟩ := hS 0 ⟨le_rfl, zero_le_one⟩
      rw [polygonalPoint_empty] at h; exact inj h ▸ hz
    subst hxy
    exact ⟨fun _ => t, fun _ _ => ⟨y, hx, mem_iUnion.2 ⟨0, ht⟩, polygonalPoint_empty _ _ _⟩, ht, ht, ⟨y, ⟨ht, ht⟩, hx⟩,
      ⟨y, ⟨ht, ht⟩, hx⟩⟩
  have hL : 0 < w.length := List.length_pos_iff.2 hw
  let g : ℕ → Flag (ST4.size J.index) := fun k => numberedFlag J.index (w[k]?.getD (0,(0,0),(0,0))).1
  -- a point which is read on line k lies in flag k
  have on : ∀ {k v z}, flagLinePoint J.sample (w[k]?.getD (0,(0,0),(0,0))) v = J.place z → z ∈ R (g k) :=
    fun h => ⟨_, inj h⟩
  have start : ∀ k < w.length, ∃ z ∈ S, flagLinePoint J.sample (w[k]?.getD (0,(0,0),(0,0))) 0 = J.place z := by
    intro k hk
    have hl : (0 : ℝ) < w.length := by exact_mod_cast hL
    obtain ⟨z, hz, h⟩ := hS ((k:ℝ)/w.length) ⟨by positivity, by rw [div_le_one hl]; exact_mod_cast hk.le⟩
    exact ⟨z, hz, by rw [h, poly_start _ _ hk]⟩
  have same : ∀ k < w.length, (R (g k) ∩ R (g k) ∩ S).Nonempty := fun k hk =>
    let ⟨z, hz, h⟩ := start k hk; ⟨z, ⟨on h, on h⟩, hz⟩
  have joint : ∀ k, k+1 < w.length → (R (g k) ∩ R (g (k+1)) ∩ S).Nonempty := fun k hk =>
    let ⟨z, hz, h⟩ := start (k+1) hk; ⟨z, ⟨on ((hv.2 k hk).trans h), on h⟩, hz⟩
  have a0 : x ∈ R (g 0) := on ((P1285.poly_zero J.sample hw _).symm.trans h0)
  have a1 : y ∈ R (g (w.length-1)) := on ((P1285.poly_one J.sample hw _).symm.trans h1)
  have all : ∀ f : Fin 4 → Flag (ST4.size J.index), (∀ k < w.length, ∃ i, f i = g k) →
      ∀ t ∈ Icc (0:ℝ) 1, ∃ z ∈ S, z ∈ ⋃ i, R (f i) ∧ polygonalPoint J.sample (J.place x) w t = J.place z := by
    intro f hf t ht
    obtain ⟨z, hz, h⟩ := hS t ht
    obtain ⟨k, hk, v, h2⟩ := poly_line J.sample (J.place x) hw t
    obtain ⟨i, hi⟩ := hf k hk
    exact ⟨z, hz, mem_iUnion.2 ⟨i, hi ▸ on (h2.symm.trans h.symm)⟩, h.symm⟩
  have hc : w.length = 1 ∨ w.length = 2 ∨ w.length = 3 ∨ w.length = 4 := by omega
  have flip : ∀ {a b}, (R a ∩ R b ∩ S).Nonempty → (R b ∩ R a ∩ S).Nonempty := fun h => by rwa [inter_comm (R _)] 
  rcases hc with h | h | h | h <;> rw [h] at a1 start same joint
  · exact ⟨![g 0, g 0, g 0, g 0], all _ fun k hk => ⟨0, by obtain rfl : k = 0 := by omega
                                                           rfl⟩, a0, a1, same 0 (by omega), same 0 (by omega)⟩
  · refine ⟨![g 0, g 0, g 1, g 1], all _ fun k hk => ?_, a0, a1, same 0 (by omega), same 1 (by omega)⟩
    rw [h] at hk
    interval_cases k
    exacts [⟨0, rfl⟩, ⟨2, rfl⟩]
  · refine ⟨![g 0, g 1, g 1, g 2], all _ fun k hk => ?_, a0, a1, joint 0 (by omega), flip (joint 1 (by omega))⟩
    rw [h] at hk
    interval_cases k
    exacts [⟨0, rfl⟩, ⟨1, rfl⟩, ⟨3, rfl⟩]
  · refine ⟨![g 0, g 1, g 2, g 3], all _ fun k hk => ?_, a0, a1, joint 0 (by omega), flip (joint 2 (by omega))⟩
    rw [h] at hk
    interval_cases k
    exacts [⟨0, rfl⟩, ⟨1, rfl⟩, ⟨2, rfl⟩, ⟨3, rfl⟩]

end CriticalFK.P1929
