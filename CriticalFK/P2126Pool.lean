import CriticalFK.P2126Rare
import CriticalFK.P1920Reads
import CriticalFK.P1804Side

/-! P2126: one finite sample. If the state at the birth of a caller is close to its limit, the eligible slots are the slots of one interval
of the old rim, up to its first slot. -/
noncomputable section
open Set MeasureTheory
open scoped Classical ENNReal
namespace CriticalFK.P2126
open I01 P564 P1192

variable {c : FiniteChartCode} {x : PalmSample} {P : ℝ} {m : MosaicMarks}

theorem fresh_key {a : S12.Address} {d} (hd : mosaicCaller x a = some d) (hf : d.fresh = true) : d.poolKey = d.disk.key := by
  rcases (P964.clear_mosaic a hd).shape with ⟨-,D,b,rfl⟩ | ⟨h,-⟩
  · rfl
  · rw [hf] at h; cases h

theorem fresh_rim {a : S12.Address} {d} (hd : mosaicCaller x a = some d) (hf : d.fresh = true) :
    d.originalRim.length = d.disk.filling.1 := by
  rcases (P964.clear_mosaic a hd).shape with ⟨-,D,b,rfl⟩ | ⟨h,-⟩
  · simp [freshCaller, P656.boundary_length]
  · rw [hf] at h; cases h

theorem chart_take {a : S12.Address} (ha : a ∈ chartCallers c) : ∃ r ∈ mosaicRequests c.key.requests, ∃ i ≤ r.address.length, r.address.take i = a := by
  obtain ⟨r,hr,ha⟩ := ha
  exact ⟨r,hr,a.length,ha.length_le,(List.prefix_iff_eq_take.1 ha).symm⟩

/-- Two births of the chart with one pool are one birth. -/
theorem birth_unique (hx : c.Realized x P m) {a b : S12.Address} (ha : a ∈ chartCallers c) (hb : b ∈ chartCallers c) {d e}
    (hd : mosaicCaller x a = some d) (he : mosaicCaller x b = some e) (h1 : d.fresh = true) (h2 : e.fresh = true)
    (h : d.poolKey = e.poolKey) : a = b := by
  obtain ⟨r,hr,i,hi,rfl⟩ := chart_take ha
  obtain ⟨s,hs,j,hj,rfl⟩ := chart_take hb
  rw [fresh_key hd h1, fresh_key he h2] at h
  exact hx.1.2.2.2.2.2.2.2.2.2 r hr s hs i hi j hj d e hd he h

/-- The first slot from the source on is the active slot. -/
theorem head_active {a : S12.Address} {d} (hd : mosaicCaller x a = some d) (h0 : 0 < d.disk.boundary.length) :
    (d.disk.boundary.rotate d.sourceIndex)[0]? = some d.active := by
  have hs : d.sourceIndex < d.disk.boundary.length := by
    rcases (P964.clear_mosaic a hd).shape with ⟨-,D,b,rfl⟩ | ⟨-,h⟩
    · have hl : (freshCaller x.2.1 D b).disk.boundary.length = D.filling.1 := P656.boundary_length D
      rw [hl] at h0 ⊢
      change P1311.spot D.filling.1 (sourceSeed x.2.1.2 D.key) < D.filling.1
      unfold P1311.spot cyclicSlot
      simp only [h0, dite_true, Option.map_some, Option.getD_some]
      exact Nat.mod_lt _ h0
    · rw [h]; exact h0
  rw [List.getElem?_rotate h0, Nat.zero_add, Nat.mod_eq_of_lt hs, FanCaller.active, List.getElem?_eq_getElem hs]
  rfl

/-- **The slots which are eligible at a birth.** -/
theorem eligible_interval {a : S12.Address} {d} (hd : mosaicCaller x a = some d) {η : ℝ} {g : EntryFrame}
    (h : PointNear η P x (d,d.disk.boundary.rotate d.sourceIndex) g) : ∃ lo n : ℕ, lo + n ≤ d.originalRim.length ∧
      |(lo : ℝ) / d.originalRim.length - g.lo| < η ∧ |((lo + n : ℕ) : ℝ) / d.originalRim.length - g.hi| < η ∧
      ∀ i (hi : i < d.originalRim.length), (d.originalRim[i] ∈ d.eligible ∧ d.originalRim[i] ≠ d.active → lo ≤ i ∧ i < lo + n) ∧
        (lo < i → i < lo + n → d.originalRim[i] ∈ d.eligible ∧ d.originalRim[i] ≠ d.active) := by
  obtain ⟨-,-,-,-,lo,n,st,h1,h2,h3,h4,h5,h6,-⟩ := h
  dsimp only at h1 h2 h3 h4 h5 h6
  have hc := P964.clear_mosaic a hd
  have hn : (d.disk.boundary.rotate d.sourceIndex).Nodup := List.nodup_rotate.2 (P1804.rim_nodup hd)
  refine ⟨lo,n,h1,h5,h6,fun i hi => ⟨fun ⟨e1,e2⟩ => ?_,fun e1 e2 => ?_⟩⟩
  · have hb : d.originalRim[i] ∈ d.disk.boundary := ((hc.el _).1 e1).2
    have h0 : 0 < d.disk.boundary.length := List.length_pos_of_mem hb
    obtain ⟨q,hq⟩ := List.mem_iff_getElem?.1 (List.mem_rotate.2 hb : d.originalRim[i] ∈ d.disk.boundary.rotate d.sourceIndex)
    have hq0 : 0 < q := by
      refine Nat.pos_of_ne_zero fun hq0 => e2 ?_
      rw [hq0, head_active hd h0] at hq
      exact (Option.some.inj hq).symm
    obtain ⟨k1,k2⟩ := (h3 q _ hq0 hq).1 e1
    have h7 := h4 (q - st) d.originalRim[i] (by omega) (by rw [Nat.add_sub_cancel' k1]; exact hq)
    rw [hc.nodup.idxOf_getElem] at h7
    omega
  · have hl : st + (i - lo) < (d.disk.boundary.rotate d.sourceIndex).length := by omega
    have hq := List.getElem?_eq_getElem hl
    have h7 := h4 (i - lo) _ (by omega) hq
    have h8 := (h3 _ _ (by omega) hq).2 ⟨by omega,by omega⟩
    have h9 : d.originalRim[i] = (d.disk.boundary.rotate d.sourceIndex)[st + (i - lo)] := by
      have hm := ((hc.el _).1 h8).1
      have := List.getElem_idxOf (List.idxOf_lt_length_iff.2 hm)
      rw [← this]
      congr 1
      omega
    have h0 : 0 < d.disk.boundary.length := by rw [List.length_rotate] at hl; omega
    refine ⟨h9 ▸ h8,fun e3 => ?_⟩
    have h10 := head_active hd h0
    rw [← e3, h9] at h10
    obtain ⟨h11,h12⟩ := List.getElem?_eq_some_iff.1 h10
    have := hn.getElem_inj_iff.1 h12
    omega

/-- The slot of a seed, as a place of the rim. -/
theorem seed_place {a : S12.Address} {d} (hd : mosaicCaller x a = some d) (h0 : 0 < d.originalRim.length) {u : ℝ} (hu : u ∈ Ico (0:ℝ) 1) :
    ∃ hi : ⌊u * d.originalRim.length⌋₊ < d.originalRim.length, seedSlot d u = some d.originalRim[⌊u * d.originalRim.length⌋₊] ∧
      rimPlace d (seedSlot d u) = (⌊u * d.originalRim.length⌋₊ : ℝ) / d.originalRim.length := by
  have hN : (0:ℝ) < d.originalRim.length := by exact_mod_cast h0
  have hi : ⌊u * d.originalRim.length⌋₊ < d.originalRim.length := by
    rw [Nat.floor_lt (mul_nonneg hu.1 hN.le)]
    exact (mul_lt_iff_lt_one_left hN).2 hu.2
  have hs : seedSlot d u = some d.originalRim[⌊u * d.originalRim.length⌋₊] := by
    simp [seedSlot, cyclicSlot, h0, Nat.mod_eq_of_lt hi]
  refine ⟨hi,hs,?_⟩
  rw [hs]
  simp [rimPlace, (P964.clear_mosaic a hd).nodup.idxOf_getElem _ hi]

/-- A label is the place of its seed, up to one slot. -/
theorem place_near {a : S12.Address} {d} (hd : mosaicCaller x a = some d) (h0 : 0 < d.originalRim.length) {u : ℝ} (hu : u ∈ Ico (0:ℝ) 1) :
    |rimPlace d (seedSlot d u) - u| ≤ 1 / d.originalRim.length := by
  have hN : (0:ℝ) < d.originalRim.length := by exact_mod_cast h0
  obtain ⟨-,-,h⟩ := seed_place hd h0 hu
  have h1 := Nat.floor_le (mul_nonneg hu.1 hN.le)
  have h2 := Nat.lt_floor_add_one (u * d.originalRim.length)
  rw [h, abs_le]
  constructor
  · rw [neg_le_sub_iff_le_add, ← add_div, le_div_iff₀ hN]; exact h2.le
  · rw [sub_le_iff_le_add, div_le_iff₀ hN, add_mul, one_div_mul_cancel hN.ne']; linarith

theorem pool_label {a : S12.Address} {d} (hd : mosaicCaller x a = some d) (k : ℕ) :
    poolLabel x a k = rimPlace d (seedSlot d (targetSeed x.2.1.2 d.poolKey k)) := by
  simp only [poolLabel, labelIn, hd, Option.map_some, Option.getD_some]
  rfl

/-- A label is the value of its mark over the length of the rim. -/
theorem label_mark {a : S12.Address} {d} (hd : mosaicCaller x a = some d) (k : ℕ) :
    poolLabel x a k = (birthMarkValue x (a,k+1) : ℝ) / d.originalRim.length := by
  simp only [poolLabel, labelIn, hd, Option.map_some, Option.getD_some, rimPlace, birthMarkValue]
  cases d.targetAt x.2.1 k <;> simp

theorem target_slot {d} (k : ℕ) : d.targetAt x.2.1 k = seedSlot (M := ST1.representative x.2.1.1.1) d (targetSeed x.2.1.2 d.poolKey k) := rfl

#print axioms eligible_interval
end CriticalFK.P2126
