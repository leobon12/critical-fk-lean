import CriticalFK.P2020Shift
import CriticalFK.P1925Defs
import CriticalFK.P2019Rim
import CriticalFK.P1986

/-! P2020: along a run each marked reading has a limit in the unit of the scale, one of countably many numbers which depend on the scale s only. A place
off these numbers goes away from all readings; so it settles whether a caller may take the slot at this place. -/
noncomputable section
open Set Filter Topology
open scoped Classical NNReal BigOperators
namespace CriticalFK.P2020
open I01 S03 S08 P965 P873 P1893 P1920 P1649 P1988
open P1302 (callers childStep readsTarget)
open P1986 (Run Ix lims)

variable {c : FiniteChartCode} {Q : ℕ → ℝ} {M : ℕ → MosaicMarks} {X : ℕ → PalmSample} {s : ChartScales} {a : S12.Address}

/-- The integer combinations of the coordinates of the scale. -/
def Sums (c : FiniteChartCode) (s : ChartScales) : Set ℝ := range fun w : Ix c → ℤ => ∑ i, (w i : ℝ) * lims c s i

theorem sums_countable (c : FiniteChartCode) (s : ChartScales) : (Sums c s).Countable := countable_range _

theorem seen_lim (H : Run c Q M X s) (ha : a ∈ callers c) {y : ℕ → ℤ} (hy : Seen c Q M X a y) :
    ∃ l ∈ Sums c s, Tendsto (fun j => (y j : ℝ) / Q j) atTop (𝓝 l) := by
  obtain ⟨w, -, q, h⟩ := P1986.seen_cb H hy a ha (.of_forall fun _ => rfl)
  exact ⟨_, ⟨w, rfl⟩, P1986.comb_limit (H.free _) h⟩

theorem floor_lim (hQ : Tendsto Q atTop atTop) {θ : ℝ} (h : 0 < θ) : Tendsto (fun j => ((⌊θ * Q j⌋₊ : ℤ) : ℝ) / Q j) atTop (𝓝 θ) := by
  have h1 := (tendsto_nat_floor_mul_div_atTop h.le).comp hQ
  exact h1.congr fun j => by simp

/-- **A place off the countable set goes away from each reading.** -/
theorem place_far (H : Run c Q M X s) (ha : a ∈ callers c) {y : ℕ → ℤ} (hy : Seen c Q M X a y) {θ : ℝ} (h0 : 0 < θ) (hθ : θ ∉ Sums c s) :
    ∃ l : ℝ, l ≠ 0 ∧ Tendsto (fun j => (((⌊θ * Q j⌋₊ : ℤ) - y j : ℤ) : ℝ) / Q j) atTop (𝓝 l) := by
  obtain ⟨l, hl, h⟩ := seen_lim H ha hy
  refine ⟨θ - l, fun h => hθ (by rwa [show θ = l by linarith]), ?_⟩
  exact ((floor_lim H.scale h0).sub h).congr fun j => by push_cast; ring

theorem place_sharp (H : Run c Q M X s) (ha : a ∈ callers c) {y : ℕ → ℤ} (hy : Seen c Q M X a y) {θ : ℝ} (h0 : 0 < θ) (hθ : θ ∉ Sums c s) :
    Sharp fun j => (⌊θ * Q j⌋₊ : ℤ) - y j := by
  obtain ⟨l, hl, h⟩ := place_far H ha hy h0 hθ
  exact top_div H.scale hl h

/-- **The place of the slot number ⌊θ Q⌋** of the birth on the rim of a: one marked reading further. -/
theorem place_fixed (H : Run c Q M X s) (ha : a ∈ callers c) (hf : poolBirth (X 0) a ≠ a) {θ : ℝ} (h0 : 0 < θ) (hθ : θ ∉ Sums c s) :
    ∃ y, Seen c Q M X a y ∧ ∀ᶠ j in atTop, ∀ d, mosaicCaller (X j) a = some d → ⌊θ * Q j⌋₊ < d.originalRim.length →
      ∀ p v t : ℕ, Rim (X j) a p t → Elig (X j) a t → d.originalRim[v]? = some t → ((p : ℤ) = ⌊θ * Q j⌋₊ - y j ↔ v = ⌊θ * Q j⌋₊) := by
  obtain ⟨z, r, w, hz, hr, hw, hr0, hs⟩ := shift_ex H.firm _ a rfl ha hf
  obtain ⟨ρ, -, hρ⟩ := seen_lim H ha hr
  have hρ0 : 0 < ρ := by
    have h1 : 0 ≤ ρ := ge_of_tendsto hρ ((hr0.eventually_ge_atTop 0).mono fun j hj => div_nonneg (by exact_mod_cast hj) (by linarith [H.one j]))
    refine lt_of_le_of_ne h1 fun h => ?_
    obtain ⟨d, hd⟩ := (P1986.tame_all H ha hr).fixed (h ▸ hρ)
    obtain ⟨j, h2, h3⟩ := (hd.and (hr0.eventually_gt_atTop d)).exists
    exact h3.ne h2.symm
  have mul : ∀ q : ℤ, Seen c Q M X a fun j => q * r j := by
    intro q
    induction q with
    | zero => exact (Seen.const a 0).congr (.of_forall fun j => by simp)
    | succ q ih => exact (seen_plus ih hr).congr (.of_forall fun j => by dsimp only; ring)
    | pred q ih => exact (ih.sub hr).congr (.of_forall fun j => by dsimp only; ring)
  obtain ⟨q, hq⟩ := P1645.emod_fixed (z := fun j => (⌊θ * Q j⌋₊ : ℤ) + z j - w j) H.scale hρ0 hρ fun q => by
    obtain ⟨l, hl, h⟩ := place_far H ha ((seen_plus (mul q) hw).sub hz) h0 hθ
    exact .inr ⟨l, hl, h.congr fun j => by congr 2; ring⟩
  refine ⟨fun j => q * r j - z j, (mul q).sub hz, ?_⟩
  filter_upwards [hs, hq, hr0.eventually_gt_atTop 0] with j hs hq hr0 d hd hl p v t hp hE hv
  obtain ⟨h1, h2⟩ := hs d hd
  obtain ⟨⟨k, h3⟩, h4, h5⟩ := h2 p v t hp hE hv
  have h6 := Int.emod_nonneg ((⌊θ * Q j⌋₊ : ℤ) + z j - w j) hr0.ne'
  have h7 := Int.emod_lt_of_pos ((⌊θ * Q j⌋₊ : ℤ) + z j - w j) hr0
  rw [hq] at h6 h7
  have h8 := (List.getElem?_eq_some_iff.1 hv).1
  have none : ∀ e : ℤ, -r j < r j * e → r j * e < r j → r j * e = 0 := fun e a b => by
    have : e = 0 := by
      have h1 : -1 < e := by nlinarith
      have h2 : e < 1 := by nlinarith
      omega
    rw [this, mul_zero]
  constructor
  · intro h
    have := none (k - q) (by rw [mul_sub]; linarith [mul_comm (r j) q]) (by rw [mul_sub]; linarith [mul_comm (r j) q])
    rw [mul_sub] at this
    have := mul_comm (r j) q
    omega
  · rintro rfl
    have := none (k - q) (by rw [mul_sub]; linarith [mul_comm (r j) q]) (by rw [mul_sub]; linarith [mul_comm (r j) q])
    rw [mul_sub] at this
    have := mul_comm (r j) q
    omega

/-- What a caller may take, by the labels. -/
theorem may_slots {P : ℝ} {m : MosaicMarks} {x : PalmSample} (D : Draft c P m x) (ha : a ∈ callers c) {d} (hd : mosaicCaller x a = some d) (v : ℕ) :
    P1751.rimLen x (poolBirth x a) = d.originalRim.length ∧
      (P1925.May x (poolBirth x a) a v ↔ ∃ t, d.originalRim[v]? = some t ∧ May x a t) := by
  obtain ⟨D1, h1, h2, -⟩ := birth_of D ha hd
  refine ⟨by simp [P1751.rimLen, h1, h2], ?_⟩
  constructor
  · rintro ⟨D', e, t, g1, g2, g3, g4⟩
    cases h1.symm.trans g1
    exact ⟨t, h2 ▸ g3, e, g2, g4⟩
  · rintro ⟨t, g3, e, g2, g4⟩
    exact ⟨D1, e, t, h1, g2, h2.symm ▸ g3, g4⟩

/-- **Who may take the slot at a place off the countable set does not change along a run.** -/
theorem may_settles (H : Run c Q M X s) (ha : a ∈ callers c) {θ : ℝ} (h0 : 0 < θ) (hθ : θ ∉ Sums c s)
    (hv : ∀ j, ⌊θ * Q j⌋₊ < P1751.rimLen (X j) (poolBirth (X j) a)) : Settles fun j => P1925.May (X j) (poolBirth (X j) a) a ⌊θ * Q j⌋₊ := by
  have E := H.firm
  by_cases hf : poolBirth (X 0) a = a
  · -- a birth may take all but its source
    have h1 : Tendsto (fun j => (⌊θ * Q j⌋₊ : ℕ)) atTop atTop := tendsto_nat_floor_atTop.comp (H.scale.const_mul_atTop h0)
    refine .inl ((h1.eventually_gt_atTop 0).mono fun j hj => ?_)
    have D := (E.draft j).2
    have hfj : poolBirth (X j) a = a := by rw [(E.alike 0 j).birth _ ha]; exact hf
    obtain ⟨d, hd⟩ := caller_ex D ha
    obtain ⟨h2, h3⟩ := may_slots D ha hd ⌊θ * Q j⌋₊
    have h4 := hv j
    rw [h2] at h4
    refine h3.2 ⟨_, List.getElem?_eq_getElem h4, ?_⟩
    have h5 : (d.originalRim[⌊θ * Q j⌋₊]) ∈ d.disk.boundary :=
      (show ∀ t ∈ d.originalRim, t ∈ d.disk.boundary from fun t ht => by rwa [fresh_rim D ha hfj hd, List.mem_rotate] at ht) _ (List.getElem_mem h4)
    obtain ⟨p, hp⟩ := List.mem_iff_getElem?.1 h5
    obtain ⟨d', hd', h6⟩ := elig_fresh D ha hfj p _ ⟨d, hd, hp⟩
    cases hd.symm.trans hd'
    refine ⟨d, hd, h6, fun h => ?_⟩
    have h7 : d.originalRim[0]? = some d.active := by
      have hp := rim_pos D ha hd
      have hS := (caller_valid _ hd).2.2.resolve_right hp.ne'
      have hl : d.disk.boundary.length = d.disk.filling.1 := P656.boundary_length _
      rw [fresh_rim D ha hfj hd, List.getElem?_rotate (by rw [hl]; exact hp), zero_add, Nat.mod_eq_of_lt (by rw [hl]; exact hS),
        List.getElem?_eq_getElem (by rw [hl]; exact hS), FanCaller.active, List.getElem?_eq_getElem (by rw [hl]; exact hS)]; rfl
    obtain ⟨h8, h9⟩ := List.getElem?_eq_some_iff.1 h7
    have := ((orig_nodup D ha hd).getElem_inj_iff).1 (h.trans h9.symm)
    omega
  obtain ⟨y, hy, hp⟩ := place_fixed H ha hf h0 hθ
  obtain ⟨-, U, V, hU, hV, hS⟩ := span_ex E ha hf
  have less : ∀ r, Seen c Q M X a r → ∀ k : ℤ, Settles fun j => (⌊θ * Q j⌋₊ : ℤ) - y j - r j < k := fun r hr k =>
    (sharp_settles (place_sharp H ha (seen_plus hy hr) h0 hθ) k).congr (.of_forall fun j => by constructor <;> intro <;> omega)
  have h1 : Settles fun j => 0 ≤ (⌊θ * Q j⌋₊ : ℤ) - y j := (less _ (.const a 0) 0).not.congr (.of_forall fun j => by simp)
  have h2 := settles_list (p := fun r j => r j ≤ (⌊θ * Q j⌋₊ : ℤ) - y j) U fun r hr => (less r (hU r hr) 0).not.congr (.of_forall fun j => by
    constructor <;> intro <;> omega)
  have h3 := settles_list (p := fun r j => (⌊θ * Q j⌋₊ : ℤ) - y j < r j) V fun r hr => (less r (hV r hr) 0).congr (.of_forall fun j => by
    constructor <;> intro <;> omega)
  refine (h1.and (h2.and h3)).congr ?_
  filter_upwards [hp, hS] with j hp ⟨k1, k2, _⟩
  have D := (E.draft j).2
  obtain ⟨d, hd⟩ := caller_ex D ha
  obtain ⟨h4, h5⟩ := may_slots D ha hd ⌊θ * Q j⌋₊
  have h6 := hv j
  rw [h4] at h6
  have hp := hp d hd h6
  rw [h5]
  refine Iff.symm ?_
  constructor
  · rintro ⟨g0, g1, g2⟩
    obtain ⟨p, hpp⟩ := Int.eq_ofNat_of_zero_le g0
    simp only [hpp] at g1 g2 hp
    obtain ⟨t, ht⟩ := k2 p ⟨g1, g2⟩
    have hM := (k1 p t ht).2 ⟨g1, g2⟩
    obtain ⟨v, hv⟩ := List.mem_iff_getElem?.1 (may_rim hd hM)
    have := (hp p v t ht hM.elig hv).1 rfl
    exact ⟨t, this ▸ hv, hM⟩
  · rintro ⟨t, ht, hM⟩
    obtain ⟨p, hr⟩ := hM.elig.rim
    have := (hp p _ t hr hM.elig ht).2 rfl
    rw [← this]
    exact ⟨by positivity, (k1 p t hr).1 hM⟩

end CriticalFK.P2020
