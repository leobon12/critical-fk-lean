import CriticalFK.P1687Rim
import CriticalFK.P1648Outer

/-! P1687: a window of bounded width around the length after a designated bridge lies in one arc of a list or in none; and the two simplest lists: a
side of a caller above a height, and the rim of a caller. -/
noncomputable section
open Set MeasureTheory Filter Topology
open scoped Classical ENNReal NNReal
namespace CriticalFK.P1687
open I01 S08 P799 P961 P965 P1645 P872 P865 P1514 P1647
open P873 (IsCentral)

variable {Ω : Type} [MeasurableSpace Ω] {p : PrimaryData Ω} {ω : Ω} {m : MosaicMarks} {n q : S12.Address} {h : ℕ} {T : ℕ → List (ℕ × ℕ)}
  {e : MosaicTime → Prop} {K : (ℕ → ℤ) → Prop}

/-- The length after the jump. -/
abbrev len' (p : PrimaryData Ω) (ω : Ω) (h : ℕ) (m : MosaicMarks) (n : S12.Address) (i : ℕ) (s : F14.Side) (j : ℕ) : ℤ :=
  sideLen (p.finite j ω) n (stp p ω h m n (.afterJump i) j) s

/-- The entries of the side `s` in front of the jump whose heights differ from the length after it by at most `M` are not in the list, or they have
consecutive numbers in it. -/
def Flat (p : PrimaryData Ω) (ω : Ω) (h : ℕ) (m : MosaicMarks) (n : S12.Address) (i : ℕ) (s : F14.Side) (M : ℕ) (T : List (ℕ × ℕ)) (j : ℕ) : Prop :=
  AtS p ω h m n (.beforeJump i) j fun z =>
    (∀ k, len' p ω h m n i s j - M ≤ k → k ≤ len' p ω h m n i s j + M → ∀ d, ¬ Rel (z.frame.sideList s) T k d) ∨
    ∃ c τ : ℤ, (τ = 1 ∨ τ = -1) ∧ ∀ k, len' p ω h m n i s j - M ≤ k → k ≤ len' p ω h m n i s j + M → Rel (z.frame.sideList s) T k (c + τ * k)

theorem flat_of (S : Spot p ω h m) {i : ℕ} {r : MosaicRequest}
    (hi : (mosaicRequests h)[i]? = some r) (ha : r.address = n) (hj : r.isJump = true) {s : F14.Side}
    (hs : ∀ᶠ j in atTop, sideLen (p.finite j ω) n (stp p ω h m n (.afterJump i) j) s < sideLen (p.finite j ω) n (stp p ω h m n (.beforeJump i) j) s)
    (A : SideK p ω h m (Old p ω h m n (Early p ω h m n i)) T n (.beforeJump i)) (M : ℕ) : ∀ᶠ j in atTop, Flat p ω h m n i s M (T j) j := by
  have hn : Here p ω n := A.live.mono fun j ⟨c, z, h1, _⟩ => ⟨c, h1⟩
  obtain ⟨τ, hτ, L, h1, h2⟩ := A.side s
  have far : ∀ y, Old p ω h m n (Early p ω h m n i) y → ∀ᶠ j in atTop, y j ≤ len' p ω h m n i s j - M ∨ len' p ω h m n i s j + M < y j := fun y hy => by
    rcases (cls S.env.set n).sharp ((cls S.env.set n).sub (seen_len (.after hi ha hj) s) hy.kk) with k | k | k
    · exact (star S hn hi ha hj hs hy k).elim
    · exact (k.eventually_ge_atTop (M : ℤ)).mono fun j hj => .inl (by unfold len'; omega)
    · exact (k.eventually_lt_atBot (-(M : ℤ))).mono fun j hj => .inr (by unfold len'; omega)
  have all : ∀ᶠ j in atTop, ∀ a ∈ L, (a.1 j ≤ len' p ω h m n i s j - M ∨ len' p ω h m n i s j + M < a.1 j) ∧
      (a.2.1 j ≤ len' p ω h m n i s j - M ∨ len' p ω h m n i s j + M < a.2.1 j) :=
    (L.finite_toSet.eventually_all).2 fun a ha => (far _ (h1 a ha).1).and (far _ (h1 a ha).2.1)
  filter_upwards [all, h2, A.live] with j k1 k2 ⟨c, z, _, _, hz⟩
  refine ⟨z, hz, ?_⟩
  by_cases h0 : ∃ a ∈ L, a.1 j ≤ len' p ω h m n i s j - M ∧ len' p ω h m n i s j + M < a.2.1 j
  · obtain ⟨a, ha, h3, h4⟩ := h0
    exact .inr ⟨a.2.2 j, τ, hτ, fun k h5 h6 => (AtS.iff hz).1 ((k2 _ _).2 ⟨a, ha, by omega, by omega, rfl⟩)⟩
  · refine .inl fun k h5 h6 d h7 => ?_
    obtain ⟨a, ha, h8, h9, -⟩ := (k2 _ _).1 ⟨z, hz, h7⟩
    obtain ⟨h10, h11⟩ := k1 a ha
    exact h0 ⟨a, ha, by omega, by omega⟩

/-- The side `s` of the caller `n` at the step `l`, from the height `lo` on. -/
def band (x : PalmSample) (n : S12.Address) (l : ℕ) (s : F14.Side) (lo : ℕ) : List (ℕ × ℕ) :=
  ((mosaicState x n l).map fun z => (z.frame.sideList s).zipIdx.filter fun a => lo ≤ a.2).getD []

theorem mem_band {x : PalmSample} {l : ℕ} {s : F14.Side} {lo : ℕ} {z} (hz : mosaicState x n l = some z) {v d : ℕ} :
    (v, d) ∈ band x n l s lo ↔ (z.frame.sideList s)[d]? = some v ∧ lo ≤ d := by
  unfold band
  rw [hz, Option.map_some, Option.getD_some, List.mem_filter, List.mem_zipIdx_iff_getElem?, decide_eq_true_iff]

theorem band_rel {x : PalmSample} {l : ℕ} {s : F14.Side} {lo : ℕ} {z} (hz : mosaicState x n l = some z) (vz : z.Valid) (s' : F14.Side) (k d : ℤ) :
    Rel (z.frame.sideList s') (band x n l s lo) k d ↔ s' = s ∧ (lo : ℤ) ≤ k ∧ k < sideLen x n l s ∧ d = 0 + 1 * k := by
  rw [sideLen_eq hz]
  constructor
  · rintro ⟨q, v, b, rfl, rfl, h1, h2⟩
    obtain ⟨h3, h4⟩ := (mem_band hz).1 h2
    obtain ⟨rfl, rfl⟩ := side_unique vz.2.1 h1 h3
    have := (List.getElem?_eq_some_iff.1 h1).1
    exact ⟨rfl, by omega, by omega, by omega⟩
  · rintro ⟨rfl, h1, h2, rfl⟩
    obtain ⟨q, rfl⟩ := Int.eq_ofNat_of_zero_le ((Int.natCast_nonneg _).trans h1)
    have h3 : q < (z.frame.sideList s').length := by exact_mod_cast h2
    have h4 := List.getElem?_eq_getElem h3
    exact ⟨q, _, q, rfl, by omega, h4, (mem_band hz).2 ⟨h4, by omega⟩⟩

theorem band_old {x : PalmSample} {l : ℕ} {s : F14.Side} {lo : ℕ} {z} (hz : mosaicState x n l = some z) (vz : z.Valid) :
    OldBoundary (Lb (band x n l s lo)) z.disk := by
  refine oldBoundary_of_subset vz.1 fun v hv => ?_
  obtain ⟨⟨v, d⟩, h1, rfl⟩ := List.mem_map.1 hv
  exact (mem_boundary vz).2 (.inr (.inr ⟨s, d, ((mem_band hz).1 h1).1⟩))

theorem band_sideK (C : Cls K) {t : MosaicTime} (hl : Live p ω h m q t) (s : F14.Side) {lo : ℕ → ℕ} (h1 : K fun j => (lo j : ℤ))
    (h2 : K fun j => (sideLen (p.finite j ω) q (stp p ω h m q t j) s : ℤ)) :
    SideK p ω h m K (fun j => band (p.finite j ω) q (stp p ω h m q t j) s (lo j)) q t := by
  refine ⟨hl, ?_, fun s' => ⟨1, .inl rfl, ?_⟩⟩
  · filter_upwards [hl] with j ⟨c, z, k1, k2, k3⟩
    exact ⟨z, k3, band_old k3 (valid_state k1 k2 k3)⟩
  · by_cases h0 : s' = s
    · refine .one h1 h2 (C.const 0) ?_
      filter_upwards [hl] with j ⟨c, z, k1, k2, k3⟩ k d
      rw [AtS.iff k3, band_rel k3 (valid_state k1 k2 k3)]
      simp only [h0, true_and]
    · refine .none ?_
      filter_upwards [hl] with j ⟨c, z, k1, k2, k3⟩ k d
      rw [AtS.iff k3, band_rel k3 (valid_state k1 k2 k3)]
      exact fun h => h0 h.1

/-- **A side above a height is anchored.** -/
theorem band_anch (Z : Setting p ω h m) {t : MosaicTime} (hc : IsCut h q t) (hl : Live p ω h m q t) (s : F14.Side) {lo : ℕ → ℕ}
    (h1 : KK p ω h m q fun j => (lo j : ℤ)) : Anch p ω h m (fun j => band (p.finite j ω) q (stp p ω h m q t j) s (lo j)) q t := by
  have A := band_sideK (cls Z q) hl s h1 (seen_len hc s)
  have no : ∀ᶠ j in atTop, ∃ z, mosaicState (p.finite j ω) q (stp p ω h m q t j) = some z ∧
      ∀ d, ¬ Has (band (p.finite j ω) q (stp p ω h m q t j) s (lo j)) z.frame.active d ∧ ¬ Has (band (p.finite j ω) q (stp p ω h m q t j) s (lo j)) z.frame.target d := by
    filter_upwards [hl] with j ⟨c, z, k1, k2, k3⟩
    have vz := valid_state k1 k2 k3
    refine ⟨z, k3, fun d => ⟨?_, ?_⟩⟩
    · rintro ⟨b, -, k4⟩; exact active_side vz.2.1 ((mem_band k3).1 k4).1 rfl
    · rintro ⟨b, -, k4⟩; exact target_side vz.2.1 ((mem_band k3).1 k4).1 rfl
  refine ⟨hc, A.live, A.old, A.side, fun σ y _ _ => .none ?_, fun σ y _ _ => .none ?_⟩
  · filter_upwards [no] with j ⟨z, k1, k2⟩ d b k3
    rw [AtS.iff k1] at k3; exact (k2 d).1 k3.1
  · filter_upwards [no] with j ⟨z, k1, k2⟩ d b k3
    rw [AtS.iff k1] at k3; exact (k2 d).2 k3.1

/-- The rim of a caller with its places. -/
def rimL (x : PalmSample) (n : S12.Address) : List (ℕ × ℕ) := ((mosaicCaller x n).map fun c => c.disk.boundary.zipIdx).getD []

theorem mem_rimL {x : PalmSample} {c} (hc : mosaicCaller x n = some c) {v d : ℕ} : (v, d) ∈ rimL x n ↔ c.disk.boundary[d]? = some v := by
  simp [rimL, hc, List.mem_zipIdx_iff_getElem?]

theorem rimL_rimK (E : Env p ω h m) (C : Cls K) (hn : Named (mosaicRequests h) n) (hN : K fun j => rimLen (p.finite j ω) n) :
    RimK p ω K (fun j => rimL (p.finite j ω) n) n := by
  have hp := trace_pos E hn
  refine ⟨?_, 1, .inl rfl, .one (C.const 0) hN (C.const 0) ?_⟩
  · filter_upwards [hp] with j ⟨c, h1, h2⟩
    refine ⟨c, h1, h2, oldBoundary_of_subset (P1648.disk_inj h1 h2) fun v hv => ?_⟩
    obtain ⟨⟨v, d⟩, h3, rfl⟩ := List.mem_map.1 hv
    exact List.mem_of_getElem? ((mem_rimL h1).1 h3)
  · filter_upwards [hp] with j ⟨c, h1, h2⟩ k d
    have hnd := P656.boundary_nodup c.disk (P1648.disk_inj h1 h2)
    have hN : rimLen (p.finite j ω) n = c.disk.boundary.length := by rw [rimLen_eq h1, P656.boundary_length]
    rw [hN]
    constructor
    · rintro ⟨c', h3, q, v, b, rfl, rfl, h4, h5⟩
      cases h1.symm.trans h3
      have h5 := (mem_rimL h1).1 h5
      have h6 := (List.getElem?_eq_some_iff.1 h4).1
      obtain rfl := (List.Nodup.getElem?_inj h6 hnd).1 (h4.trans h5.symm)
      exact ⟨by omega, by omega, by omega⟩
    · rintro ⟨h3, h4, rfl⟩
      obtain ⟨q, rfl⟩ := Int.eq_ofNat_of_zero_le h3
      have h5 := List.getElem?_eq_getElem (l := c.disk.boundary) (i := q) (by exact_mod_cast h4)
      exact ⟨c, h1, q, _, q, rfl, by omega, h5, (mem_rimL h1).2 h5⟩

end CriticalFK.P1687
