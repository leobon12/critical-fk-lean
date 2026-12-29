import CriticalFK.P2181Same
import CriticalFK.P1681Rings
import CriticalFK.P1646
import CriticalFK.P2135

/-! P2181: the numbers in the two interfaces of a slice of a ring are 0, 1, 2, … (0 may be missing), and their number over the scale converges (`slice_full`): `Full` for the sources of `P2153.Gap6`. -/
set_option autoImplicit false
noncomputable section
open Set MeasureTheory Filter Topology
open scoped Classical
namespace CriticalFK.P2181
open I01 P965 P1645 P1647 P1648 P1514 P865 P872

/-- The interface has a positive length in the limit, and the numbers 0, 1, 2, …; only 0 may be missing. -/
def Long (P : ℕ → ℝ) (F : ℕ → List (ℕ × ℕ)) : Prop :=
  Full P F ∧ ∃ L, 0 < L ∧ Tendsto (fun j => ((F j).length : ℝ) / P j) atTop (𝓝 L)

theorem full_of {P : ℕ → ℝ} {F : ℕ → List (ℕ × ℕ)} (hP : Tendsto P atTop atTop) {n : ℕ → ℕ} {L : ℝ} (h0 : 0 < L) (hn : Tendsto (fun j => (n j : ℝ) / P j) atTop (𝓝 L))
    (h : ∀ᶠ j in atTop, (F j).Pairwise (fun a b => a.2 < b.2) ∧ (∀ d, 1 ≤ d → d < n j → ∃ v, (v,d) ∈ F j) ∧ ∀ v d, (v,d) ∈ F j → d < n j) : Long P F := by
  have key : ∀ᶠ j in atTop, n j ≤ (F j).length + 1 ∧ (F j).length ≤ n j := by
    filter_upwards [h] with j ⟨h1, h2, h3⟩
    have nd : ((F j).map Prod.snd).Nodup := by
      rw [List.Nodup, List.pairwise_map]; exact h1.imp fun h => h.ne
    constructor
    · have hs : (List.range' 1 (n j - 1)) ⊆ (F j).map Prod.snd := fun d hd => by
        obtain ⟨k1, k2⟩ := List.mem_range'_1.1 hd
        obtain ⟨v, hv⟩ := h2 d k1 (by omega)
        exact List.mem_map.2 ⟨_, hv, rfl⟩
      have := (List.subperm_of_subset List.nodup_range' hs).length_le
      rw [List.length_range', List.length_map] at this; omega
    · have hs : (F j).map Prod.snd ⊆ List.range (n j) := fun d hd => by
        obtain ⟨⟨v, d'⟩, ha, rfl⟩ := List.mem_map.1 hd
        exact List.mem_range.2 (h3 v d' ha)
      have := (List.subperm_of_subset nd hs).length_le
      rwa [List.length_range, List.length_map] at this
  have hinv : Tendsto (fun j => (1 : ℝ) / P j) atTop (𝓝 0) := tendsto_const_nhds.div_atTop hP
  have hl : Tendsto (fun j => ((F j).length : ℝ) / P j) atTop (𝓝 L) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' (g := fun j => ((n j : ℝ) - 1) / P j) (by simpa [sub_div] using hn.sub hinv) hn ?_ ?_
    · filter_upwards [key, hP.eventually_gt_atTop 0] with j a1 a2
      exact div_le_div_of_nonneg_right (by have : (n j : ℝ) ≤ (F j).length + 1 := by exact_mod_cast a1.1
                                           linarith) a2.le
    · filter_upwards [key, hP.eventually_gt_atTop 0] with j a1 a2
      exact div_le_div_of_nonneg_right (by exact_mod_cast a1.2) a2.le
  refine ⟨⟨⟨L, hl⟩, ?_⟩, L, h0, hl⟩
  filter_upwards [h, key] with j ⟨_, h2, h3⟩ a1
  exact ⟨fun d k1 k2 => h2 d k1 (by omega), fun v d hv => by have := h3 v d hv; omega⟩

theorem zip_part {B : List ℕ} {f : ℕ → ℕ} {u w : ℕ} {S : List (ℕ × ℕ)} (hS : S = (arc B f u w).zipIdx) :
    S.Pairwise (fun a b => a.2 < b.2) ∧ (∀ d, 1 ≤ d → d < w - u → ∃ v, (v,d) ∈ S) ∧ ∀ v d, (v,d) ∈ S → d < w - u := by
  refine ⟨by rw [hS]; simpa using zip_sorted _ fun _ => true, fun d _ hd => ⟨B[f (u + d)]?.getD 0, ?_⟩, fun v d hv => ?_⟩
  · rw [mem_zip hS]; unfold arc; exact get_range.2 ⟨hd, rfl⟩
  · rw [mem_zip hS] at hv; unfold arc at hv; exact (get_range.1 hv).1

variable {Ω : Type} [MeasurableSpace Ω] {p : PrimaryData Ω} {ω : Ω} {h : ℕ} {m : MosaicMarks}

/-- **Slices are full.** -/
theorem slice_full (E : Env p ω h m) (hb : SliceBalance p ω) {i : ℕ} {r : MosaicRequest} (hi : (mosaicRequests h)[i]? = some r) (hc : P1681.Cuts r) {k : ℕ} (hk : k < 2) :
    Long p.scale fun j => chartInterface (p.finite j ω) (p.scale j) h m (i, true, k) := by
  have hv := E.set.legal.at hi
  have hP : Tendsto p.scale atTop atTop := E.set.ready.base.scale
  obtain ⟨y, hy, hy1, hy2⟩ := P1681.ring_limits E.set.ready hb E.set.legal hi hc
  have dif : ∀ (b : Bool) (t t' : MosaicTime), 0 ≤ mosaicTime m t → mosaicTime m t < mosaicTime m t' → mosaicTime m t' ≤ 1 →
      0 < y * mosaicTime m t' - y * mosaicTime m t ∧
      Tendsto (fun j => ((P1681.ringNum (p.finite j ω) (p.scale j) h m b i t' - P1681.ringNum (p.finite j ω) (p.scale j) h m b i t : ℕ) : ℝ) / p.scale j) atTop
        (𝓝 (y * mosaicTime m t' - y * mosaicTime m t)) := fun b t t' h0 h1 h2 => by
    have h3 : 0 < y * mosaicTime m t' - y * mosaicTime m t := by nlinarith
    have := P1311.natsub_limit hP (hy2 b t' (h0.trans h1.le) h2) (hy2 b t h0 (h1.le.trans h2))
    rw [max_eq_left h3.le] at this
    exact ⟨h3, this⟩
  rcases hc with ⟨a, b, rfl⟩ | ⟨n, ε, a, b, rfl⟩
  · obtain ⟨j₀, h0⟩ := hv.exists
    obtain ⟨-, -, -, -, h2, h1⟩ := P2135.central_cuts h0
    have hp := (P1514.cuts_nonneg (.inr ⟨a, b, rfl⟩) h0).1
    have G := central_ev E hi
    rcases k with - | - | k
    · obtain ⟨d1, d2⟩ := dif false a b hp h1 h2
      refine full_of hP d1 d2 ?_
      filter_upwards [G, hv] with j ⟨pair, _, _, hp, _⟩ hv
      have := zip_part (central_read hi hv hp).2.2.1
      simpa only [P1681.ringNum, P1681.ringLen_central hi, Bool.false_eq_true, ite_false] using this
    · obtain ⟨d1, d2⟩ := dif true a b hp h1 h2
      refine full_of hP d1 d2 ?_
      filter_upwards [G, hv] with j ⟨pair, _, _, hp, _⟩ hv
      have := zip_part (central_read hi hv hp).2.2.2.1
      simpa only [P1681.ringNum_central hi] using this
    · omega
  · obtain ⟨j₀, h0⟩ := hv.exists
    obtain ⟨-, -, -, -, h2, h1⟩ := P2135.chunk_cuts h0
    have hp := (P1514.cuts_nonneg (.inl rfl) h0).1
    have hr : isRing (.chunk n ε a b) = true := rfl
    rcases k with - | - | k
    · obtain ⟨d1, d2⟩ := dif false a b hp h1 h2
      refine full_of hP d1 d2 ?_
      filter_upwards [hv, ring_state E hi hr] with j hv ⟨c, z, e, s, runs, k1, k2, k3, k4, k5, k6, k7, k8⟩
      have hw : e.after.Valid := valid_state k1 k2 k5
      obtain ⟨f1, f2, -, -, f5, f6⟩ := outer_one hi hr hv k1 k2 k3 k7 (by omega) hw k4
      obtain ⟨z', e', s', runs', g1, -, g3, -, -, ⟨ρ, -, g4⟩, -⟩ := face_read hi hr hv
      have e1 : P1681.ringNum (p.finite j ω) (p.scale j) h m false i b - P1681.ringNum (p.finite j ω) (p.scale j) h m false i a =
          ⌊(runs.length : ℝ) * (cuts m (.chunk n ε a b)).2⌋₊ - ⌊(runs.length : ℝ) * (cuts m (.chunk n ε a b)).1⌋₊ := by
        simp only [P1681.ringNum, P1681.ringLen_chunk hi k3 k7, Bool.false_eq_true, ite_false]; rfl
      rw [e1]
      refine ⟨by rw [g4]; exact zip_sorted _ _, fun d d1 d2 => ?_, fun v d hv => ?_⟩
      · obtain ⟨q, v, u, -, q2, -, q4⟩ := (f5 (d + low0 s runs.length ⌊(runs.length : ℝ) * (cuts m (.chunk n ε a b)).1⌋₊ ⌊(runs.length : ℝ) * (cuts m (.chunk n ε a b)).2⌋₊ - 1) d).2
          ⟨by omega, by omega, by ring⟩
        obtain rfl : u = d := by exact_mod_cast q2
        exact ⟨v, q4⟩
      · obtain ⟨q, hq⟩ := List.getElem?_of_mem (f6 v (List.mem_map.2 ⟨_, hv, rfl⟩)).1
        have := (f5 q d).1 ⟨q, v, d, rfl, rfl, hq, hv⟩
        omega
    · obtain ⟨d1, d2⟩ := dif true a b hp h1 h2
      refine full_of hP d1 d2 ?_
      filter_upwards [hv, ring_state E hi hr] with j hv ⟨c, z, e, s, runs, k1, k2, k3, k4, k5, k6, k7, k8⟩
      obtain ⟨z', e', s', runs', g1, -, g3, g5, g6, -, g4, -⟩ := face_read hi hr hv
      cases k3.1.symm.trans g1.1; cases k3.2.symm.trans g1.2; cases k7.symm.trans g3
      have e2 : ∀ t, P1681.ringNum (p.finite j ω) (p.scale j) h m true i t = innerBefore (facePanel (p.finite j ω).2.1 z e) ⌊(runs.length : ℝ) * mosaicTime m t⌋₊ :=
        fun t => P1681.ringNum_chunk hi k3 k7
      have top : innerBefore (facePanel (p.finite j ω).2.1 z e) runs.length = runs.sum := (P1646.face_places _ _ _ z e s runs k3.1 k3.2 k7).2.1
      have q1 := inner_mono (facePanel (p.finite j ω).2.1 z e) g5.le
      have q2 := inner_mono (facePanel (p.finite j ω).2.1 z e) g6
      rw [top] at q2
      have := zip_part g4
      rw [e2, e2]
      simp only [P1514.cuts] at q1 q2 this
      split_ifs at this with hs
      · exact this
      · have e3 : ∀ A B C : ℕ, A ≤ B → B ≤ C → C - A - (C - B) = B - A := fun A B C _ _ => by omega
        rw [e3 _ _ _ q1 q2] at this
        exact this
    · omega

end CriticalFK.P2181
