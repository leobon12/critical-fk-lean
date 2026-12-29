import CriticalFK.P1929States
import CriticalFK.P1929Path
import CriticalFK.P1929Short
import CriticalFK.P1488Plan
import CriticalFK.P1494Match

/-! P1929: `P1488.GapCurve`: the curve of a completion runs in the exposed part of the drawn trace, on four flags a step. -/
noncomputable section
open Set
open scoped Classical
namespace CriticalFK.P1929
open I01 S03 ST1 P506 P579 P1488

theorem code_zero {p : ℕ} {D : Disk p} (J : JoinedDisk p D) (c : F14.DiskCode) (T U : EmbeddedDisk (representative J.sample.1)) :
    polygonalPoint J.sample (J.place T.tip) (advanceCode J c T U) 0 = J.place T.tip := by
  by_cases h : ∃ w, DrawsAdvance J c T U w
  · exact (P506.advanceCode_spec J c T U h).2.1
  · rw [P506.advanceCode_eq_nil_of_no_drawing J c T U h, polygonalPoint_empty]

/-- The point at one time, with the clamps worked out. -/
theorem point_eq {red : Bool} {p : ℕ} {D : Disk p} {J : JoinedDisk p D} {coins : ℕ → Bool} {N : ℕ}
    (hl : (Coloured.segmentAt red J coins).length = N + 1) {v u : ℝ} {i : ℕ} (hu : max 0 (min (N : ℝ) v) = u)
    (hi : min ⌊u⌋₊ (N-1) = i) :
    let A := (Coloured.segmentAt red J coins)[i]?.getD (Coloured.interiorAt red J)
    Coloured.pointAt red J coins v = polygonalPoint J.sample (J.place A.tip)
      (advanceCode J ((F14.DiskCode.retained^[i]) (diskCode D coins)) A ((Coloured.segmentAt red J coins)[i+1]?.getD A)) (u-i) := by
  subst hu; subst hi
  have e1 : (Coloured.segmentAt red J coins).length - 1 = N := by omega
  have e2 : (Coloured.segmentAt red J coins).length - 2 = N - 1 := by omega
  simp only [Coloured.pointAt, e1, e2]

theorem curve_joined {red : Bool} {p : ℕ} {D : Disk p} {J : JoinedDisk p D} {coins : ℕ → Bool} (hJ : Coloured.ExactAt red J)
    (he : Encodes D coins (diskCode D coins)) (hcont : Continuous (Coloured.pointAt red J coins)) :
    let c := diskCode D coins
    let K := Coloured.interiorAt red J
    let G := drawTrace (balancedTrace c) K
    let T := Coloured.curveAt red J coins
    let R := fun t => range (flagInclusion (representative J.sample.1).1.val t)
    G.trace.steps.length = (S19.balancedSegment c).word.length ∧
    (∀ u ≤ G.trace.steps.length, T (u : ℝ) = J.place (G.state u).tip) ∧
    ∀ u < G.trace.steps.length, ∃ f : Fin 4 → Flag (ST4.size J.index),
      (∀ v ∈ Icc (u : ℝ) (u+1), ∃ x ∈ G.exposed u ∩ K.cell, x ∈ ⋃ i, R (f i) ∧ T v = J.place x) ∧
      (G.state u).tip ∈ R (f 0) ∧ (G.state (u+1)).tip ∈ R (f 3) ∧
      (R (f 0) ∩ R (f 1) ∩ K.cell).Nonempty ∧ (R (f 3) ∩ R (f 2) ∩ K.cell).Nonempty := by
  intro c K G T R
  have hp : c.perimeter = p := (P503.represents_perimeter he.2.1 : _)
  obtain ⟨h1, h2, h3, h4⟩ := along he.1 (T := K) he.2.1 (P1742.geo hJ)
  change G.trace.steps.length = _ at h2
  change ∀ u ≤ _, (G.state u).tip = _ at h3
  change ∀ u < _, _ ∧ _ ∧ _ ∧ _ ⊆ G.exposed u ∩ K.cell at h4
  set N := (S19.balancedSegment c).word.length with hN
  have hT : ∀ v, T v = Coloured.pointAt red J coins v := by
    intro v; simp only [T, Coloured.curveAt, dite_eq_left hcont, ContinuousMap.coe_mk]
  have hseg : Coloured.segmentAt red J coins = embeddedSegment c.perimeter (F14.segmentBudget c.perimeter) c K := by
    rw [hp]; rfl
  have hl : (Coloured.segmentAt red J coins).length = N + 1 := by rw [hseg]; exact h1
  have hs : ∀ i, (Coloured.segmentAt red J coins)[i]?.getD (Coloured.interiorAt red J) = seg c K i := by
    intro i; rw [hseg]; rfl
  -- the point at time `t` in step `i`
  have pt_eq : ∀ (i : ℕ) (v : ℝ), i < N → (i : ℝ) ≤ v → v ≤ N → min ⌊v⌋₊ (N-1) = i → T v =
      polygonalPoint J.sample (J.place (seg c K i).tip) (advanceCode J ((F14.DiskCode.retained^[i]) c) (seg c K i) (seg c K (i+1)))
        (v - i) := by
    intro i v hi h5 h6 h7
    have h8 : max 0 (min ((N : ℕ) : ℝ) v) = v := by
      rw [min_eq_right h6, max_eq_right ((Nat.cast_nonneg i).trans h5)]
    rw [hT, point_eq hl h8 h7, P506.list_default_irrelevant _ (i+1) (by omega) _ (Coloured.interiorAt red J), hs, hs]
  have tips : ∀ u ≤ N, T (u : ℝ) = J.place (seg c K u).tip := by
    intro u hu
    rcases hu.lt_or_eq with h | h
    · rw [pt_eq u u h le_rfl (by exact_mod_cast hu) (by rw [Nat.floor_natCast]; omega), sub_self]
      exact code_zero J _ _ _
    · rcases Nat.eq_zero_or_pos N with h0 | h0
      · subst h
        have h8 : max 0 (min ((N : ℕ) : ℝ) (N : ℝ)) = 0 := by rw [h0]; simp
        rw [hT, point_eq hl h8 (i := 0) (by simp), hs, Nat.cast_zero, sub_self, h0]
        exact code_zero J _ _ _
      · obtain ⟨m, rfl⟩ : ∃ m, u = m + 1 := ⟨u - 1, by omega⟩
        obtain ⟨k1, k2, k3, -⟩ := h4 m (by omega)
        rw [pt_eq m _ (by omega) (by push_cast; linarith) (by exact_mod_cast hu) (by rw [Nat.floor_natCast]; omega)]
        rw [show ((m+1 : ℕ) : ℝ) - m = 1 by push_cast; ring]
        exact (code_short k1 k2 k3).2.2.2.1
  refine ⟨h2, fun u hu => ?_, fun u hu => ?_⟩
  · rw [h2] at hu
    rw [tips u hu, h3 u hu]
  · rw [h2] at hu
    obtain ⟨k1, k2, k3, k4⟩ := h4 u hu
    obtain ⟨m1, m2, m3, m4, m5⟩ := code_short (J := J) k1 k2 k3
    obtain ⟨f, f1, f2, f3, f4, f5⟩ := four J (S := G.exposed u ∩ K.cell) m1 m2 m3 m4
      (fun t ht => image_mono k4 (m5 ⟨⟨t, ht⟩, rfl⟩)) (origin_flag _)
    have hin : G.exposed u ∩ K.cell ⊆ K.cell := inter_subset_right
    refine ⟨f, fun v hv => ?_, h3 u hu.le ▸ f2, h3 (u+1) hu ▸ f3, f4.mono (inter_subset_inter_right _ hin),
      f5.mono (inter_subset_inter_right _ hin)⟩
    have hval : T v = polygonalPoint J.sample (J.place (seg c K u).tip)
        (advanceCode J ((F14.DiskCode.retained^[u]) c) (seg c K u) (seg c K (u+1))) (v - u) := by
      rcases hv.2.lt_or_eq with h | h
      · have hf : ⌊v⌋₊ = u := (Nat.floor_eq_iff ((Nat.cast_nonneg u).trans hv.1)).2 ⟨hv.1, h⟩
        have : ((u+1 : ℕ) : ℝ) ≤ N := by exact_mod_cast hu
        push_cast at this
        exact pt_eq u v hu hv.1 (h.le.trans this) (by rw [hf]; omega)
      · rw [show v - u = 1 by rw [h]; ring, m4, h]
        exact_mod_cast tips (u+1) hu
    obtain ⟨x, hx, hx1, hx2⟩ := f1 (v - u) ⟨by linarith [hv.1], by linarith [hv.2]⟩
    exact ⟨x, hx, hx1, hval.trans hx2⟩

theorem GapCurve_of : CriticalFK.P1488.GapCurve := by
  intro red d z
  obtain ⟨-, h2, h3, -, h5, -⟩ := z.2.choose_spec
  unfold Curve
  rw [(P1494.carried_joined z).2]
  exact curve_joined (J := z.joined) h2 h3 h5

#print axioms GapCurve_of

end CriticalFK.P1929
