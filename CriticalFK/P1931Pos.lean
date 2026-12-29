import CriticalFK.P1931Rim
import CriticalFK.P1931Ring
import CriticalFK.P1927Ring

/-! P1931: the ring of one stage: its inner bases as slots of the disk in use, counted from the label; the anchors. -/
noncomputable section
open Set
open scoped Classical
namespace CriticalFK.P1931
open I01 S03 ST1 P490 P506 P579 P1487 P1492 P1488 P1927

variable {n : ℕ+} {M : ST1.Decorated n}

/-- The number of an inner base. -/
theorem pre_find {l : List ℕ} {x : ℕ} (hx : x < l.sum) : ∃ m, ∃ h : m < l.length, ∃ t < l[m], x = pre l m + t := by
  have h1 : ∃ m, x < pre l (m+1) := ⟨l.length, by rwa [pre_all l (Nat.le_succ _)]⟩
  obtain ⟨h2, h3⟩ := Nat.find_spec h1, fun k => Nat.find_min h1 (m := k)
  generalize Nat.find h1 = m at h2 h3
  have h4 : pre l m ≤ x := by
    rcases m with _ | m
    · rw [pre_zero]; exact Nat.zero_le _
    · exact not_lt.1 (h3 m (Nat.lt_succ_self m))
  have hm : m < l.length := by
    by_contra h
    rw [pre_all l (by omega)] at h4; omega
  rw [pre_succ hm] at h2
  exact ⟨m, hm, x - pre l m, by omega, by omega⟩

theorem pre_lt {l : List ℕ} {a b : ℕ} (h : pre l a < pre l b) : a < b := by
  by_contra h2
  have := pre_mono l (not_lt.1 h2); omega

/-- The ring of a stage of the kind `.positive`. -/
structure RingOne (W : Stage M) (e : PassageCase) (P : ℝ) (l : List ℕ) (g : ℕ) (side : F14.Side) (runs : List ℕ)
    (lk : ℕ → Bool → TutteSide M) (bse : ℕ → TutteSide M) (rt : Bool → TutteSide M) : Prop where
  D : RingData W e P l g
  step : W.trace.steps[W.step]?.map Prod.fst = some (.face side runs)
  R : RingD (W.main.state W.step) W.used (W.main.state (W.step+1)) side runs l lk bse rt
  seam : ∀ {i b u}, W.Seam e i b u ↔ i < (wd l).length ∧ lk i b = .inl u
  /-- the slot of the vertex `H + z` -/
  corner : ∀ (z : ℤ) (v : ℕ), z < g → W.trace.apertureSlot W.step (W.label e + z) = some v → ∃ w : ℤ, (v:ℤ) + pre l (g - z).toNat = W.used.filling.1 * w

theorem ring_one {W : Stage M} {e : PassageCase} {r P : ℝ} (hk : W.Ok e r P) (hb : Big e r P) (hp : e.kind = .positive) :
    ∃ l g side runs lk bse rt, RingOne W e P l g side runs lk bse rt := by
  obtain ⟨l, g, D⟩ := ring_data hk hb hp
  have w := mainW hk
  have hA := D.lt
  have room := D.room
  have sm := D.seam
  obtain ⟨x, hx, hx'⟩ := stp_some hA
  have hmap : W.trace.steps[W.step]?.map Prod.fst = some (P1927.stp W.trace W.step) := by rw [hx, hx']; rfl
  have st := w.step _ hA
  clear hx hx'
  generalize hg : P1927.stp W.trace W.step = s at *
  rcases s with ⟨sd', q⟩ | ⟨side, runs⟩
  · exfalso
    unfold SegmentTrace.seam at sm
    rw [hmap] at sm
    cases sd' <;> cases sm <;> omega
  · obtain ⟨lk, bse, rt, R⟩ := ringD_of (w.geo _ hA.le) st
    obtain ⟨hl, hgz⟩ : (if side = .left then runs else runs.reverse) = l ∧
        ((side = .left ∧ W.trace.height W.step + runs.length - 1 - W.label e = g) ∨ (side = .right ∧ W.trace.floor W.step - W.label e = g)) := by
      unfold SegmentTrace.seam at sm
      rw [hmap] at sm
      cases side <;> cases sm
      · exact ⟨rfl, .inl ⟨rfl, by omega⟩⟩
      · exact ⟨rfl, .inr ⟨rfl, by omega⟩⟩
    rw [hl] at R
    refine ⟨l, g, side, runs, lk, bse, rt, D, hmap, R, fun {i b u} => ?_, fun z v hz hv => ?_⟩
    · rw [← R.flag]
      constructor
      · rintro ⟨-, side', runs', h1, h2⟩
        rw [hmap] at h1; cases h1; exact h2
      · exact fun h => ⟨hp, side, runs, hmap, h⟩
    · have key : v = innerSlot l (g - z).toNat ∧ 0 < l.sum := by
        unfold SegmentTrace.apertureSlot at hv
        rw [hmap] at hv
        rcases hgz with ⟨rfl, hgz⟩ | ⟨rfl, hgz⟩
        · simp only [ite_true] at hl hv
          subst hl
          split_ifs at hv with hc
          refine ⟨?_, hc.1⟩
          rw [← Option.some.inj hv]; congr 2; omega
        · simp only [reduceCtorEq, ite_false] at hl hv
          subst hl
          split_ifs at hv with hc
          refine ⟨?_, by rw [List.sum_reverse]; exact hc.1⟩
          rw [← Option.some.inj hv]; congr 2; omega
      obtain ⟨rfl, hs⟩ := key
      unfold innerSlot
      rw [show W.used.filling.1 = l.sum from R.sum.symm]
      change ∃ w : ℤ, (((l.sum - pre l (g - z).toNat % l.sum) % l.sum : ℕ) : ℤ) + pre l (g - z).toNat = l.sum * w
      generalize pre l (g - z).toNat = y
      have a1 := Nat.mod_lt y hs
      have a2 := Nat.div_add_mod y l.sum
      have a3 := Nat.div_add_mod (l.sum - y % l.sum) l.sum
      refine ⟨1 + (y / l.sum : ℕ) - ((l.sum - y % l.sum) / l.sum : ℕ), ?_⟩
      have a2' : (l.sum : ℤ) * (y / l.sum : ℕ) + (y % l.sum : ℕ) = y := by exact_mod_cast a2
      have a3' : (l.sum : ℤ) * ((l.sum - y % l.sum) / l.sum : ℕ) + ((l.sum - y % l.sum) % l.sum : ℕ) = l.sum - (y % l.sum : ℕ) := by
        rw [← Nat.cast_sub a1.le]; exact_mod_cast a3
      linear_combination a3' - a2'

section One
variable {W : Stage M} {e : PassageCase} {r P : ℝ} {l : List ℕ} {g : ℕ} {side : F14.Side} {runs : List ℕ} {lk : ℕ → Bool → TutteSide M} {bse : ℕ → TutteSide M} {rt : Bool → TutteSide M}
  (H : RingOne W e P l g side runs lk bse rt)
include H

theorem RingOne.slot (hk : W.Ok e r P) : ∃ z : ℤ, (W.slot:ℤ) + pre l g = W.used.filling.1 * z := by
  have := H.corner 0 W.slot (by have := H.D.room; omega) (by rw [add_zero]; exact hk.slot)
  simpa using this

/-- The triangle on an inner base, by the distance from the label. -/
theorem RingOne.inner (hk : W.Ok e r P) {m : ℕ} (hm : m < l.length) {t : ℕ} (ht : t < l[m]) (b : Bool) : ∃ u, W.Seam e (basePos l m + 1 + t) b u ∧
    P1488.slotAt W.used (W.slot + ((pre l g : ℤ) - (pre l m + t : ℕ))) = some (bs M u) := by
  obtain ⟨z, hz⟩ := H.slot hk
  have h1 := (List.getElem?_eq_some_iff.1 (at_run l m hm t ht).1).1
  obtain ⟨u, hu⟩ := H.R.inl _ h1 b
  have h2 := H.R.inner m hm t ht
  rw [← (H.R.tri h1 hu).2] at h2
  refine ⟨u, H.seam.2 ⟨h1, hu⟩, ?_⟩
  rw [← h2]
  have q := H.R.sum
  have a := pre_le l (m+1)
  rw [pre_succ hm] at a
  have a1 := Nat.div_add_mod (W.used.filling.1 - (pre l m + t)) W.used.filling.1
  have a1' : (W.used.filling.1 : ℤ) * ((W.used.filling.1 - (pre l m + t)) / W.used.filling.1 : ℕ) + ((W.used.filling.1 - (pre l m + t)) % W.used.filling.1 : ℕ) =
      W.used.filling.1 - (pre l m + t : ℕ) := by rw [← Nat.cast_sub (by omega)]; exact_mod_cast a1
  exact slotAt_mk (Nat.mod_lt _ (by omega)) (m := z - 1 + ((W.used.filling.1 - (pre l m + t)) / W.used.filling.1 : ℕ)) (by linear_combination hz - a1')

/-- Every slot of the disk in use has a place in the ring. -/
theorem RingOne.place (hq : 0 < W.used.filling.1) (k : ℤ) : ∃ m, ∃ hm : m < l.length, ∃ t < l[m], ∃ w : ℤ,
    (pre l g : ℤ) - (pre l m + t : ℕ) = k + W.used.filling.1 * w := by
  have h1 := Int.emod_nonneg ((pre l g : ℤ) - k) (show (W.used.filling.1 : ℤ) ≠ 0 by omega)
  have h2 := Int.emod_lt_of_pos ((pre l g : ℤ) - k) (show (0:ℤ) < W.used.filling.1 by omega)
  have h3 := Int.emod_add_mul_ediv ((pre l g : ℤ) - k) W.used.filling.1
  have q := H.R.sum
  obtain ⟨m, hm, t, ht, h4⟩ := pre_find (l := l) (x := (((pre l g : ℤ) - k) % (W.used.filling.1 : ℤ)).toNat) (by omega)
  refine ⟨m, hm, t, ht, ((pre l g : ℤ) - k) / W.used.filling.1, ?_⟩
  rw [← h4, Int.toNat_of_nonneg h1]; linear_combination -h3
end One

theorem pre_add (l : List ℕ) (a i : ℕ) : pre l (a+i) = pre l a + ((l.drop a).take i).sum := by
  unfold pre; rw [List.take_add, List.sum_append]

/-- The recorded chunks: the number of inner bases is close to the number of outer ones. -/
structure Chunks (l : List ℕ) (g a b : ℕ) : Prop where
  up : ∀ i ≤ b - a + 1, 1000 * |((pre l (g-b+i) : ℤ) - pre l (g-b)) - i| ≤ a
  down : ∀ i ≤ b - a + 1, 1000 * |((pre l (g+a+i) : ℤ) - pre l (g+a)) - i| ≤ a

theorem chunks_of {W : Stage M} {e : PassageCase} {r P : ℝ} {R : PassageRecord} {l : List ℕ} {g : ℕ} (hp : e.kind = .positive) (h : W.trace.seam W.step (W.label e) = (l, g))
    (hr : W.Reads e r P R) (hR : RegularRecord e r P R) : Chunks l g (seamNear e P) (seamFar e P) := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, h11, -⟩ := hR
  rw [ite_eq_left hp] at h11
  obtain ⟨x, y, h1, h2⟩ := h11
  have h3 := hr.seam hp
  rw [h1, h] at h3
  obtain ⟨rfl, rfl⟩ := Prod.ext_iff.1 (Option.some.inj h3)
  have key : ∀ (z : S20.SeamChunk) (lo : ℕ), z.runs = (l.drop lo).take (seamFar e P - seamNear e P + 1) → z.runs.length = seamFar e P - seamNear e P + 1 →
      (∀ i ≤ z.runs.length, |((z.runs.take i).sum : ℝ) - i| < (e.regime.v : ℝ)/1000 * P) →
      ∀ i ≤ seamFar e P - seamNear e P + 1, 1000 * |((pre l (lo+i) : ℤ) - pre l lo) - i| ≤ seamNear e P := by
    intro z lo h4 h5 h6 i hi
    have h7 := h6 i (by omega)
    rw [h4, List.take_take, min_eq_left hi] at h7
    rw [pre_add]
    have h8 : (e.regime.v:ℝ)*P ≤ (seamNear e P : ℝ) := Nat.le_ceil _
    generalize ((l.drop lo).take i).sum = S at *
    have h9 : ((1000 * |(((pre l lo + S : ℕ) : ℤ) - pre l lo) - i| : ℤ) : ℝ) ≤ ((seamNear e P : ℤ) : ℝ) := by
      push_cast; rw [add_sub_cancel_left]; linarith
    exact_mod_cast h9
  have a := (h2 _ List.mem_cons_self).2
  have b := (h2 _ (List.mem_cons_of_mem _ List.mem_cons_self)).2
  exact ⟨key _ _ rfl a.1 a.2, key _ _ rfl b.1 b.2⟩

/-- Equal chunks. -/
theorem chunk_eq {l l' : List ℕ} {a a' k : ℕ} (h : (l.drop a).take k = (l'.drop a').take k) :
    (∀ i ≤ k, (pre l (a+i) : ℤ) - pre l a = pre l' (a'+i) - pre l' a') ∧ ∀ i < k, l[a+i]? = l'[a'+i]? := by
  constructor
  · intro i hi
    have h1 : (l.drop a).take i = (l'.drop a').take i := by
      have := congrArg (List.take i) h
      rwa [List.take_take, List.take_take, min_eq_left hi] at this
    rw [pre_add, pre_add, h1]; push_cast; ring
  · intro i hi
    have := congrArg (·[i]?) h
    simpa only [List.getElem?_take_of_lt hi, List.getElem?_drop] using this

/-- The anchors in the ring. -/
theorem anchor_pos {W : Stage M} {e : PassageCase} {r P : ℝ} {l : List ℕ} {g : ℕ} {side : F14.Side} {runs : List ℕ} {lk : ℕ → Bool → TutteSide M} {bse : ℕ → TutteSide M} {rt : Bool → TutteSide M}
    (H : RingOne W e P l g side runs lk bse rt) (hk : W.Ok e r P) (hp : e.kind = .positive) {δ₀ δ₁ : ℤ} (A : Anch W e P δ₀ δ₁) (C : Chunks l g (seamNear e P) (seamFar e P))
    (h1 : 10 * |δ₀ - seamNear e P| ≤ 4 * seamNear e P) (h2 : 10 * |δ₁ - seamNear e P| ≤ 4 * seamNear e P) (hN : 1000 ≤ seamNear e P) (hF : 20 * seamNear e P ≤ seamFar e P + 40) :
    δ₀ = pre l g - pre l (g - seamNear e P) ∧ δ₁ = pre l (g + seamNear e P) - pre l g := by
  obtain ⟨z, hz⟩ := H.slot hk
  have room := H.D.room
  have room' := H.D.room'
  have q := H.R.sum
  have hq : (0:ℤ) < W.used.filling.1 := by
    by_contra h
    have h3 : W.used.filling.1 = 0 := by omega
    have a := A.slot₀
    have c := C.up (seamFar e P - seamNear e P + 1) le_rfl
    have := pre_le l (g - seamFar e P + (seamFar e P - seamNear e P + 1))
    have := abs_le.1 (show |((pre l (g-seamFar e P+(seamFar e P - seamNear e P + 1)) : ℤ) - pre l (g-seamFar e P)) - (seamFar e P - seamNear e P + 1 : ℕ)| ≤ seamNear e P by omega)
    omega
  have a0 := A.slot₀
  have a1 := A.slot₁
  simp only [hp, ite_true] at a0 a1
  rw [sub_eq_add_neg] at a1
  obtain ⟨w0, b0⟩ := H.corner _ _ (by omega) a0
  obtain ⟨w1, b1⟩ := H.corner _ _ (by omega) a1
  rw [Int.toNat_of_nonneg (Int.emod_nonneg _ hq.ne')] at b0 b1
  have e0 := Int.emod_add_mul_ediv ((W.slot:ℤ) + δ₀) W.used.filling.1
  have e1 := Int.emod_add_mul_ediv ((W.slot:ℤ) - δ₁) W.used.filling.1
  rw [show ((g:ℤ) - seamNear e P).toNat = g - seamNear e P by omega] at b0
  rw [show ((g:ℤ) - -(seamNear e P : ℤ)).toNat = g + seamNear e P by omega] at b1
  have f0 : δ₀ - (pre l g - pre l (g - seamNear e P)) = W.used.filling.1 * (w0 + ((W.slot:ℤ) + δ₀) / W.used.filling.1 - z) := by linear_combination b0 - hz - e0
  have f1 : (pre l (g + seamNear e P) - pre l g) - δ₁ = W.used.filling.1 * (w1 + ((W.slot:ℤ) - δ₁) / W.used.filling.1 - z) := by linear_combination b1 - hz - e1
  have m1 := pre_mono l (show g - seamFar e P + (seamFar e P - seamNear e P) ≤ g - seamNear e P by omega)
  have m2 := pre_mono l (show g - seamNear e P ≤ g by omega)
  have m3 := pre_mono l (show g ≤ g + seamNear e P by omega)
  have m4 := pre_le l (g + seamNear e P + (seamFar e P - seamNear e P))
  have c1 := C.up (seamFar e P - seamNear e P) (by omega)
  have c2 := C.down (seamFar e P - seamNear e P) (by omega)
  have c1' := (abs_le.1 (show |((pre l (g-seamFar e P+(seamFar e P - seamNear e P)) : ℤ) - pre l (g-seamFar e P)) - (seamFar e P - seamNear e P : ℕ)| ≤ seamNear e P by omega)).1
  have c2' := (abs_le.1 (show |((pre l (g+seamNear e P+(seamFar e P - seamNear e P)) : ℤ) - pre l (g+seamNear e P)) - (seamFar e P - seamNear e P : ℕ)| ≤ seamNear e P by omega)).1
  have h1' := abs_le.1 (show |δ₀ - seamNear e P| ≤ seamNear e P by omega)
  have h2' := abs_le.1 (show |δ₁ - seamNear e P| ≤ seamNear e P by omega)
  have key : ∀ x y : ℤ, x = W.used.filling.1 * y → -(W.used.filling.1:ℤ) < x → x < W.used.filling.1 → x = 0 := by
    intro x y h3 h4 h5
    rw [h3] at h4 h5
    have a : y < 1 := lt_of_mul_lt_mul_left (by linarith) hq.le
    have b : -1 < y := lt_of_mul_lt_mul_left (by linarith) hq.le
    rw [h3, show y = 0 by omega, mul_zero]
  have k0 := key _ _ f0 (by omega) (by omega)
  have k1 := key _ _ f1 (by omega) (by omega)
  omega

end CriticalFK.P1931
