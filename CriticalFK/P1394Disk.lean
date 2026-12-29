import CriticalFK.P580Behind

/-! P1394 (Gap6 of the plan P575), finite part. (1) If a label is far from both ends of the list on both
sides of its crossing, the disk behind the aperture is large and has a slot for the label. -/
noncomputable section
open scoped Classical BigOperators ENNReal
namespace CriticalFK.P1394
open I01 F14 S19 P587 S20 P580

section Disk
variable (z : FiniteBalancedSample) {T : SegmentTrace} (hT : T = balancedTrace z.code) {H : ℤ}
  {N : ℕ} {B : ℝ} (hB : (N:ℝ) + 2 ≤ B)
include hT hB

theorem survivor_disk
    (h0 : B < |((T.height T.steps.length - H : ℤ) : ℝ)| ∧ B < |((H - T.floor T.steps.length : ℤ) : ℝ)|)
    (hi : T.Inside H T.steps.length) :
    ∃ y, T.apertureSlot T.steps.length H = some y ∧ y < (T.fillingAt T.steps.length).1 ∧
      N ≤ (T.fillingAt T.steps.length).1 := by
  have key : ∀ k : ℤ, B < |(k:ℝ)| → (N:ℤ)+2 < |k| := by
    intro k hk
    have := hB.trans_lt hk
    rw [← Int.cast_abs] at this
    exact_mod_cast this
  have a1 := key _ h0.1
  have a2 := key _ h0.2
  obtain ⟨i1,i2⟩ := hi
  rw [abs_of_pos (by omega)] at a1 a2
  have hv : ValidWord T.perimeter (T.steps.map Prod.fst) := by
    rw [hT, P574.trace_word]; exact run_valid _ _ _ (code_facts z.disk.1 z.disk.2).1
  have hw := width T hv le_rfl
  have hJ : (T.fillingAt T.steps.length).1 = endPerimeter T.perimeter (T.steps.map Prod.fst) := by
    have h := disk_perimeter z T.steps.length
    rw [← hT] at h
    rw [h]
    conv_lhs => rw [← List.length_map (f := Prod.fst) (as := T.steps)]
    exact child_end _ _
  have ht : (T.steps.map Prod.fst).take T.steps.length = T.steps.map Prod.fst :=
    List.take_of_length_le (by simp)
  rw [ht, ← hJ] at hw
  have hg : T.steps[T.steps.length]? = none := List.getElem?_eq_none le_rfl
  refine ⟨(T.height T.steps.length - H + 1).toNat, ?_, by omega, by omega⟩
  unfold SegmentTrace.apertureSlot
  rw [hg]
  simp only [Option.map_none, i1, i2.le, and_self, ite_true]

variable {u : ℕ} {x : Step} (hx : T.steps[u]?.map Prod.fst = some x)
  (h0 : B < |((T.height u - H : ℤ) : ℝ)| ∧ B < |((H - T.floor u : ℤ) : ℝ)|)
  (h1 : B < |((T.height (u+1) - H : ℤ) : ℝ)| ∧ B < |((H - T.floor (u+1) : ℤ) : ℝ)|)
include hx h0 h1

theorem loss_disk (hi : T.Inside H u) (ho : ¬ T.Inside H (u+1)) :
    ∃ y, T.apertureSlot u H = some y ∧ y < (T.fillingAt u).1 ∧ N ≤ (T.fillingAt u).1 := by
  rw [child_size z hT hx]
  obtain ⟨⟨a1,a2⟩,a3,a4⟩ := far_int hB h0 h1
  obtain ⟨b1,b2⟩ := step_values T hx
  obtain ⟨i1,i2⟩ := hi
  rw [b1] at a3
  rw [b2] at a4
  unfold SegmentTrace.Inside at ho
  rw [b1, b2, not_and_or, not_lt, not_lt] at ho
  rw [abs_of_pos (by omega)] at a1 a2
  unfold SegmentTrace.apertureSlot
  rw [hx]
  rcases x with ⟨side,j⟩ | ⟨side,runs⟩ <;> cases side <;>
    simp only [part, S08.forgetStep, Step.side, Step.increment, Step.child, Fin.isValue, ite_true, ite_false,
      one_ne_zero, reduceCtorEq, sub_zero, add_zero] at ho a3 a4 ⊢
  · rw [abs_of_nonpos (by omega)] at a3
    have h5 : T.height u - j < H := by omega
    simp only [h5, i2.le, and_self, ite_true]
    exact ⟨_,rfl,by omega,by omega⟩
  · rw [abs_of_nonpos (by omega)] at a4
    have h5 : H ≤ T.floor u + j := by omega
    simp only [h5, i1, and_self, ite_true]
    exact ⟨_,rfl,by omega,by omega⟩
  · exfalso; omega
  · exfalso; omega

theorem ring_disk {ε : ℝ} (hε : ε < N) (hgood : ∀ side runs, x = .face side runs →
      ∀ l : List ℕ, (l = runs ∨ l = runs.reverse) → ∀ a b : ℕ, a ≤ b → b ≤ l.length → b - a ≤ N →
        |((l.take b).sum : ℝ) - (l.take a).sum - (b-a : ℕ)| ≤ ε)
    (hi : ¬ T.Inside H u) (ho : T.Inside H (u+1)) :
    ∃ y, T.apertureSlot u H = some y ∧ y < (T.fillingAt u).1 ∧ (N:ℝ) - ε ≤ (T.fillingAt u).1 := by
  rw [child_size z hT hx]
  obtain ⟨side,runs,l,m,rfl,hl,-,hm1,hm2,hsl⟩ := ring_slots hx hB h0 h1 hi ho
  have hsum : l.sum = runs.sum := by
    rcases hl with rfl | rfl
    · rfl
    · exact List.sum_reverse _
  have hlen : m + N ≤ l.length := by
    have : (m:ℝ) + N ≤ l.length := by linarith
    exact_mod_cast this
  have h2 := (abs_le.1 (hgood side runs rfl l hl m (m+N) (by omega) hlen (by omega))).1
  rw [show m + N - m = N by omega] at h2
  have h3 : (l.take (m+N)).sum ≤ l.sum := (List.take_sublist _ _).sum_le_sum (fun _ _ => Nat.zero_le _)
  have h3' : ((l.take (m+N)).sum : ℝ) ≤ l.sum := by exact_mod_cast h3
  have h4 : (0:ℝ) ≤ (l.take m).sum := Nat.cast_nonneg _
  have h5 : (N:ℝ) - ε ≤ l.sum := by linarith
  have h6 : 0 < l.sum := by
    have : (0:ℝ) < l.sum := by linarith
    exact_mod_cast this
  refine ⟨_,(hsl h6).mid,?_,?_⟩
  · change _ < runs.sum
    rw [← hsum]; exact Nat.mod_lt _ h6
  · change _ ≤ ((runs.sum : ℕ) : ℝ)
    rw [← hsum]; exact h5

end Disk

section Charge
variable {d : ℕ} {z : HelperSample} {t : Fin d → ℤ} {r P : ℝ} {a : Fin d} {i : Fin 2} {past : Bool}

theorem arc_long (J : S08.Filling) (seed : ℕ → Option ℕ) (c : ℕ → List Bool) {k y b M : ℕ} {key : List ℕ}
    {F : S08.Filling} (hyJ : y < J.1) (hF : (polygonsBefore J seed c k).polygon key = some F)
    (hy : (polygonsBefore J seed c k).place y = some (key,b))
    (hU : Untouched J (polygonsBefore J seed c k) y M) (hM : M < J.1) : M < F.1 := by
  by_contra hn
  have h := arc J seed c hyJ hF hy hU
  have hG := good_before J seed c k
  have hb : b < F.1 := by
    obtain ⟨F',f1,f2⟩ := hG.bound _ _ hy
    dsimp only at f1 f2
    rw [hF] at f1; rw [Option.some.inj f1]; exact f2
  have h1 := (h F.1 (by omega)).1
  rw [Nat.add_mod_right, Nat.mod_eq_of_lt hb] at h1
  have h2 := hG.inj _ _ _ h1 hy
  rw [mod_if (show y + F.1 < 2*J.1 by omega)] at h2
  split_ifs at h2 <;> omega

theorem charge_near {κ y x₀ M : ℕ} {ε : ℝ}
    (hA : ¬ ((readAperture z t r a i past).kind = .none ∨ (readAperture z t r a i past).kind = .initialWall))
    (hy : z.trace.apertureSlot (readAperture z t r a i past).step (z.trace.label (t a).toNat i) = some y)
    (hyJ : y < (z.trace.fillingAt (readAperture z t r a i past).step).1)
    (hMJ : 2*M < (z.trace.fillingAt (readAperture z t r a i past).step).1)
    (hseed : seedSlot z t (readAperture z t r a i past).step κ = some x₀)
    (hx₀ : x₀ < (z.trace.fillingAt (readAperture z t r a i past).step).1)
    (hsep : cyclicSeparation (z.trace.fillingAt (readAperture z t r a i past).step).1 y x₀ ≤ ε)
    (hε : ε ≤ M)
    (hU : Untouched (z.trace.fillingAt (readAperture z t r a i past).step)
      (helperPolygons z t (readAperture z t r a i past).step κ) y (2*M)) :
    ∃ q, chargeAt z t r a i past κ = some q ∧ 2*M < q.run.filling.1 ∧ |(q.offset : ℝ)| ≤ ε := by
  obtain ⟨u,hu⟩ : ∃ u, u = (readAperture z t r a i past).step := ⟨_,rfl⟩
  rw [← hu] at hy hyJ hMJ hseed hx₀ hsep hU
  set J := z.trace.fillingAt u with hJ
  have hG : Good κ (helperPolygons z t u κ) := good_before J _ _ κ
  obtain ⟨⟨key,b⟩,hb⟩ := Option.isSome_iff_exists.1 (hU 0 (Nat.zero_le _)).1
  rw [Nat.add_zero, Nat.mod_eq_of_lt hyJ] at hb
  obtain ⟨F,hF,hbF⟩ := hG.bound _ _ hb
  dsimp only at hF hbF
  have hU' : Untouched J (helperPolygons z t u κ) y M := fun s hs => hU s (by omega)
  have hlong : 2*M < F.1 := arc_long J _ _ hyJ hF hb hU hMJ
  obtain ⟨s₀,h1,σ,-,h3⟩ := sep_exact hyJ hx₀
  have hs₀ : s₀ ≤ M := by exact_mod_cast (h1.le.trans (hsep.trans hε))
  obtain ⟨slot,hslot⟩ : ∃ slot, (helperPolygons z t u κ).place x₀ = some (key,slot) := by
    have hA' := arc J _ _ hyJ hF hb hU' s₀ hs₀
    rcases h3 with ⟨h3,-⟩ | ⟨h3,-⟩
    · exact ⟨_,by rw [h3]; exact hA'.1⟩
    · exact ⟨_,by rw [h3]; exact hA'.2⟩
  obtain ⟨S,hS⟩ := Option.isSome_iff_exists.1
    ((segment_isSome (F := F) (i := slot) (coins := (runTape z d u κ).coins)).2 (by omega))
  have hrun : scheduledRun z t u κ = some ⟨key,F,slot,S⟩ := by
    change (helperPolygons z t u κ).run (seedSlot z t u κ) (runTape z d u κ).coins = _
    rw [hseed]
    simp only [PolygonState.run, Option.bind_some, Option.bind_eq_bind, hslot, hF, hS]
    rfl
  obtain ⟨-,-,-,h7⟩ := near_target J _ _ hyJ hF hb hU' hlong hslot hsep hε
  refine ⟨⟨readAperture z t r a i past,y,helperPolygons z t u κ,⟨key,F,slot,S⟩,(runTape z d u κ).tail,b⟩,
    ?_,hlong,h7⟩
  unfold chargeAt
  unfold readAperture at hA hu ⊢
  dsimp only at hA hu ⊢
  rw [ite_eq_right hA, ← hu, hy]
  simp only [Option.bind_eq_bind, Option.bind_some, hrun, hb, ite_true]

end Charge

end CriticalFK.P1394
