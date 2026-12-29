import CriticalFK.P1691Exact
import CriticalFK.P1159Nice
import CriticalFK.P1159End

/-! P1691: along a convergent sequence every walk is clean from some size on. -/
noncomputable section
open Set MeasureTheory Filter Topology
open scoped Classical ENNReal NNReal
namespace CriticalFK.P1691
open I01 S48 P1159 P1153 P1160 S08

/-- The last survivor of a route is small against the scale. -/
theorem rest_small {Ω : Type} [MeasurableSpace Ω] {p : PrimaryData Ω} {ω : Ω} (hP : Tendsto p.scale atTop atTop) (ht : TreeGood (p.limit ω).tree) {a : S12.Address} {v}
    (hv : (p.limit ω).tree a = .inr v)
    (hn : Tendsto (fun j => finitePrimary (p.finite j ω) (p.scale j) (pairAreaUnit (p.scale j)) a)
      atTop (𝓝 ((p.limit ω).tree a))) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ j in atTop, ∀ c, finiteCaller (p.finite j ω) a = some c →
      (P910.rest (callerSplit (p.finite j ω).2.1 c) (callerSteps (p.finite j ω).2.1 c) : ℝ) < ε * p.scale j := by
  obtain ⟨v', hv', hfin, hpos, -⟩ := ht.node a
  cases Sum.inr.inj (hv.symm.trans hv')
  obtain ⟨-, h2, h3⟩ := node_parts hP hv hn hfin
  set K : ℝ≥0 := (life v).toNNReal + 1
  have hK : (K : ℝ) = (life v).toReal + 1 := by simp [K, ENNReal.toReal]
  have hK0 : path v K = 0 := ht.stop a v hv K (by
    rw [← ENNReal.coe_toNNReal hfin]; exact_mod_cast le_self_add)
  have hδ : 0 < min (ε / 4) (1 / 2) := by positivity
  filter_upwards [h3 _ hδ K, h2.eventually_lt_const (show (life v).toReal < (life v).toReal + 1 / 2 by linarith),
    hP.eventually_gt_atTop 1, hP.eventually_gt_atTop (4 / ε)] with j h4 h5 h7 h9 c hc
  have htr : requestTrace (p.finite j ω) a = callerTrace (p.finite j ω).2.1 c := by simp [requestTrace, hc]
  rw [htr] at h5
  have hT : 0 < T p j := P163.clock_pos h7
  have hP0 : 0 < p.scale j := one_pos.trans h7
  obtain ⟨l, l1, l2⟩ := h4 c hc
  have l3 := l2 K le_rfl
  rw [hK0, P661.callerPath_eq] at l3
  have l4 := tot_dist (P661.sidesPath (p.scale j) (P661.callerSides (p.finite j ω).2.1 c) (l K)) 0
  have l5 : tot (P661.sidesPath (p.scale j) (P661.callerSides (p.finite j ω).2.1 c)) (l K) ≤ 2 * (ε / 4) := by
    have := (le_abs_self _).trans l4
    simp only [PiLp.zero_apply, add_zero, sub_zero] at this
    unfold tot
    linarith [min_le_left (ε / 4) (1 / 2 : ℝ)]
  rw [tot_sides h7] at l5
  set i := ⌊l K / P163.clockMesh (p.scale j)⌋₊
  have hi : (S48.callerSteps (p.finite j ω).2.1 c).length ≤ i := by
    rw [P910.steps_length]
    refine Nat.le_floor ?_
    have hm : (P163.clockMesh (p.scale j) : ℝ) = 1 / T p j := Real.coe_toNNReal _ (by positivity)
    rw [← NNReal.coe_le_coe, NNReal.coe_div, hm, div_div_eq_mul_div, div_one, NNReal.coe_natCast]
    have k1 := (abs_le.1 (l1 K)).1
    rw [hK] at k1
    have k2 := min_le_right (ε / 4) (1 / 2 : ℝ)
    rw [div_lt_iff₀ hT] at h5
    nlinarith
  have hrun := P661.callerSides_run (p.finite j ω).2.1 c i
  rw [List.take_of_length_le hi] at hrun
  unfold sum at l5
  rw [div_le_iff₀ hP0] at l5
  have h8 : (P910.rest (callerSplit (p.finite j ω).2.1 c) (callerSteps (p.finite j ω).2.1 c) : ℝ) =
      (P661.callerSides (p.finite j ω).2.1 c i).left + (P661.callerSides (p.finite j ω).2.1 c i).right + 2 := by
    rw [P910.rest, hrun]; simp [SideLengths.perimeter]
  rw [h8]
  rw [div_lt_iff₀ hε] at h9
  nlinarith

/-- Every step of the walk goes to a disk which is larger than the last survivor. -/
def Clean (L : List ℕ → Option Seen3) (a : List ℕ) : Prop :=
  ∀ b j, b ++ [j] <+: a → ∃ p d, L b = some p ∧ L (b ++ [j]) = some d ∧ P910.rest p.1 p.2.1 < d.2.2

theorem way_of_clean {k : ℕ} {x : FiniteSample k} (a : List ℕ) : ∀ (c : FanCaller (ST1.representative x.1.1)),
    Clean (fun b => (descendCaller x c b).map (lookOf x)) a → ∃ e, descendCaller x c a = some e ∧ ∀ A : Set ℕ, e.disk.filling.1 ∈ A → Way x A a c := by
  induction a with
  | nil => exact fun c _ => ⟨c, rfl, fun A h => h⟩
  | cons i a ih =>
    intro c h
    obtain ⟨p, d, h1, h2, h3⟩ := h [] i (by simp)
    obtain rfl : lookOf x c = p := Option.some.inj h1
    have g : ∀ b, descendCaller x c (i :: b) = ((callerChildren x c)[i]?).bind fun d => descendCaller x d b := fun b => by
      simp only [descendCaller]
    have h2 : (descendCaller x c [i]).map (lookOf x) = some d := h2
    rw [g] at h2
    cases hd : (callerChildren x c)[i]? with
    | none => rw [hd] at h2; simp at h2
    | some d' =>
      rw [hd] at h2
      obtain rfl : lookOf x d' = d := by simpa [descendCaller] using h2
      obtain ⟨e, h4, h5⟩ := ih d' fun b j hb => by
        have := h (i :: b) j (by simpa using hb)
        simpa only [List.cons_append, g, hd, Option.bind_some] using this
      exact ⟨e, by rw [g, hd]; exact h4, fun A hA => ⟨d', hd, h3, h5 A hA⟩⟩

/-- A clean walk in the fan of a disk, with its end. -/
theorem walks_of_clean {x : FanInput} {a : List ℕ} (h : Clean (capLook x) a) (h0 : (capLook x []).isSome) {A : Set ℕ} (hA : capSize a x ∈ A) :
    x ∈ Walks none A a := by
  unfold capSize at hA
  unfold capLook at h h0 hA
  cases hJ : joinedDisk x.1.2 with
  | none => rw [hJ] at h0; simp at h0
  | some J =>
    rw [hJ] at h hA
    obtain ⟨e, h1, h2⟩ := way_of_clean (x := seeded J x.2) a (freshCaller (seeded J x.2) J.interior true) h
    refine ⟨J, hJ, h2 A ?_⟩
    have h1 : capFan J x.2 a = some e := h1
    dsimp only at hA
    rw [h1] at hA
    exact hA

/-- The walk ends at the disk of the address. -/
theorem size_of_walks {x : FanInput} {A : Set ℕ} {a : List ℕ} (h : x ∈ Walks none A a) : capSize a x ∈ A := by
  obtain ⟨J, hJ, h⟩ := h
  have key : ∀ (a : List ℕ) (c : FanCaller (ST1.representative J.sample.1)), Way (seeded J x.2) A a c →
      ∃ e, descendCaller (seeded J x.2) c a = some e ∧ e.disk.filling.1 ∈ A := by
    intro a
    induction a with
    | nil => exact fun c h => ⟨c, rfl, h⟩
    | cons i a ih =>
      rintro c ⟨d, h1, -, h2⟩
      obtain ⟨e, h3, h4⟩ := ih d h2
      exact ⟨e, by simp only [descendCaller, h1]; exact h3, h4⟩
  obtain ⟨e, h1, h2⟩ := key a _ h
  have h1 : capFan J x.2 a = some e := h1
  unfold capSize capLook
  rw [hJ]
  simpa [h1, lookOf] using h2

/-- Two large children of the root of different sizes. -/
theorem pair_of_clean {x : FanInput} {i i' : ℕ} {P : Set ℕ} (h : Clean (capLook x) [i]) (h' : Clean (capLook x) [i'])
    (hne : capSize [i] x ≠ capSize [i'] x) (hP : capSize [i'] x ∈ P) : Pair i i' P (wordAt none x) := by
  obtain ⟨p, d, h1, h2, h3⟩ := h [] i (by simp)
  obtain ⟨p', d', h1', h2', h3'⟩ := h' [] i' (by simp)
  obtain rfl := Option.some.inj (h1.symm.trans h1')
  unfold capSize at hne hP
  rw [show capLook x [i] = some d from h2, show capLook x [i'] = some d' from h2'] at hne
  rw [show capLook x [i'] = some d' from h2'] at hP
  unfold capLook at h1 h2 h2'
  cases hJ : joinedDisk x.1.2 with
  | none => rw [hJ] at h1; cases h1
  | some J =>
    rw [hJ] at h1 h2 h2'
    set c := startCaller J x.2 none with hc
    have hv : P656.CallerValid c := P656.fan_valid x.1 J x.2 none [] rfl
    obtain rfl : lookOf (seeded J x.2) c = p := Option.some.inj h1
    have hq := word_eq (w := none) hJ
    have get : ∀ {i : ℕ} {d : Seen3}, (capFan J x.2 ([] ++ [i])).map (lookOf (seeded J x.2)) = some d →
        P910.rest (callerSplit (seeded J x.2) c) (callerSteps (seeded J x.2) c) < d.2.2 →
        i < (callerTrace (seeded J x.2) c).length ∧ P910.pickOf (callerSplit (seeded J x.2) c) (callerSteps (seeded J x.2) c) i < (callerTrace (seeded J x.2) c).length ∧
          P910.size (callerSplit (seeded J x.2) c) (callerSteps (seeded J x.2) c) (P910.pickOf (callerSplit (seeded J x.2) c) (callerSteps (seeded J x.2) c) i) = d.2.2 := by
      intro i d h2 h3
      obtain ⟨e, h4, rfl⟩ := Option.map_eq_some_iff.1 h2
      have h5 : (callerChildren (seeded J x.2) c)[i]? = some e := by
        have h4 : descendCaller (seeded J x.2) c [i] = some e := h4
        simp only [descendCaller] at h4
        cases hh : (callerChildren (seeded J x.2) c)[i]? with
        | none => rw [hh] at h4; cases h4
        | some e' => rw [hh] at h4; exact h4
      obtain ⟨h6, ev, h7, rfl⟩ := (child_iff hv h3).1 h5
      have hne : callerTrace (seeded J x.2) c ≠ [] := by intro h0; rw [h0] at h6; simp at h6
      rw [← P910.cut_eq hne] at h7
      refine ⟨h6, (List.getElem?_eq_some_iff.1 h7).1, ?_⟩
      have h8 := P910.size_eq h7
      change _ = (detachedCaller (seeded J x.2) c ev).disk.filling.1
      rw [P910.detached_disk]
      exact h8
    obtain ⟨a1, a2, a3⟩ := get h2 h3
    obtain ⟨b1, b2, b3⟩ := get h2' h3'
    have hl := P910.steps_length (x := seeded J x.2) c
    unfold Pair pick
    rw [hq]
    simp only at a3 b3 ⊢
    rw [a3, b3, hl]
    exact ⟨a1, b2, hP, hne, h3⟩

end CriticalFK.P1691
