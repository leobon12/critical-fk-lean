import CriticalFK.P220Nest

/-! The nest of the disks: children on a side, one disk around every compact set, small disks in
every open set, and the smallest large disk around a point. -/
set_option autoImplicit false
noncomputable section
open Set Filter Topology Metric
open IGBlueprint hiding Wall
open scoped Classical
namespace CriticalFK.P220
open S10 P209 P202

/-- `Y`, with its side `u`, is a direct child inside the side `s` of `W`. -/
def Child (S : WallSystem) (W : Wall) (s : Side) (Y : Wall) (u : Side) : Prop :=
  DirectChild S W s Y ∧ Y.side u ⊆ W.side s

variable {p : Bool} {S : WallSystem} {W Y Z : Wall} {s u t : Side}

theorem mem_gasket {x : Sph} : x ∈ sideCarpet S W s ↔
    x ∈ closure (W.side s) ∧ ∀ Y u, Child S W s Y u → x ∉ Y.side u := by
  unfold sideCarpet Child
  simp only [Set.mem_sdiff, mem_iUnion, exists_prop, not_exists, not_and]
  exact and_congr_right fun _ => ⟨fun h Y u hY => h Y hY.1 u hY.2, fun h Y hY u hu => h Y u ⟨hY, hu⟩⟩

theorem closure_side (hW : W.Valid) (s : Side) : closure (W.side s) = W.side s ∪ W.loop.trace :=
  (opp_sides hW s).closureA

/-- A loop on the closed other side leaves the side in one piece. -/
theorem side_sub_opp (hW : W.Valid) (hY : Y.Valid) (hd : Disjoint W.loop.trace Y.loop.trace)
    (h1 : W.loop.trace ⊆ Y.side (opp u)) (h2 : Y.loop.trace ⊆ W.side (opp s)) :
    Disjoint (W.side s) (Y.side u) := by
  have hc : IsPreconnected (W.side s) := (opp_sides hW s).connA.isPreconnected
  have h3 : Disjoint (W.side s) Y.loop.trace := (opp_sides hW s).disj.mono_right h2
  rcases (opp_sides hY u).side_of hc h3 with h | h
  · exfalso
    obtain ⟨x, hx⟩ := (trace_connected hW).nonempty
    have h4 := closure_mono h ((opp_sides hW s).clA hx)
    rw [closure_side hY] at h4
    rcases h4 with h4 | h4
    · exact (opp_sides hY u).disj.le_bot ⟨h4, h1 hx⟩
    · exact hd.le_bot ⟨hx, h4⟩
  · exact (opp_sides hY u).disj.symm.mono_left h

/-- Two different children are disjoint with their loops. -/
theorem child_disjoint (hS : ValidSystem p S) (hY : Child S W s Y u) (hZ : Child S W s Z t)
    (h : Y.loop ≠ Z.loop) : Y.loop.trace ⊆ Z.side (opp t) ∧ Disjoint (Y.side u) (Z.side t) := by
  have key : ∀ {Y Z : Wall} {u t : Side}, Child S W s Y u → Child S W s Z t → Y.loop ≠ Z.loop →
      Y.loop.trace ⊆ Z.side (opp t) := fun {Y Z u t} hY hZ h => by
    have hd := disj_of hS hY.1.1 hZ.1.1 h
    refine ((opp_sides (valid_of hS hZ.1.1) t).side_of
      (trace_connected (valid_of hS hY.1.1)).isPreconnected hd).resolve_left fun h1 => ?_
    exact hY.1.2.2 ⟨Z, hZ.1.1, h.symm, hZ.1.2.1, t, h1, hZ.2⟩
  have h1 := key hY hZ h
  exact ⟨h1, side_sub_opp (valid_of hS hY.1.1) (valid_of hS hZ.1.1)
    (disj_of hS hY.1.1 hZ.1.1 h) h1 (key hZ hY h.symm)⟩

/-- The loop of a child is on the gasket. -/
theorem child_trace (hS : ValidSystem p S) (hY : Child S W s Y u) :
    Y.loop.trace ⊆ sideCarpet S W s := trace_sub_sideCarpet hS hY.1

/-- The side at infinity contains a child with infinity on the inner side. -/
theorem step_pole (hS : ValidSystem p S) (hp : ∀ W, Occurs S W → pole ∉ W.loop.trace)
    (hW : Occurs S W) (ht : ThinCarpet S W s) (hs : pole ∈ W.side s) :
    ∃ Y u, Child S W s Y u ∧ pole ∈ Y.side u := by
  obtain ⟨R, hR⟩ := ht.1.subset_closedBall 0
  obtain ⟨m, hm⟩ := exists_far (side_open (valid_of hS hW) s) hs
  obtain ⟨k, hk⟩ := exists_nat_gt (max (m : ℝ) R)
  let A : Set Sph := pt '' {w : ℂ | (k : ℝ) < ‖w‖}
  have hA : IsPreconnected A := (isPreconnected_far k).image _ pt_cont.continuousOn
  have hAs : A ⊆ W.side s := by
    rintro _ ⟨w, hw, rfl⟩
    exact hm (((le_max_left _ _).trans hk.le).trans hw.le)
  have hAc : Disjoint A (sideCarpet S W s) := by
    rw [Set.disjoint_left]
    rintro _ ⟨w, hw, rfl⟩ h
    have := mem_closedBall_zero_iff.1 (hR h)
    exact absurd ((le_max_right (m : ℝ) R).trans_lt hk) (not_lt.2 ((hw.le).trans this))
  obtain ⟨w, hw⟩ : A.Nonempty := ⟨_, ((k + 1 : ℕ) : ℂ), by simp only [mem_ofPred_eq, Complex.norm_natCast]; push_cast; linarith, rfl⟩
  have h1 : ∃ Y u, Child S W s Y u ∧ w ∈ Y.side u := by
    by_contra hcon
    push Not at hcon
    exact hAc.le_bot ⟨hw, mem_gasket.2 ⟨subset_closure (hAs hw), hcon⟩⟩
  obtain ⟨Y, u, hY, hwY⟩ := h1
  have hYv := valid_of hS hY.1.1
  have h2 := sub_side hYv hA (hAc.mono_right (child_trace hS hY)) ⟨w, hw, hwY⟩
  refine ⟨Y, u, hY, ?_⟩
  have h3 : pole ∈ closure A := by
    refine mem_closure_iff.2 fun O hO hpO => ?_
    obtain ⟨n, hn⟩ := exists_far hO hpO
    refine ⟨pt ((max n (k + 1) : ℕ) : ℂ), hn (by simp), _, ?_, rfl⟩
    simp only [mem_ofPred_eq, Complex.norm_natCast]
    exact_mod_cast (Nat.lt_succ_self k).trans_le (le_max_right _ _)
  have h4 := closure_mono h2 h3
  rw [closure_side hYv] at h4
  exact h4.resolve_right (hp Y hY.1.1)

/-- A finite nonempty family of sides has a smallest member. -/
theorem exists_least {P : Wall → Side → Prop} (hP : ∃ W s, P W s) (hocc : ∀ W s, P W s → Occurs S W)
    (hfin : {n | ∃ W s, S n = some W ∧ P W s}.Finite) :
    ∃ W s, P W s ∧ ∀ Y u, P Y u → Y.side u ⊆ W.side s → Y.side u = W.side s := by
  let C : Set (Set Sph) := {A | ∃ W s, P W s ∧ W.side s = A}
  have hC : C.Finite := by
    let G : ℕ × Bool → Set Sph := fun q => ((S q.1).getD defaultWall).side (if q.2 then .left else .right)
    refine ((hfin.prod (finite_univ (α := Bool))).image G).subset ?_
    rintro _ ⟨W, s, hWs, rfl⟩
    obtain ⟨n, hn⟩ := hocc W s hWs
    refine ⟨(n, decide (s = .left)), ⟨⟨W, s, hn, hWs⟩, mem_univ _⟩, ?_⟩
    cases s <;> simp [G, hn]
  obtain ⟨W, s, hWs⟩ := hP
  obtain ⟨A, hA⟩ := hC.exists_minimal ⟨_, W, s, hWs, rfl⟩
  obtain ⟨W, s, hWs, rfl⟩ := hA.1
  exact ⟨W, s, hWs, fun Y u hY h => Subset.antisymm h (hA.2 ⟨Y, u, hY, rfl⟩ h)⟩

end CriticalFK.P220
