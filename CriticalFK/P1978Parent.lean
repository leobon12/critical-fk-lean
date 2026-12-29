import CriticalFK.P1978Geo

/-! P1978, deterministic: between the central wall and any other wall there is a chain of edges (`chain`). -/
set_option autoImplicit false
noncomputable section
open MeasureTheory Set Filter Topology
open IGBlueprint hiding Wall
open scoped Classical
namespace CriticalFK.P1978
open S10 P202 P209 P214 P223 P231

variable {J : AuxiliaryField} (G : Good J) {R W X Y : Wall} {s t u : Side}

/-- The side s of W does not meet the central wall R, or W is R. -/
def Away (R W : Wall) (s : Side) : Prop := W = R ∨ Disjoint R.loop.trace (W.side s)

theorem away_sub {S : WallSystem} (hS : ValidSystem false S) (hW : Occurs S W) (h : Away R W s) (hs : X.side t ⊆ W.side s) : Away R X t := by
  refine .inr ?_
  rcases h with rfl | h
  · exact ((side_disj (valid_of hS hW) s).mono_left hs).symm
  · exact h.mono_right hs

/-- The sides around X.side t which see the central wall from outside. -/
def around (S : WallSystem) (R X : Wall) (t : Side) : Set (Set Sph) :=
  {A | ∃ Q q, Occurs S Q ∧ Away R Q q ∧ X.side t ⊆ Q.side q ∧ Q.side q = A}

theorem around_finite {S : WallSystem} (hS : ValidSystem false S) (hR : Occurs S R) (hX : Occurs S X) : (around S R X t).Finite := by
  have hRv := valid_of hS hR
  have hXv := valid_of hS hX
  refine ((sep_finite hS (side_nontrivial hXv t) (simple_trace_nontrivial hRv.1) (P209.sides hXv t).connA.isPreconnected).union
    (finite_range fun q : Side => R.side q)).subset ?_
  rintro A ⟨Q, q, hQ, ha, hs, rfl⟩
  by_cases hRQ : Q = R
  · subst hRQ; exact .inr ⟨q, rfl⟩
  · refine .inl ⟨Q, q, hQ, hs, ?_, rfl⟩
    have hQv := valid_of hS hQ
    have h1 := ha.resolve_left hRQ
    have h2 : Disjoint R.loop.trace Q.loop.trace := disj_of hS hR hQ fun e => hRQ (P357.occ_eq hS hQ hR e.symm)
    exact ((P209.sides hQv q).side_of (trace_connected hRv).isPreconnected h2).resolve_left fun h => by
      obtain ⟨x, hx⟩ := (trace_connected hRv).nonempty
      exact h1.le_bot ⟨hx, h hx⟩

include G

/-- Two sides with one set are one side. -/
theorem side_inj (hX : Occurs (walls false J) X) (hY : Occurs (walls false J) Y) (h : X.side t = Y.side u) : X = Y ∧ t = u :=
  win_inj G hX hY (by unfold sideWindow; rw [h])

/-- **The parent.** -/
theorem parent (hR : Occurs (walls false J) R) (hX : Occurs (walls false J) X) (ha : Away R X t) (hne : X ≠ R) :
    ∃ W s, Occurs (walls false J) W ∧ Away R W s ∧ Edge (walls false J) W s X t := by
  have hS := G.nice.valid false
  have hXv := G.valid hX
  have hRv := G.valid hR
  have hd := ha.resolve_left hne
  -- a side of the central wall
  obtain ⟨s₀, hs₀⟩ : ∃ s, X.side t ⊆ R.side s := P202.exists_side hRv (P209.sides hXv t).connA.isPreconnected hd.symm
  let C : Set (Set Sph) := {A | A ∈ around (walls false J) R X t ∧ A ≠ X.side t}
  have hC : C.Finite := (around_finite hS hR hX).subset fun A h => h.1
  have h0 : R.side s₀ ∈ C := ⟨⟨R, s₀, hR, .inl rfl, hs₀, rfl⟩, fun h => hne (side_inj G hR hX h).1.symm⟩
  obtain ⟨A, ⟨⟨W, s, hW, hWa, hs, rfl⟩, hA⟩, hmin⟩ := hC.exists_minimal ⟨_, h0⟩
  have hWX : X.loop ≠ W.loop := fun e => by
    obtain rfl := P357.occ_eq hS hX hW e
    refine hA (congrArg X.side ?_)
    rcases P209.side_cases s t with h3 | rfl
    · exact h3.symm
    · obtain ⟨x, hx⟩ := (P209.sides hXv s).connB.nonempty
      exact ((P209.sides hXv s).disj.le_bot ⟨hs hx, hx⟩).elim
  obtain ⟨Y, v, hY, hsY⟩ := exists_edge hS hW (V := X) (u := t) ⟨hX, hWX, hs⟩
  refine ⟨W, s, hW, hWa, ?_⟩
  by_cases e : Y.side v = X.side t
  · obtain ⟨rfl, rfl⟩ := side_inj G hY.1.1 hX e
    exact hY
  · exfalso
    have h1 : W.side s ⊆ Y.side v := hmin ⟨⟨Y, v, hY.1.1, away_sub hS hW hWa hY.1.2.2, hsY, rfl⟩, e⟩ hY.1.2.2
    obtain ⟨x, hx⟩ := (trace_connected (G.valid hY.1.1)).nonempty
    exact (side_disj (G.valid hY.1.1) v).le_bot ⟨h1 (inn_trace hS hW hY.1 hx), hx⟩

/-- **Induction from the central wall along the edges.** -/
theorem chain (hR : Occurs (walls false J) R) {P : Wall → Side → Prop} (h0 : ∀ s, P R s)
    (h1 : ∀ W s X t, Occurs (walls false J) W → Away R W s → Edge (walls false J) W s X t → P W s → P X t) :
    ∀ X t, Occurs (walls false J) X → Away R X t → P X t := by
  have hS := G.nice.valid false
  intro X t hX ha
  induction h : (around (walls false J) R X t).ncard using Nat.strong_induction_on generalizing X t with
  | _ n ih =>
    by_cases hne : X = R
    · subst hne; exact h0 t
    obtain ⟨W, s, hWo, hWa, hE⟩ := parent G hR hX ha hne
    refine h1 W s X t hWo hWa hE (ih _ ?_ W s hWo hWa rfl)
    rw [← h]
    refine Set.ncard_lt_ncard ⟨?_, fun hsub => ?_⟩ (around_finite hS hR hX)
    · rintro A ⟨Q, q, hQ, hQa, hs, rfl⟩
      exact ⟨Q, q, hQ, hQa, hE.1.2.2.trans hs, rfl⟩
    · obtain ⟨Q, q, hQ, -, hs, e⟩ := hsub ⟨X, t, hX, ha, Subset.rfl, rfl⟩
      rw [e] at hs
      exact hE.1.2.1 (congrArg Wall.loop (side_inj G hX hWo (hE.1.2.2.antisymm hs)).1)

end CriticalFK.P1978
#print axioms CriticalFK.P1978.chain
