import CriticalFK.P209Half

/-! P209: the enclosing parent. It exists when the system is not empty and the pieces are dense, its
loop is determined by one point behind it, and its pieces do not cross the enclosed wall. -/
set_option autoImplicit false
noncomputable section
open MeasureTheory Set Filter Topology Metric
open IGBlueprint hiding Wall
open scoped Classical

namespace CriticalFK.P209
open S10 P202

theorem side_nontrivial {Y : Wall} (hY : Y.Valid) (w : Side) : (Y.side w).Nontrivial := by
  have h := sides hY w
  by_contra hn
  rw [not_nontrivial_iff] at hn
  obtain ⟨x, hx⟩ := h.connA.nonempty
  have e : Y.side w = {x} := hn.eq_singleton_of_mem hx
  have hc := h.clA
  rw [e, closure_singleton] at hc
  exact (simple_trace_nontrivial hY.1).not_subsingleton (subsingleton_singleton.anti hc)

/-- Finitely many sides separate two nontrivial connected sets. -/
theorem sep_finite {p : Bool} {S : WallSystem} (hS : ValidSystem p S) {A B : Set Sph} (hA : A.Nontrivial)
    (hB : B.Nontrivial) (hAc : IsPreconnected A) :
    {C : Set Sph | ∃ X v, Occurs S X ∧ A ⊆ X.side v ∧ B ⊆ X.side v.opp ∧ X.side v = C}.Finite := by
  obtain ⟨δ, hδ, h⟩ := exists_scale hA hB hAc
  let G : ℕ × Bool → Set Sph := fun q => ((S q.1).getD defaultWall).side (if q.2 then .left else .right)
  refine (((hS.2.2.1 δ hδ).prod (finite_univ (α := Bool))).image G).subset ?_
  rintro C ⟨X, v, ⟨n, hn⟩, h1, h2, rfl⟩
  refine ⟨(n, match v with | .left => true | .right => false), ⟨⟨X, hn, not_lt.1 fun hd => ?_⟩, mem_univ _⟩, ?_⟩
  · have hXv := valid_of hS ⟨n, hn⟩
    have h5 := h X hXv hd ((side_disj hXv v).mono_left h1) ((side_disj hXv _).mono_left h2) v.opp h2
    obtain ⟨x, hx⟩ := hA.nonempty
    exact (sides hXv v).disj.le_bot ⟨h1 hx, h5 hx⟩
  · show ((S n).getD defaultWall).side _ = _
    rw [hn]
    cases v <;> rfl

/-- `P` with its side `t` encloses the side `s` of `W`. -/
def Enc (S : WallSystem) (W : Wall) (s : Side) (P : Wall) (t : Side) : Prop :=
  Disjoint (W.side s) (P.side t.opp) ∧ ∀ V u, Inn S P t V u → ¬ Disjoint (W.side s) (V.side u.opp)

theorem noCrossing_disj {W V : Wall} (hV : V.Valid) (h : NoCrossing W V) :
    ∃ w, Disjoint W.loop.trace (V.side w) := by
  rcases h with h | h
  · exact ⟨.right, ((sides hV .left).disj.closure_left (side_open hV _)).mono_left h⟩
  · exact ⟨.left, ((sides hV .right).disj.closure_left (side_open hV _)).mono_left h⟩

variable {p : Bool} {S : WallSystem} (hS : ValidSystem p S) {W : Wall} (hW : W.Valid) {s : Side}
include hS hW

theorem enc_iff {P : Wall} (hP : Occurs S P) {t : Side} :
    EnclosingParent S (W.side s) P t ↔ Enc S W s P t := enclosing_iff hS hP (side_open hW s)

theorem enc_hole {P : Wall} (hP : Occurs S P) {t : Side} (hE : Enc S W s P t)
    (hNC : ∀ V, Occurs S V → NoCrossing W V) {V : Wall} {u : Side} (hV : Inn S P t V u) :
    V.side u ⊆ W.side s ∨ V.side u ⊆ W.side s.opp := by
  have hVv := valid_of hS hV.1
  have hPv := valid_of hS hP
  have hor : ∀ w, Disjoint W.loop.trace (V.side w) → V.side w ⊆ W.side s ∨ V.side w ⊆ W.side s.opp :=
    fun w hw => (sides hW s).side_of (sides hVv w).connA.isPreconnected hw.symm
  obtain ⟨w, hw⟩ := noCrossing_disj hVv (hNC V hV.1)
  rcases side_cases u w with rfl | rfl
  · exact hor _ hw
  exfalso
  rcases hor _ hw with h | h
  · have h2 : P.side t.opp ⊆ V.side u.opp := by
      rw [sub_iff hVv (side_open hPv _), opp_opp]
      exact ((sides hPv t).disj.mono_left hV.2.2).symm
    obtain ⟨x, hx⟩ := (sides hPv t).connB.nonempty
    exact hE.1.le_bot ⟨h (h2 hx), hx⟩
  · exact hE.2 V u hV ((sides hW s).disj.mono_right h)

theorem enc_trace {P : Wall} (hP : Occurs S P) {t : Side} (hE : Enc S W s P t)
    (hNC : ∀ V, Occurs S V → NoCrossing W V) : Disjoint W.loop.trace (hol S P t) := by
  rw [disjoint_left]
  rintro x hx ⟨V, u, hV, hxV⟩
  rcases enc_hole hS hW hP hE hNC hV with h | h
  · exact (side_disj hW _).le_bot ⟨h hxV, hx⟩
  · exact (side_disj hW _).le_bot ⟨h hxV, hx⟩

theorem enc_loop {P : Wall} (hP : Occurs S P) {t : Side} (hE : Enc S W s P t) :
    Disjoint P.loop.trace (W.side s) :=
  ((hE.1.closure_right (side_open hW s)).mono_right (sides (valid_of hS hP) t).clB).symm

theorem enc_sub {P : Wall} (hP : Occurs S P) {t : Side} (hE : Enc S W s P t) : W.side s ⊆ P.side t :=
  (sub_iff (valid_of hS hP) (side_open hW s)).2 hE.1

/-- **The enclosing wall is determined by a point behind it.** -/
theorem enc_unique {P Q : Wall} (hP : Occurs S P) (hQ : Occurs S Q) {t v : Side} (h1 : Enc S W s P t)
    (h2 : Enc S W s Q v) {x : Sph} (hxP : x ∈ P.side t.opp) (hxQ : x ∈ Q.side v.opp) :
    P.loop = Q.loop ∧ P.side t = Q.side v := by
  have key : ∀ {P Q : Wall} {t v : Side}, Occurs S P → Occurs S Q → Enc S W s P t → Enc S W s Q v →
      P.loop ≠ Q.loop → ¬ Q.loop.trace ⊆ P.side t.opp := by
    intro P Q t v hP hQ h1 h2 hne hs
    have hPv := valid_of hS hP
    have hQv := valid_of hS hQ
    have hd : Disjoint (P.side t ∪ P.loop.trace) Q.loop.trace :=
      (disjoint_union_left.2 ⟨(sides hPv t).disj, (side_disj hPv _).symm⟩).mono_right hs
    obtain ⟨y, hy⟩ := (sides hW s).connA.nonempty
    have h3 := sub_side hQv (side_union_connected hPv t).isPreconnected hd
      ⟨y, Or.inl (enc_sub hS hW hP h1 hy), enc_sub hS hW hQ h2 hy⟩
    exact h2.2 P t ⟨hP, hne, subset_union_left.trans h3⟩ h1.1
  have hPv := valid_of hS hP
  have hQv := valid_of hS hQ
  have he : P.loop = Q.loop := by
    by_contra hne
    have hd := disj_of hS hQ hP (Ne.symm hne)
    rcases (sides hPv t).side_of (trace_connected hQv).isPreconnected hd with h | h
    · rcases (sides hQv v).side_of (trace_connected hPv).isPreconnected hd.symm with h' | h'
      · have hd' : Disjoint (Q.side v.opp ∪ Q.loop.trace) P.loop.trace :=
          (disjoint_union_left.2 ⟨(sides hQv v).disj.symm, (side_disj hQv _).symm⟩).mono_right h'
        have h3 := sub_side hPv (side_union_connected hQv v.opp).isPreconnected hd' ⟨x, Or.inl hxQ, hxP⟩
        obtain ⟨y, hy⟩ := (trace_connected hQv).nonempty
        exact (sides hPv t).disj.le_bot ⟨h hy, h3 (Or.inr hy)⟩
      · exact key hQ hP h2 h1 (Ne.symm hne) h'
    · exact key hP hQ h1 h2 hne h
  refine ⟨he, ?_⟩
  have h3 := (sides hPv t.opp).compA hxP
  have h4 := (sides hQv v.opp).compA hxQ
  rw [he, h4] at h3
  have h5 := sides hPv t
  have h6 := sides hQv v
  have h7 : ∀ {T A B : Set Sph}, TwoSides T A B → A = Tᶜ \ B := fun h => by
    rw [← h.union, union_sdiff_right]; exact (sdiff_eq_left.2 h.disj).symm
  rw [h7 h5, h7 h6, he, h3]

/-- **The enclosing parent exists.** -/
theorem exists_enc (hne : ∃ P, Occurs S P)
    (hfill : ∀ P t, Occurs S P → ∀ O : Set Sph, IsOpen O → O.Nonempty → O ⊆ P.side t → (O ∩ hol S P t).Nonempty)
    (hNC : ∀ V, Occurs S V → NoCrossing W V) : ∃ P t, Occurs S P ∧ Enc S W s P t := by
  -- a side which contains the whole side of `W`
  have hor : ∀ V, Occurs S V → (∃ v, Disjoint (W.side s) (V.side v)) ∨ ∃ v, V.side v ⊆ W.side s := by
    intro V hV
    obtain ⟨w, hw⟩ := noCrossing_disj (valid_of hS hV) (hNC V hV)
    rcases (sides hW s).side_of (sides (valid_of hS hV) w).connA.isPreconnected hw.symm with h | h
    · exact Or.inr ⟨w, h⟩
    · exact Or.inl ⟨w, (sides hW s).disj.mono_right h⟩
  have h0 : ∃ (P : Wall) (t : Side), Occurs S P ∧ Disjoint (W.side s) (P.side t.opp) := by
    by_contra hn
    push Not at hn
    have hn' : ∀ V, Occurs S V → ∀ v, ¬ Disjoint (W.side s) (V.side v) := fun V hV v h =>
      hn V v.opp hV (by rwa [opp_opp])
    have hin : ∀ V, Occurs S V → ∃ v : Side, V.side v.opp ⊆ W.side s := fun V hV => by
      obtain ⟨v, hv⟩ := (hor V hV).resolve_left fun ⟨v, hv⟩ => hn' V hV v hv
      exact ⟨v.opp, by rwa [opp_opp]⟩
    obtain ⟨P₀, hP₀⟩ := hne
    obtain ⟨v₀, hv₀⟩ := hin P₀ hP₀
    have hP₀v := valid_of hS hP₀
    have hcomp : ∀ V, Occurs S V → ∀ v : Side, V.side v.opp ⊆ W.side s → W.side s.opp ⊆ V.side v := fun V hV v h => by
      rw [sub_iff (valid_of hS hV) (side_open hW _)]
      exact ((sides hW s).disj.mono_left h).symm
    have hfin := sep_finite hS (side_nontrivial hW s.opp) (side_nontrivial hP₀v v₀.opp)
      (sides hW s.opp).connA.isPreconnected
    obtain ⟨C, ⟨P, v, hP, h1, h2, rfl⟩, hmin⟩ := hfin.exists_minimal
      ⟨_, P₀, v₀, hP₀, hcomp P₀ hP₀ v₀ hv₀, Subset.rfl, rfl⟩
    obtain ⟨w, hwD, V, u, hV, hwV⟩ := hfill P v hP _ (side_open hW s.opp) (sides hW s).connB.nonempty h1
    have hVv := valid_of hS hV.1
    have hVu : V.side u.opp ⊆ W.side s := by
      obtain ⟨u', hu'⟩ := hin V hV.1
      rcases side_cases u u' with rfl | rfl
      · exact hu'
      · rw [opp_opp] at hu'
        exact ((sides hW s).disj.le_bot ⟨hu' hwV, hwD⟩).elim
    have h3 : V.side u = P.side v := (hV.2.2).antisymm (hmin ⟨V, u, hV.1, hcomp V hV.1 u hVu, by
      refine h2.trans ?_
      rw [sub_iff hVv (side_open (valid_of hS hP) _), opp_opp]
      exact ((sides (valid_of hS hP) v).disj.mono_left hV.2.2).symm, rfl⟩ hV.2.2)
    obtain ⟨y, hy⟩ := (trace_connected hVv).nonempty
    exact (side_disj hVv u).le_bot ⟨h3 ▸ inn_trace hS hP hV hy, hy⟩
  obtain ⟨P₀, t₀, hP₀, hd₀⟩ := h0
  have hP₀v := valid_of hS hP₀
  have hfin := sep_finite hS (side_nontrivial hW s) (side_nontrivial hP₀v t₀.opp)
    (sides hW s).connA.isPreconnected
  obtain ⟨C, ⟨P, t, hP, h1, h2, rfl⟩, hmin⟩ := hfin.exists_minimal
    ⟨_, P₀, t₀, hP₀, (sub_iff hP₀v (side_open hW s)).2 hd₀, Subset.rfl, rfl⟩
  refine ⟨P, t, hP, (sub_iff (valid_of hS hP) (side_open hW s)).1 h1, fun V u hV hd => ?_⟩
  have hVv := valid_of hS hV.1
  have h3 : V.side u = P.side t := (hV.2.2).antisymm (hmin ⟨V, u, hV.1, (sub_iff hVv (side_open hW s)).2 hd, by
    refine h2.trans ?_
    rw [sub_iff hVv (side_open (valid_of hS hP) _), opp_opp]
    exact ((sides (valid_of hS hP) t).disj.mono_left hV.2.2).symm, rfl⟩ hV.2.2)
  obtain ⟨y, hy⟩ := (trace_connected hVv).nonempty
  exact (side_disj hVv u).le_bot ⟨h3 ▸ inn_trace hS hP hV hy, hy⟩

end CriticalFK.P209
