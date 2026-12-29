import CriticalFK.P1862One
import CriticalFK.P1832Plan
import CriticalFK.P705State
import CriticalFK.P1437
import CriticalFK.P565Fields
import CriticalFK.P38CollectionAction

/-! P1862: two good tours with the same scene show the same (`same_all`), and `P1832.Gap5` from `Typical Good`. -/
noncomputable section
open Set MeasureTheory ProbabilityTheory Filter Topology IGBlueprint
open scoped ENNReal NNReal Classical
namespace CriticalFK.P1862
open I01 P704 K13 P1832

variable {r r' : Tour}

/-- The scene of the tour r. -/
structure SameScene (r r' : Tour) : Prop where
  area : P1862.area r = P1862.area r'
  blue : (P1862.area r).toFiniteMeasure.restrict (frame r.1.2.1.1.1 '' S08.sideDomain r.1.2.1.1.2.1 r.1.2.1.1.2.2) =
    (P1862.area r').toFiniteMeasure.restrict (frame r'.1.2.1.1.1 '' S08.sideDomain r'.1.2.1.1.2.1 r'.1.2.1.1.2.2)
  central : P1862.central r = P1862.central r'
  sign : ∀ s, signed r.1 s = signed r'.1 s

theorem scene_eq (h : limitScene r.1 = limitScene r'.1) : SameScene r r' := by
  obtain ⟨h1, h2⟩ := Prod.mk.inj h
  obtain ⟨h1, h3⟩ := Prod.mk.inj h1
  obtain ⟨h2, h4⟩ := Prod.mk.inj h2
  obtain ⟨h4, h5⟩ := Prod.mk.inj h4
  refine ⟨h1, h3, ?_, fun s => by cases s <;> assumption⟩
  have := congrArg ST3.Loop.trace h2
  rwa [P38.loop_map_trace, P38.loop_map_trace] at this

theorem SameScene.symm (h : SameScene r r') : SameScene r' r := ⟨h.area.symm, h.blue.symm, h.central.symm, fun s => (h.sign s).symm⟩

theorem mult_of (G : Good r) (h : SameScene r r') {a : ST3.NonconstantLoop} (ha : (loops r.1).multiplicity a ≠ 0) :
    (loops r'.1).multiplicity a = (loops r.1).multiplicity a ∧ ∀ s, HasSign r.1 s a.val.trace → HasSign r'.1 s a.val.trace := by
  have key : ∀ s, HasSign r.1 s a.val.trace → (loops r'.1).multiplicity a = (loops r.1).multiplicity a ∧ HasSign r'.1 s a.val.trace := by
    intro s hs
    have h1 : (signed r.1 s).multiplicity a = (loops r.1).multiplicity a := ite_eq_left hs
    have h2 : (signed r'.1 s).multiplicity a = if HasSign r'.1 s a.val.trace then (loops r'.1).multiplicity a else 0 := rfl
    rw [← h.sign s, h1] at h2
    split_ifs at h2 with h3
    · exact ⟨h2.symm, h3⟩
    · exact absurd h2 ha
  obtain ⟨s, hs⟩ := exists_sign G ha
  exact ⟨(key s hs).1, fun s hs => (key s hs).2⟩

theorem collection_ext {Γ Γ' : ST3.LoopCollection} (h : ∀ a, Γ.multiplicity a = Γ'.multiplicity a) : Γ = Γ' := by
  obtain ⟨m, f⟩ := Γ
  obtain ⟨m', f'⟩ := Γ'
  obtain rfl : m = m' := funext h
  rfl

theorem same_loops (G : Good r) (G' : Good r') (h : SameScene r r') : loops r.1 = loops r'.1 := by
  refine collection_ext fun a => ?_
  by_cases ha : (loops r.1).multiplicity a = 0
  · by_contra hne
    have := (mult_of G' h.symm (a := a) fun h0 => hne (ha.trans h0.symm)).1
    exact hne this
  · exact (mult_of G h ha).1.symm

theorem frontier_loop (G : Good r) {n : ℕ} (hn : Met r.2.1 n) (hk : (caller r.2.1 n).kind = 0) :
    ∃ a, (loops r.1).multiplicity a ≠ 0 ∧ a.val.trace = frontier (region r n) := by
  obtain ⟨W, h1, h2, -, -, h4⟩ := caller_two G hn hk
  obtain ⟨a, ha, hT⟩ := G.walls.loop _ _ h1 h2
  exact ⟨a, ha, hT.trans h4.frontierA.symm⟩

theorem other_side {T A B A' B' : Set Sph} (h : P209.TwoSides T A B) (h' : P209.TwoSides T A' B') : (A' = A ∧ B' = B) ∨ (A' = B ∧ B' = A) := by
  have key : ∀ {A B A' B' : Set Sph}, P209.TwoSides T A B → P209.TwoSides T A' B' → A' ⊆ A → A' = A ∧ B' = B := by
    intro A B A' B' h h' hs
    have h1 : A' = A := by
      refine hs.antisymm ?_
      rcases h'.side_of h.connA.isPreconnected h.disjA with h2 | h2
      · exact h2
      · obtain ⟨z, hz⟩ := h'.connA.nonempty
        exact absurd (h2 (hs hz)) (disjoint_left.1 h'.disj hz)
    refine ⟨h1, ?_⟩
    have e : ∀ {A B : Set Sph}, P209.TwoSides T A B → B = Tᶜ \ A := fun {A B} k => by
      rw [← k.union, union_sdiff_left]; exact (k.disj.symm.sdiff_eq_left).symm
    rw [e h', e h, h1]
  rcases h.side_of h'.connA.isPreconnected h'.disjA with h1 | h1
  · exact Or.inl (key h h' h1)
  · exact Or.inr (key h.symm h' h1)

theorem same_root (G : Good r) (G' : Good r') (h : SameScene r r') (b : Bool) : region r (rootCaller r.2.1 b) = region r' (rootCaller r'.2.1 b) := by
  have h1 := root_two G (roots G)
  have h2 := root_two G' (roots G')
  rw [← h.central] at h2
  rcases other_side h1 h2 with ⟨h3, h4⟩ | ⟨h3, -⟩
  · cases b
    · exact h4.symm
    · exact h3.symm
  · exfalso
    have e := h.blue
    rw [← G.walls.blue, ← G'.walls.blue, ← h.area, h3] at e
    have e1 := congrArg (fun μ : FiniteMeasure Sph => (μ : Measure Sph) (region r (rootCaller r.2.1 true))) e
    simp only [FiniteMeasure.restrict_measure_eq] at e1
    rw [Measure.restrict_apply_self, Measure.restrict_apply h1.openA.measurableSet, h1.disj.inter_eq, measure_empty] at e1
    exact (G.walls.mass true).ne' e1

theorem same_coin (G : Good r) (G' : Good r') (h : SameScene r r') : coin r = coin r' := by
  obtain ⟨a, ha, hT⟩ := frontier_loop G (roots G true).1 (roots G true).2.1
  rw [(root_two G (roots G)).frontierA] at hT
  have h1 := (mult_of G h ha).2 (coin r) (by rw [hT]; exact coin_sign G)
  rw [hT, h.central] at h1
  rcases sign_cases G' h1 with ⟨-, h2⟩ | ⟨m, hm, h2, -⟩
  · exact h2
  · exact absurd h2.symm (off_frontier G' hm)

theorem root_bit (G : Good r) (b : Bool) : (caller r.2.1 (rootCaller r.2.1 b)).interiorSide = if b then coin r else !coin r := by
  cases b
  · exact roots_opposite (roots G true) (roots G false)
  · rfl

theorem same_sides (G : Good r) (G' : Good r') (h : SameScene r r') : SameSides r r' := by
  rintro n n' ⟨hn, hn', hR, hk'⟩ hk
  have hk' := hk'.1 hk
  change region r n = region r' n' at hR
  by_cases hi : (S11.callerIndex n).1 = r.2.1.1.2.2.1
  · obtain ⟨b, hb, hs⟩ := central_caller G (roots G) hn hk hi
    have hT := root_two G (roots G)
    have hf : frontier (region r n) = central r := by
      rw [hb]; cases b
      · exact hT.symm.frontierA
      · exact hT.frontierA
    obtain ⟨b', hb', hs'⟩ := central_caller G' (roots G') hn' hk' (index_of_frontier G' hn' hk' (by rw [← hR, hf, h.central]))
    have e : region r (rootCaller r.2.1 b) = region r (rootCaller r.2.1 b') := by rw [← hb, hR, hb', same_root G G' h]
    have : b = b' := by
      by_contra hne
      cases b <;> cases b' <;> simp only [not_true_eq_false, reduceCtorEq, not_false_eq_true] at hne
      · obtain ⟨z, hz⟩ := hT.connA.nonempty; exact disjoint_left.1 hT.disj hz (e ▸ hz)
      · obtain ⟨z, hz⟩ := hT.connA.nonempty; exact disjoint_left.1 hT.disj hz (e ▸ hz)
    subst this
    rw [hs, hs', root_bit G, root_bit G', same_coin G G' h]
  · have hO : Off r n := ⟨hn, hk, hi⟩
    have hO' : Off r' n' := by
      refine ⟨hn', hk', fun hi' => off_frontier G hO ?_⟩
      obtain ⟨b, hb, -⟩ := central_caller G' (roots G') hn' hk' hi'
      have hT := root_two G' (roots G')
      rw [hR, hb, h.central]; cases b
      · exact hT.symm.frontierA
      · exact hT.frontierA
    obtain ⟨a, ha, hT⟩ := frontier_loop G hn hk
    obtain ⟨s, hs⟩ := exists_sign G ha
    have hs' := (mult_of G h ha).2 s hs
    have key : ∀ {r : Tour} {n : ℕ}, Good r → Off r n → a.val.trace = frontier (region r n) → HasSign r.1 s a.val.trace →
        s = (caller r.2.1 n).interiorSide := by
      intro r n G hO hT hs
      rcases sign_cases G hs with ⟨h2, -⟩ | ⟨m, hm, h2, h3⟩
      · exact absurd (hT.symm.trans h2) (off_frontier G hO)
      · rw [h3]; exact side_inj G hm hO (h2.symm.trans hT)
    rw [← key G hO hT hs, ← key G' hO' (by rw [hT, hR]) hs']

theorem same_roots (G : Good r) (G' : Good r') (h : SameScene r r') : SameRoots r r' := fun b =>
  ⟨(roots G b).1, (roots G' b).1, same_root G G' h b, by simp only [(roots G b).2.1, (roots G' b).2.1]⟩

/-- The state is read from the area, almost surely for all tours by the same function. -/
theorem state_ae (hC : CriticalFK.S02.CLE4SphereLaw) : ∃ ρ : ST2.SphereProbability → ST2.State, Typical fun r => ρ (area r) = (framed r.1.2.1.1.1).1 := by
  obtain ⟨ρ, -, h⟩ := P705.StateFromArea_of P1437.sphere_area_input hC
  refine ⟨ρ, fun Λ q hΛ hS hq => ?_⟩
  have := hq.markov
  have h1 : ∀ᵐ z ∂S09.sphereMarkedLaw, ρ (framed z.1).1.2 = (framed z.1).1 := by
    have h2 : ∀ᵐ y ∂S09.sphereMarkedLaw.map Prod.fst, ρ (framed y).1.2 = (framed y).1 := by
      refine Measure.AbsolutelyContinuous.ae_le ?_ h
      exact P565.marked_fst_ac
    exact ae_of_ae_map measurable_fst.aemeasurable h2
  have h3 : ∀ᵐ v ∂Λ, ρ (framed v.2.1.1.1).1.2 = (framed v.2.1.1.1).1 := ae_of_ae_map (by fun_prop) (hS.ae_le h1)
  refine ae_of_ae_map measurable_fst.aemeasurable (p := fun v : Input => ρ (framed v.2.1.1.1).1.2 = (framed v.2.1.1.1).1) ?_
  rw [← Measure.fst, Measure.fst_compProd]; exact h3

/-- **The scene shows the view, the bits and the roots.** -/
theorem Gap5_of_good (hC : CriticalFK.S02.CLE4SphereLaw) (hG : Typical Good) : CriticalFK.P1832.Gap5 := by
  obtain ⟨ρ, hρ⟩ := state_ae hC
  intro Λ q h1 h2 h3
  refine ⟨{r | Good r ∧ ρ (area r) = (framed r.1.2.1.1.1).1}, (hG Λ q h1 h2 h3).and (hρ Λ q h1 h2 h3), ?_⟩
  rintro r ⟨G, e⟩ r' ⟨G', e'⟩ hs hh
  have h := scene_eq hs
  refine ⟨⟨?_, same_loops G G' h⟩, same_sides G G' h, same_roots G G' h⟩
  unfold realField
  rw [← e, ← e', h.area, hh]

end CriticalFK.P1862
