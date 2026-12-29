import CriticalFK.P2212State
import CriticalFK.P2212Out

/-! P2212, part 4: **the list** (nothing random). In a small connected window Q what a route has found up to a reference time is: its trunk there, the loops which it has touched in a larger window Y
(both by `state_finite`, at the last marker on the way out), and loops which come to Q from outside of Y (finitely many traces): `hull_finite`. All windows together: `listed_of`. -/
set_option autoImplicit false
noncomputable section
open MeasureTheory Set Filter Topology IGBlueprint
open scoped ENNReal NNReal Classical
namespace CriticalFK.P2212
open CriticalFK.I01
open P1552 K13
open P598 (Inside)
open P2006 (Few Twins Live Crossing Inner Meets Partner)
open P2040 (Ref key info hull bigs loops found Listed)
open P2211 (dom tr Ok)

/-- The routes of a caller inside K stay in K. -/
theorem track_inside {w : Full} (G : Fair w) {V : Visits} (hV : Tour w V) {n : ℕ} (hn : Visited V n) {K : Window} (hK : IsCompact (closure (points K)))
    (hi : S11.InternalCaller (caller w.2.1 n) (points K)) {j : ℕ} {v : ℝ≥0} (hv : (v : ℝ≥0∞) < life w.2 n j) : track w.2 n j v ∈ onSphere K := by
  have hm := P2211.met hV hn
  obtain ⟨x, y, x0, xy, y1, ex, -, -⟩ := ((G.level V hV).line n hn j _ _).1 ⟨v, v, le_rfl, hv, rfl, rfl⟩
  have H := (G.slots n hm).all.ok
  have ht := P227.slot_test H j
  have hz : track w.2 n j v ∈ (S11.fanPortion K13.depth (K13.alone w.2.1) 0 n (S11.targetPoint (K13.alone w.2.1) 0 n j)).trace := ⟨x, ⟨x0, xy.trans y1⟩, ex⟩
  rw [← P227.slot_path H ht] at hz
  have hcl : track w.2 n j v ∈ closure (P2040.region w.2 n) := by
    show _ ∈ closure (S11.callerRegion (K13.alone w.2.1) 0 n)
    rw [← P227.slot_region (M := ∅) (d := K13.depth)]
    exact ((P227.slot_ok H).inside _ ht _ hz).elim (fun h => subset_closure h) fun h => frontier_subset_closure h
  rw [(G.ok.nice n hm).reg hK hi] at hcl
  have hc : IsCompact (closure (dom w.2 n)) := hK.of_isClosed_subset isClosed_closure (hi.trans subset_closure)
  exact image_mono hi ((closure_minimal (image_mono subset_closure) (hc.image OnePoint.continuous_coe).isClosed) hcl)

/-- A caller with a reference time crosses, and its route visits O₁. -/
theorem ref_hit {w : Full} (G : Fair w) {V : Visits} (hV : Tour w V) {n : ℕ} (hn : Visited V n) {M : Set Sph} {P O₁ O : Window} (hP : points P ⊆ points O₁)
    (hK : IsCompact (closure (points O₁))) {j : ℕ} {a : ℝ≥0} (h : Ref M P O₁ O w.2 n j a) :
    (Crosses P O₁ w.2 n ∨ Crosses O₁ O w.2 n) ∧ ∃ v : ℝ≥0, (v : ℝ≥0∞) < life w.2 n j ∧ track w.2 n j v ∈ onSphere O₁ := by
  obtain ⟨h1, -, ⟨-, a₀, b1, u, b2, b3, b4, b5⟩ | ⟨rfl, b1, b2⟩⟩ := h
  · exact ⟨.inl (G.cross hV hn b3 b5 fun hi => b4 (track_inside G hV hn hK hi (P2040.low b1 h1))), u, b3, image_mono hP b5⟩
  · exact ⟨.inr (G.cross hV hn h1 b1 b2), 0, h1, b1⟩

/-- **What is found, in one window.** -/
theorem hull_finite {ω : ℕ → Full} (G : ∀ s, Fair (ω s)) {P O₁ O Q Y Z W W' X : Window} (hP : points P ⊆ points O₁) (cO₁ : IsCompact (closure (points O₁)))
    (hQY : points Q ⊆ points Y) (hYW : points Y ⊆ points W) (hZW : points Z ⊆ points W) (hW : points W ⊆ points W') (hWX : points W ⊆ points X)
    (cQ : IsPreconnected (points Q)) (cY : IsCompact (closure (points Y))) (place : points O ⊆ points W ∨ Disjoint (onSphere O) (onSphere Z))
    (cl : Classes (fun w w' => Crossing W W' w.2 w'.2 ∧ Inner W' w.2 w'.2 ∧ ∀ V V', Tour w V → Tour w' V' → P2040.SameLoops Y W X w V w' V') ω)
    (f1 : ∀ s, Few P O₁ (ω s).2) (f2 : ∀ s, Few O₁ O (ω s).2) (f3 : ∀ s, Few W W' (ω s).2) {M M' : Set Sph} (hM : M.Finite) (hM' : M'.Finite) (hMZ : M' ⊆ onSphere Z)
    (hl : ∀ s V, Tour (ω s) V → Leaves M' Y Z (ω s) V) (rg : (Regs Q Y X ω).Finite) :
    {h | ∃ s V n j a, Tour (ω s) V ∧ Visited V n ∧ Ref M P O₁ O (ω s).2 n j a ∧ h = hull (ω s).2 n j a ∩ onSphere Q}.Finite := by
  have hQX : points Q ⊆ points X := hQY.trans (hYW.trans hWX)
  have S := state_finite (K₁ := P) (K₁' := O₁) (K₂ := O₁) (K₂' := O) G hW cl f1 f2 f3 (hM.union hM') (seen Y Q)
    (fun s t V V' n j a m k b hV hV' h h' B => seen_mates ((G s).level V hV) ((G t).level V' hV') hYW hWX hQX (h V V' hV hV') (h' V' V hV' hV) B)
    fun s V n j k a _ _ _ _ h => seen_congr h
  let T : Set (Set Sph) := {∅, onSphere Q} ∪ (fun R => closure R ∩ onSphere Q) '' Regs Q Y X ω
  have hT : T.Finite := (toFinite _).union (rg.image _)
  refine ((((S.insert (∅, ∅)).prod hT.finite_subsets).image fun p : (Set Sph × Set Sph) × Set (Set Sph) => (p.1.1 ∩ onSphere Q) ∪ p.1.2 ∪ ⋃₀ p.2)).subset ?_
  rintro _ ⟨s, V, n, j, a, hV, hn, hr, rfl⟩
  have g := G s
  have l := g.level V hV
  have hit := (ref_hit g hV hn hP cO₁ hr).1
  let B : Set (Set Sph) := {t | ∃ A ∈ loops (ω s).2 n, (∃ v ≤ a, track (ω s).2 n j v ∈ closure A ∧ track (ω s).2 n j v ∉ onSphere Y) ∧ t = closure A ∩ onSphere Q}
  refine ⟨(seen Y Q (ω s).2 n j a, B), ⟨?_, ?_⟩, ?_⟩
  · -- the last marker
    have val : ∀ c : ℝ≥0, (c : ℝ≥0∞) < life (ω s).2 n j → track (ω s).2 n j c ∈ onSphere W → (track (ω s).2 n j c ∈ M ∪ M' ∨ c = 0) →
        seen Y Q (ω s).2 n j c ∈ ⋃ s, vals P O₁ O₁ O W W' (M ∪ M') (seen Y Q) (ω s) := fun c h1 h2 h3 =>
      mem_iUnion.2 ⟨s, V, n, j, c, hV, hn, hit.imp id .inl, h1, h2, h3, rfl⟩
    rcases place with hO | hO
    · exact .inr (val a hr.1 (image_mono hO hr.2.1) (hr.2.2.imp (fun h => .inl h.1) fun h => h.1))
    let C : Set ℝ≥0 := {c | c ≤ a ∧ track (ω s).2 n j c ∈ M'}
    have hC : C.Finite := Set.Finite.of_finite_image (hM'.subset (by rintro _ ⟨c, hc, rfl⟩; exact hc.2)) ((l.inj n hn j).mono fun c hc => P2040.low hc.1 hr.1)
    have ho : track (ω s).2 n j a ∉ onSphere Z := fun h => disjoint_left.1 hO hr.2.1 h
    rcases C.eq_empty_or_nonempty with h0 | h0
    · refine .inl (seen_none fun v hv hvY => ?_)
      obtain ⟨c, -, c2, c3⟩ := hl s V hV n hn j v a hv hr.1 hvY ho
      exact (h0 ▸ (show c ∈ C from ⟨c2, c3⟩) : c ∈ (∅ : Set ℝ≥0))
    · obtain ⟨c, hc, hmax⟩ := hC.exists_maximalFor id C h0
      refine .inr ?_
      rw [show seen Y Q (ω s).2 n j a = _ from seen_cut hc.1 fun v hv hvY => ?_]
      · exact val c (P2040.low hc.1 hr.1) (image_mono hZW (hMZ hc.2)) (.inl (.inr hc.2))
      · obtain ⟨c', c1, c2, c3⟩ := hl s V hV n hn j v a hv hr.1 hvY ho
        exact c1.trans ((le_total c c').elim (fun h => hmax (show c' ∈ C from ⟨c2, c3⟩) h) id)
  · -- loops from outside
    rintro _ ⟨A, hA, ⟨v, hv, h1, h2⟩, rfl⟩
    rcases (closure A ∩ onSphere Q).eq_empty_or_nonempty with h3 | h3
    · exact .inl (.inl h3)
    by_cases h4 : onSphere Q ⊆ A
    · exact .inl (.inr (inter_eq_right.2 (h4.trans subset_closure)))
    obtain ⟨p, p1, p2⟩ := loop_cross g.ok hV hn hA cQ cY h3 (fun h => h2 (h h1)) h4
    refine .inr ⟨_, ⟨s, p, p1, rfl⟩, ?_⟩
    have hs : onSphere Q ⊆ onSphere X := image_mono hQX
    have e := clos_trace (A := P2040.region (ω s).2 p ∩ onSphere X) (B := A) (P2211.open_on Q) (by rw [p2, inter_assoc, inter_eq_right.2 hs])
    exact e
  · ext z
    constructor
    · rintro ((⟨h1, h2⟩ | h) | ⟨_, ⟨A, hA, ⟨v, hv, h1, -⟩, rfl⟩, h3, h4⟩)
      · exact ⟨.inl h1.1, h2⟩
      · obtain ⟨A, ⟨hA, v, hv, h1, -⟩, h3, h4⟩ := mem_iUnion₂.1 h
        exact ⟨.inr (mem_iUnion₂.2 ⟨A, ⟨hA, v, hv, h1⟩, h3⟩), h4⟩
      · exact ⟨.inr (mem_iUnion₂.2 ⟨A, ⟨hA, v, hv, h1⟩, h3⟩), h4⟩
    · rintro ⟨h | h, hz⟩
      · exact .inl (.inl ⟨⟨h, image_mono hQY hz⟩, hz⟩)
      · obtain ⟨A, ⟨hA, v, hv, h1⟩, h2⟩ := mem_iUnion₂.1 h
        by_cases hY : track (ω s).2 n j v ∈ onSphere Y
        · exact .inl (.inr (mem_iUnion₂.2 ⟨A, ⟨hA, v, hv, h1, hY⟩, h2, hz⟩))
        · exact .inr ⟨_, ⟨A, hA, ⟨v, hv, h1, hY⟩, rfl⟩, h2, hz⟩

/-- **Finitely many pasts in O.** -/
theorem key_finite {ω : ℕ → Full} (G : ∀ s, Fair (ω s)) {P O₁ O O' : Window} (hP : points P ⊆ points O₁) (cO₁ : IsCompact (closure (points O₁))) (hO : points O ⊆ points O')
    (cl : Classes (fun w w' => Crossing O O' w.2 w'.2 ∧ Inner O' w.2 w'.2) ω)
    (f1 : ∀ s, Few P O₁ (ω s).2) (f2 : ∀ s, Few O₁ O (ω s).2) (f3 : ∀ s, Few O O' (ω s).2) {M : Set Sph} (hM : M.Finite) :
    {h | ∃ s V n j a, Tour (ω s) V ∧ Visited V n ∧ Ref M P O₁ O (ω s).2 n j a ∧ h = key O (ω s).2 n j a}.Finite := by
  have S := state_finite (K₁ := P) (K₁' := O₁) (K₂ := O₁) (K₂' := O) (R := fun _ _ => True) G hO (cl.mono fun _ _ h _ => ⟨h.1, h.2, trivial⟩) f1 f2 f3 hM (key O)
    (fun s t V V' n j a m k b hV hV' _ _ B => P2040.key_eq ((G s).level V hV) ((G t).level V' hV') B le_rfl le_rfl B.point B.inside)
    fun s V n j k a hV hn h1 h2 h => by
      have half : ∀ {j k : ℕ}, (a : ℝ≥0∞) < life (ω s).2 n j → (a : ℝ≥0∞) < life (ω s).2 n k → (∀ q ≤ a, track (ω s).2 n j q = track (ω s).2 n k q) → ∀ x y,
          Before (ω s).2 n j x y ∧ Before (ω s).2 n j y (track (ω s).2 n j a) → Before (ω s).2 n k x y ∧ Before (ω s).2 n k y (track (ω s).2 n k a) := by
        rintro j k h1 h2 h x y ⟨⟨v, v', a1, a2, a3, a4⟩, u, u', b1, b2, b3, b4⟩
        have hin := ((G s).level V hV).inj n hn j
        obtain rfl := hin b2 h1 b4
        obtain rfl := hin a2 (P2040.low b1 b2) (a4.trans b3.symm)
        exact ⟨⟨v, v', a1, P2040.low b1 h2, by rw [← h v (a1.trans b1)]; exact a3, by rw [← h v' b1]; exact a4⟩, v', u', b1, h2, by rw [← h v' b1]; exact a4, rfl⟩
      unfold key
      refine Prod.ext rfl (Prod.ext rfl ?_)
      ext ⟨x, y⟩
      exact and_congr_right fun _ => and_congr_right fun _ => ⟨half h1 h2 h x y, half h2 h1 (fun q hq => (h q hq).symm) x y⟩
  refine S.subset ?_
  rintro _ ⟨s, V, n, j, a, hV, hn, hr, rfl⟩
  exact mem_iUnion.2 ⟨s, V, n, j, a, hV, hn, (ref_hit (G s) hV hn hP cO₁ hr).1.imp id .inl, hr.1, hr.2.1, hr.2.2.imp (fun h => h.1) fun h => h.1, rfl⟩

/-- **The list.** -/
theorem listed_of {ω : ℕ → Full} (G : ∀ s, Fair (ω s)) {P O₁ O₂ O₂' O X : Window} (hP : points P ⊆ points O₁) (cO₁ : IsCompact (closure (points O₁)))
    (pO₁ : IsPreconnected (points O₁)) (hO₂ : points O₂' ⊆ points O₂) (cO₂ : IsCompact (closure (points O₂')))
    {N : ℕ} {Q : Fin N → Window} (hX : points X ⊆ ⋃ i, points (Q i)) (r1 : (Regs P O₁ X ω).Finite) (r2 : (Regs O₁ O X ω).Finite) (r3 : (Regs O₁ O₂' X ω).Finite)
    (hk : ∀ M : Set Sph, M.Finite → {h | ∃ s V n j a, Tour (ω s) V ∧ Visited V n ∧ Ref M P O₁ O (ω s).2 n j a ∧ h = key O (ω s).2 n j a}.Finite)
    (hh : ∀ M : Set Sph, M.Finite → ∀ i, {h | ∃ s V n j a, Tour (ω s) V ∧ Visited V n ∧ Ref M P O₁ O (ω s).2 n j a ∧ h = hull (ω s).2 n j a ∩ onSphere (Q i)}.Finite) :
    Listed P O₁ O₂ O X ω := by
  intro M hM _
  refine ((hk M hM).prod ((r1.union r2).prod (((Set.Finite.pi fun i => hh M hM i).image fun T : Fin N → Set Sph => (⋃ i, T i) ∩ onSphere X).prod r3.finite_subsets))).subset ?_
  rintro _ ⟨s, V, n, j, a, hV, hn, hr, rfl⟩
  obtain ⟨hit, v, hv, hvO⟩ := ref_hit (G s) hV hn hP cO₁ hr
  refine ⟨⟨s, V, n, j, a, hV, hn, hr, rfl⟩, hit.imp (fun h => ⟨s, n, h, rfl⟩) (fun h => ⟨s, n, h, rfl⟩), ⟨fun i => hull (ω s).2 n j a ∩ onSphere (Q i), fun i _ => ⟨s, V, n, j, a, hV, hn, hr, rfl⟩, ?_⟩, ?_⟩
  · show (⋃ i, hull (ω s).2 n j a ∩ onSphere (Q i)) ∩ onSphere X = hull (ω s).2 n j a ∩ onSphere X
    have : onSphere X ⊆ ⋃ i, onSphere (Q i) := by
      rintro _ ⟨y, hy, rfl⟩
      obtain ⟨i, hi⟩ := mem_iUnion.1 (hX hy)
      exact mem_iUnion.2 ⟨i, y, hi, rfl⟩
    rw [← inter_iUnion, inter_assoc, inter_eq_right.2 this]
  · rintro _ ⟨A, ⟨hA, h1, h2⟩, rfl⟩
    obtain ⟨p, p1, p2⟩ := loop_cross (G s).ok hV hn hA pO₁ cO₂ h1 (fun h => h2 (h.trans (image_mono hO₂)))
      fun h => ((G s).ok.nice n (P2211.met hV hn)).off hA hv (h hvO)
    exact ⟨s, p, p1, by rw [p2]⟩

end CriticalFK.P2212
#print axioms CriticalFK.P2212.hull_finite
#print axioms CriticalFK.P2212.listed_of
