import CriticalFK.P2014
import CriticalFK.P2122Ring
import CriticalFK.P2122Good
import CriticalFK.P1192Side

/-! P2126: two charts with one code have the same sides; so close to a typical scale the code fixes the kind of a chart (`P2014.Gap1_of` without a
statement on the reference law of the keys). -/
noncomputable section
open Set MeasureTheory Filter Topology
open scoped Classical ENNReal NNReal BigOperators
namespace CriticalFK.P2126
open I01 P1402 P1893 P1986 P2014
open P1302 (callers readsTarget)
open P1751 (requests)

variable {c : FiniteChartCode} {s : ChartScales} {P : ℕ → ℝ}

/-- Charts with one code have the same sides of the designated jumps. -/
theorem sides_eq {x₀ : PalmSample} {P₀ : ℝ} {m₀ : MosaicMarks} (H : P2122.Chart c x₀ P₀ m₀) {x y : PalmSample} {Q R : ℝ} {m m' : MosaicMarks}
    (hx : c.Realized x Q m) (hy : c.Realized y R m') : (H22.layout c R m' y).map Prod.fst = (H22.layout c Q m x).map Prod.fst := by
  have e : ∀ (z : PalmSample) (P : ℝ) (m : MosaicMarks) (t : ℕ), ((H22.layout c P m z).map Prod.fst)[t]? =
      ((requests c)[t]?).map fun r => if r.isJump then (readMosaicPiece z P (requests c) m t r).events.map fun e => e.step.side else [] := by
    intro z P m t
    have h : ((P1751.piecesOf c P m z)[t]?) = ((requests c)[t]?).map fun r => readMosaicPiece z P (requests c) m t r := by
      change (List.map _ (List.zipIdx _))[t]? = _
      rw [List.getElem?_map, List.getElem?_zipIdx, Option.map_map]
      cases (requests c)[t]? <;> simp [requests]
    unfold H22.layout
    rw [List.getElem?_map, List.getElem?_map, h]
    cases (requests c)[t]? with
    | none => rfl
    | some r => simp only [Option.map_some, P562.readMosaicPiece_request]
  refine List.ext_getElem? fun t => ?_
  rw [e, e]
  cases hr : (requests c)[t]? with
  | none => rfl
  | some r =>
    simp only [Option.map_some]
    by_cases hj : r.isJump = true
    swap
    · simp only [hj, ite_false, Bool.false_eq_true]
    simp only [hj, ite_true]
    obtain ⟨z, a, -, -, a1, -, a2⟩ := P1647.jump_read (x := x) (P := Q) (m := m) hr hj ((P865.adm_of hx.1).valid t r hr)
    obtain ⟨z', b, -, -, b1, -, b2⟩ := P1647.jump_read (x := y) (P := R) (m := m') hr hj ((P865.adm_of hy.1).valid t r hr)
    rw [a2, b2]
    simp only [List.map_cons, List.map_nil, Option.some.injEq, List.cons.injEq, and_true]
    by_cases hg : P865.isRing r = true
    · obtain ⟨σ, hσ⟩ := P2122.ring_side H hr hg
      rw [hσ x Q m hx a a1, hσ y R m' hy b b1]
    · obtain ⟨a', ε, rfl⟩ : ∃ a ε, r = .bridge a ε := by
        cases r <;> first | exact ⟨_, _, rfl⟩ | exact absurd rfl hg | exact absurd hj (by simp [MosaicRequest.isJump])
      have hr' : P1192.requestAt c t = some (.bridge a' ε) := hr
      obtain ⟨p, _, e1, σ, k, g1, -, -, -, g2, -, g3, -⟩ := P1192.bridge_data hx hr'
      obtain ⟨p', _, e2, σ', k', g1', -, -, -, g2', -, g3', -⟩ := P1192.bridge_data hy hr'
      have h := P1192.side_eq hx hy hr' g1 g1' (by rw [g2]; rfl) (by rw [g2']; rfl) g3 g3'
      have q1 : p = readMosaicPiece x Q (requests c) m t (.bridge a' ε) := Option.some.inj (g1.symm.trans (P1302.piece_at hr))
      have q2 : p' = readMosaicPiece y R (requests c) m' t (.bridge a' ε) := Option.some.inj (g1'.symm.trans (P1302.piece_at hr))
      rw [q1, a2] at g2
      rw [q2, b2] at g2'
      cases g2; cases g2'
      rw [g3, g3', h]; rfl

/-- What is asked of one chart with the code c. -/
structure Usable (c : FiniteChartCode) (bound : ℕ) (P : ℝ) (m : MosaicMarks) (x : PalmSample) : Prop where
  one : 1 < P
  marks : boundedChartMarks c bound m
  draft : Draft c P m x
  code : codeAt c P m x = c
  typ : KeyTypical c P (keyOf c P m x)

theorem Usable.real {bound : ℕ} {P : ℝ} {m : MosaicMarks} {x : PalmSample} (h : Usable c bound P m x) : c.Realized x P m := ⟨h.draft.1, h.code⟩

/-- **Close to a typical scale the code fixes the kind.** -/
theorem kind_near (hc : c.Separable) {x₀ : PalmSample} {P₀ : ℝ} {m₀ : MosaicMarks} (H : P2122.Chart c x₀ P₀ m₀) (bound : ℕ)
    (hP : ∀ j, 1 < P j) (ht : Tendsto P atTop atTop) (G : Generic c s) :
    ∃ V, IsOpen V ∧ s ∈ V ∧ ∃ n₀ : ℕ, ∀ j ≥ n₀, ∀ j' ≥ n₀, ∀ m x m' x', Usable c bound (P j) m x → Usable c bound (P j') m' x' →
      keyScales c (P j) (keyOf c (P j) m x) ∈ V → keyScales c (P j') (keyOf c (P j') m' x') ∈ V → SameKind c (P j) m x (P j') m' x' := by
  obtain ⟨N, N', hD⟩ := dat_near hc hP ht G
  obtain ⟨V, v1, v2, n₀, hV⟩ := birth_near (N := N) (N' := N') hc bound hP ht G
  obtain ⟨A, hA, B, hB, hAB⟩ := mem_prod_iff.1 hD
  obtain ⟨n₁, hn⟩ := mem_atTop_sets.1 hA
  obtain ⟨W, w1, w2, w3⟩ := mem_nhds_iff.1 hB
  refine ⟨V ∩ W, v1.inter w2, ⟨v2, w3⟩, max n₀ n₁, fun j hj j' hj' m x m' x' g g' hs hs' => ?_⟩
  have has : ∀ {j m x}, max n₀ n₁ ≤ j → keyScales c (P j) (keyOf c (P j) m x) ∈ V ∩ W → Usable c bound (P j) m x →
      Has c N N' ((H22.layout c P₀ m₀ x₀).map Prod.fst) (P j) m x := fun {j m x} hj hs g => by
    refine ⟨g.one, g.draft, g.code, ?_, sides_eq H H.real g.real⟩
    exact hAB (show (j, keyScales c (P j) (keyOf c (P j) m x)) ∈ A ×ˢ B from ⟨hn _ ((le_max_right _ _).trans hj), w1 hs.2⟩) m x (whole_of g.draft g.code) rfl
  have h1 := has hj hs g
  have h2 := has hj' hs' g'
  have C := h1.core hc h2
  exact ⟨h1.rank h2, C.side, hV j ((le_max_left _ _).trans hj) j' ((le_max_left _ _).trans hj') _ m x m' x' g.marks g'.marks g.typ g'.typ hs.1 hs'.1 h1 h2,
    C.order, C.child⟩

end CriticalFK.P2126
#print axioms CriticalFK.P2126.kind_near
