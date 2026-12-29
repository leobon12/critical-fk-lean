import CriticalFK.P2195Time

/-! P2195, part 2: a node a of the tree T of an entry stands at the caller l from the time s₀ on (`Found`); then `NodePlace` holds at a (`place_of`). Below a caller of the surface every node is found, with s₀ = 0 (`found_below`). -/
set_option autoImplicit false
noncomputable section
open Set MeasureTheory Filter Topology
open scoped ENNReal NNReal Classical
namespace CriticalFK.P2195
open I01 P1153 P1624
open P2036 (nd)
open P598 (BornAt)
open P873 (child)
open P2079 (Steps per)
open P1996 (limitOf)

variable {Ω : Type} [MeasurableSpace Ω] {x : RawSurfaceData Ω} {c : FiniteChartCode} {b : Fin c.blocks} {z : Ω × MosaicMarks}

/-- The entry n shows the caller d of the surface (all but the birth number). -/
def Shows (v : SurfaceInput) (n : Unit ⊕ S12.PrimaryNode) (d : S12.Address) : Prop := ∃ w, n = .inr w ∧ w.2 = (nd v d).2

/-- The node a of the tree T (entry i) is the caller l from the time s₀ on, its child k is the child m k of l. -/
def Found (x : RawSurfaceData Ω) (c : FiniteChartCode) (b : Fin c.blocks) (z : Ω × MosaicMarks) (i : ℕ) (T : S12.PrimaryInput) (a : S12.Address) : Prop :=
  ∃ (l : S12.Address) (s₀ : ℝ≥0) (m : ℕ → ℕ), (∀ u, nodePath (T a) u = path (nd (surfaceInput x z.1) l) (s₀ + u)) ∧ Function.Injective m ∧
    (∀ j k u, BornAt (surfaceInput x z.1) l j k u → s₀ < u → ∃ k, m k = j) ∧
    ∀ k, Shows (surfaceInput x z.1) (T (a ++ [k])) (child l (m k)) ∧ limitOf MosaicPiece.part x c b z (.inl (i,a ++ [k])) = P598.core .marks (surfaceInput x z.1) (child l (m k))

theorem normal_path (e : EntryMode) (T : S12.PrimaryInput) (a) : nodePath (normalTree e T a) = nodePath (T a) := by
  unfold normalTree
  cases T a with
  | inl u => rfl
  | inr v => dsimp only; split_ifs <;> rfl

theorem normal_sign {e : EntryMode} {T : S12.PrimaryInput} {a} {w} (h : T a = .inr w) : ∃ w', normalTree e T a = .inr w' ∧ P598.signOf w' = P598.signOf w := by
  unfold normalTree
  rw [h]
  dsimp only
  split_ifs
  · exact ⟨_, rfl, rfl⟩
  · exact ⟨_, rfl, rfl⟩

theorem below_eq : P598.below' = P1163.below := rfl

/-- **`NodePlace` at one node.** -/
theorem place_of (S : P1860.Fit x z.1) {i : ℕ} {e : EntryMode} {T : S12.PrimaryInput} {a : S12.Address} (hF : Found x c b z i T a) {C : ℝ} {ζ : ℝ≥0} {τ : ℕ → ℝ≥0} {σ : ℕ → Fin 2}
    (h : IsRoute C univ (fun k => nodePositive (normalTree e T (a ++ [k]))) (fun k => nodePerimeter (normalTree e T (a ++ [k]))) ζ (nodePath (normalTree e T a)) τ σ) :
    ∃ (l : S12.Address) (s₀ : ℝ≥0) (p : S12.PrimaryNode) (m : ℕ → ℕ), P598.nodeAt (surfaceInput x z.1) l = some p ∧ 0 < ζ ∧ P598.lifeOf p = ((s₀ + ζ : ℝ≥0) : ℝ≥0∞) ∧ Function.Injective m ∧
      (∀ k u, nodePath (normalTree e T a) u k = P598.sideOf p k (s₀ + u)) ∧
      (∀ k, BornAt (surfaceInput x z.1) l (m k) (σ k) (s₀ + τ k)) ∧ (∀ j k' u, BornAt (surfaceInput x z.1) l j k' u → s₀ < u → ∃ k, m k = j) ∧
      ∀ k, limitOf MosaicPiece.part x c b z (.inl (i,a ++ [k])) = P598.core .marks (surfaceInput x z.1) (P598.kid l (m k)) ∧
        P2024.Shown (surfaceInput x z.1) (normalTree e T (a ++ [k])) (P598.kid l (m k)) := by
  obtain ⟨l, s₀, m, h1, h2, h3, h4⟩ := hF
  have F := P2066.facts_of S
  obtain ⟨K, θ, G⟩ := P2079.steps_exist S
  simp only [P1771.normal_positive, P1771.normal_perimeter, normal_path] at h ⊢
  have hb := route_births S h h1 (fun k => by
      obtain ⟨w, q1, q2⟩ := (h4 k).1
      rw [q1]
      unfold per
      rw [show (x.primary.limit z.1).tree (child l (m k)) = _ from F.tree.node _]
      change path w 0 0 + path w 0 1 = path (nd _ _) 0 0 + path (nd _ _) 0 1
      unfold path; rw [q2]) (fun k => by
      obtain ⟨w, q1, q2⟩ := (h4 k).1
      rw [q1, ← q2]; rfl)
  obtain ⟨g1, g2⟩ := route_end S G h hb h3
  refine ⟨l, s₀, _, m, F.node_at l, g1, g2, h2, fun k u => by rw [h1]; rfl, hb, h3, fun k => ?_⟩
  obtain ⟨⟨w, q1, q2⟩, q3⟩ := h4 k
  obtain ⟨w', q4, q5⟩ := normal_sign (e := e) q1
  refine ⟨by rw [q3, P2066.kid_child], w', _, q4, by rw [P2066.kid_child]; exact F.node_at _, q5.trans ?_⟩
  unfold P598.signOf; rw [q2]

/-- **Below a caller of the surface.** The node q of the entry i is from some size on the caller d. -/
theorem found_below (S : P1860.Fit x z.1) {i : ℕ} {T : S12.PrimaryInput} {q : List ℕ} {d : S12.Address} (hT : ∀ e, Shows (surfaceInput x z.1) (T (q ++ e)) (P1163.below d e))
    (h : ∀ᶠ j in atTop, ((blockEntry c b (x.primary.finite j z.1) (x.primary.scale j) z.2 i).bind fun D => descendCaller (x.primary.finite j z.1).2.1 D q) = finiteCaller (x.primary.finite j z.1) d)
    (e : List ℕ) : Found x c b z i T (q ++ e) := by
  refine ⟨P1163.below d e, 0, id, fun u => ?_, Function.injective_id, fun j _ _ _ _ => ⟨j, rfl⟩, fun k => ?_⟩
  · obtain ⟨w, q1, q2⟩ := hT e
    rw [q1, zero_add]
    change path w u = _
    unfold path; rw [q2]
  · rw [List.append_assoc]
    have e1 : child (P1163.below d e) (id k) = P1163.below d (e ++ [k]) := (P1771.below_kid d e k).symm
    rw [e1]
    exact ⟨hT _, P2079.entry_limit S h (e ++ [k])⟩

end CriticalFK.P2195
