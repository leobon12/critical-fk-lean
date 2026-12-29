import CriticalFK.P84Region
import CriticalFK.P70

/-! P266: the interfaces are the boundary of the glued retained region; the primal graph is connected. -/
noncomputable section
open Set Topology Filter
open scoped Classical
namespace CriticalFK.P266
open ST1 S03 P84

variable {n : ℕ+}

theorem blue_sat (M : Decorated n) {u : Flag n} {p : ST1.Triangle} {i : Fin 3} (hp : barycentric p i = 0)
    (h : BlueP M u p) : BlueP M (across M.1.val i u) p := by
  fin_cases i
  · change BlueP M (across M.1.val 0 u) p
    unfold BlueP at h ⊢; simp only [occ_across_zero]; exact h
  · have hv : ∀ v : Flag n, BlueP M v p ↔ p.val.2 < 1/3 := by
      intro v; change p.val.1 = 0 at hp; unfold BlueP; split_ifs <;> simp [hp]
    exact (hv _).mpr ((hv _).mp h)
  · exact h

theorem red_sat (M : Decorated n) {u : Flag n} {p : ST1.Triangle} {i : Fin 3} (hp : barycentric p i = 0)
    (h : RedP M u p) : RedP M (across M.1.val i u) p := by
  fin_cases i
  · change RedP M (across M.1.val 0 u) p
    unfold RedP at h ⊢; simp only [occ_across_zero]; exact h
  · have hv : ∀ v : Flag n, RedP M v p ↔ 1/3 < p.val.2 := by
      intro v; change p.val.1 = 0 at hp; unfold RedP; split_ifs <;> simp [hp]
    exact (hv _).mpr ((hv _).mp h)
  · exact h

theorem retained_iff (M : Decorated n) (u : Flag n) (p : ST1.Triangle) :
    p ∈ retainedInFlag M.2 u ↔ ¬ RedP M u p := by
  have h2 : 0 ≤ p.val.1 := p.2.1
  unfold RedP
  change (2 / 3 ≤ 1 - p.val.1 - p.val.2 ∨ (Occ M u ∧ p.val.2 ≤ 1 / 3)) ↔ _
  by_cases h : Occ M u
  · rw [ite_eq_left h, not_lt]
    constructor
    · rintro (h1 | h1); · linarith
      exact h1.2
    · exact fun h1 => Or.inr ⟨h, h1⟩
  · rw [ite_eq_right h, not_lt]
    constructor
    · rintro (h1 | h1); · linarith
      exact (h h1.1).elim
    · exact fun h1 => Or.inl (by linarith)

/-- Move towards the third corner of a flag. -/
def push (p : ST1.Triangle) (e : unitInterval) : ST1.Triangle :=
  ⟨((1 - e.val) * p.val.1, (1 - e.val) * p.val.2 + e.val), by
    obtain ⟨h1, h2, h3⟩ := p.2
    have he := e.2.1; have he' := e.2.2
    have g1 : 0 ≤ (1 - e.val) * p.val.1 := mul_nonneg (by linarith) h1
    have g2 : 0 ≤ (1 - e.val) * p.val.2 := mul_nonneg (by linarith) h2
    have g3 : 0 ≤ (1 - e.val) * (1 - (p.val.1 + p.val.2)) := mul_nonneg (by linarith) (by linarith)
    exact ⟨g1, by change 0 ≤ (1 - e.val) * p.val.2 + e.val; linarith,
      by change (1 - e.val) * p.val.1 + ((1 - e.val) * p.val.2 + e.val) ≤ 1; nlinarith⟩⟩

theorem push_continuous (p : ST1.Triangle) : Continuous (push p) := by unfold push; fun_prop

theorem push_red (M : Decorated n) (u : Flag n) (s e : unitInterval) (he : 0 < e.val) :
    RedP M u (push (segmentPoint M.2 u s) e) := by
  obtain ⟨h1, h2⟩ := segment_line M u s
  have he' := e.2.2
  unfold RedP
  by_cases h : Occ M u
  · rw [ite_eq_left h]
    change 1 / 3 < (1 - e.val) * (segmentPoint M.2 u s).val.2 + e.val
    rw [h1 h]; linarith
  · rw [ite_eq_right h]
    change 1 / 3 < (1 - e.val) * (segmentPoint M.2 u s).val.1 +
      ((1 - e.val) * (segmentPoint M.2 u s).val.2 + e.val)
    have := h2 h
    nlinarith

theorem traces_boundary (M : Decorated n) :
    (⋃ c : Interface M.1.val M.2, interfaceTrace M.1.val M.2 c) = interfaceBoundary M.1.val M.2 := by
  obtain ⟨R, hR, hR'⟩ := region_exists M (fun x => BlueP M x.1 x.2) (fun u p i hp h => blue_sat M hp h)
    (fun u => blueP_open M u)
  obtain ⟨T, hT, hT'⟩ := region_exists M (fun x => RedP M x.1 x.2) (fun u p i hp h => red_sat M hp h)
    (fun u => redP_open M u)
  have hbr : ∀ u p, BlueP M u p → ¬ RedP M u p := by
    intro u p h h'
    unfold BlueP at h; unfold RedP at h'
    split_ifs at h h' <;> linarith
  have hK : retained M.1.val M.2 = Tᶜ := by
    ext x; constructor
    · intro hx
      obtain ⟨u, p, hp, rfl⟩ := mem_iUnion.mp hx
      exact fun h => (retained_iff M u p).mp hp ((hT' u p).mp h)
    · refine Quotient.inductionOn x ?_
      rintro ⟨u, p⟩ hx
      exact mem_iUnion.mpr ⟨u, p, (retained_iff M u p).mpr fun h => hx ((hT' u p).mpr h), rfl⟩
  have hRK : R ⊆ interior (retained M.1.val M.2) := by
    apply interior_maximal _ hR
    rw [hK]
    intro x
    refine Quotient.inductionOn x ?_
    rintro ⟨u, p⟩ hx h
    exact hbr u p ((hR' u p).mp hx) ((hT' u p).mp h)
  unfold interfaceBoundary
  rw [frontier, (show IsClosed (retained M.1.val M.2) by rw [hK]; exact hT.isClosed_compl).closure_eq]
  ext x; constructor
  · intro hx
    obtain ⟨c, u, hu, s, rfl⟩ := mem_iUnion.mp hx
    have hn : segmentPoint M.2 u s ∉ {p | RedP M u p} := by
      intro h
      obtain ⟨h1, h2⟩ := segment_line M u s
      change RedP M u _ at h
      unfold RedP at h; split_ifs at h with ho
      · exact absurd (h1 ho) h.ne'
      · exact absurd (h2 ho) h.ne'
    refine ⟨by rw [hK]; exact fun h => hn ((hT' _ _).mp h), ?_⟩
    rw [hK, interior_compl, mem_compl_iff, not_not]
    have hc : Continuous fun e => flagInclusion M.1.val u (push (segmentPoint M.2 u s) e) :=
      continuous_quotient_mk'.comp (continuous_const.prodMk (push_continuous _))
    have h0 : push (segmentPoint M.2 u s) 0 = segmentPoint M.2 u s := by
      apply Subtype.ext; unfold push; simp
    have ht := hc.tendsto 0
    simp only [h0] at ht
    have : (𝓝[≠] (0 : unitInterval)).NeBot := inferInstance
    refine mem_closure_of_tendsto (ht.mono_left (nhdsWithin_le_nhds (s := {0}ᶜ))) ?_
    filter_upwards [self_mem_nhdsWithin] with e he
    exact (hT' _ _).mpr (push_red M u s e (lt_of_le_of_ne e.2.1 fun h => he (Subtype.ext h.symm)))
  · refine Quotient.inductionOn x ?_
    rintro ⟨u, p⟩ ⟨h1, h2⟩
    have g1 : ¬ BlueP M u p := fun h => h2 (hRK ((hR' u p).mpr h))
    have g2 : ¬ RedP M u p := fun h => by rw [hK] at h1; exact h1 ((hT' u p).mpr h)
    obtain ⟨s, rfl⟩ := on_segment M u p g1 g2
    exact mem_iUnion.mpr ⟨_, u, rfl, s, rfl⟩

theorem primal_connected (M : PlanarMap n) : (primalGraph M.val).Connected := by
  have step : ∀ d e : Dart n, (primalGraph M.val).Reachable ((vertexGraph M.val).connectedComponentMk d)
      ((vertexGraph M.val).connectedComponentMk e) := by
    intro d e
    have h := P70.reachable_invariant (clusterGraph M.val Finset.univ)
      (fun a => (primalGraph M.val).Reachable ((vertexGraph M.val).connectedComponentMk d)
        ((vertexGraph M.val).connectedComponentMk a)) ?_ (M.2.1 d e)
    · exact h.mp (SimpleGraph.Reachable.refl _)
    · have vs : ∀ a, (vertexGraph M.val).connectedComponentMk (M.val a) =
          (vertexGraph M.val).connectedComponentMk a := fun a => by
        first | exact P70.vertex_step M.val a | exact (P70.vertex_step M.val a).symm
      have es : ∀ a, (primalGraph M.val).Reachable ((vertexGraph M.val).connectedComponentMk a)
          ((vertexGraph M.val).connectedComponentMk (edgeFlip n a)) := by
        intro a
        by_cases h : (vertexGraph M.val).connectedComponentMk a =
            (vertexGraph M.val).connectedComponentMk (edgeFlip n a)
        · rw [h]
        · exact SimpleGraph.Adj.reachable ⟨h, Or.inl ⟨a, rfl, rfl⟩⟩
      rintro a a' ⟨-, (rfl | ⟨-, rfl⟩) | (rfl | ⟨-, rfl⟩)⟩
      · simp only [vs]
      · exact propext ⟨fun h => h.trans (es a), fun h => h.trans (es a).symm⟩
      · simp only [vs]
      · exact propext ⟨fun h => h.trans (es a').symm, fun h => h.trans (es a')⟩
  have : Nonempty (Vertex M.val) := ⟨(vertexGraph M.val).connectedComponentMk (root n)⟩
  refine ⟨fun u v => ?_⟩
  induction u using SimpleGraph.ConnectedComponent.ind with
  | _ d => induction v using SimpleGraph.ConnectedComponent.ind with
    | _ e => exact step d e

#print axioms traces_boundary
#print axioms primal_connected
end CriticalFK.P266
