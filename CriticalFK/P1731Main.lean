import CriticalFK.P1702Plan
import CriticalFK.P1731Ring
import CriticalFK.P873Node

/-! P1731: `P1702.Gap4` (`P1702.ChildLength`): both perimeters of the loop around the disk at a positive address below a root, in the unit of
perimeter, tend to the length of the limit cell. -/
noncomputable section
open Set MeasureTheory Filter Topology
open scoped Classical
namespace CriticalFK.P1731
open I01 S48 P1702

/-- Address of a child on one side. -/
theorem side_child (s : Bool) (b : List ℕ) (i : ℕ) : sideAddress s (b ++ [i]) = P873.child (sideAddress s b) i := by
  cases s <;> cases b <;> simp [sideAddress, P873.child]

theorem side_of (s : Bool) (a : List ℕ) : P661.sideOf (sideAddress s a) = (s, a) := by cases s <;> cases a <;> rfl

/-- At one finite map: the two perimeters of the loop around a positive disk are the length of the disk and a number close to it. -/
theorem around_near {z : PalmSample} {s : Bool} {b : List ℕ} {i : ℕ} {c} (hc : finiteCaller z (sideAddress s (b ++ [i])) = some c)
    (hpos : c.positive = true) (hp : 0 < c.disk.filling.1) {E : ℝ}
    (hE : ∀ e ∈ requestTrace z (sideAddress s b), ∀ side runs, e.step = .face side runs → |(runs.length : ℝ) - runs.sum| < E) :
    |(S03.bluePerimeter (ST1.representative z.2.1.1.1) (around z (sideAddress s (b ++ [i]))) : ℝ) - c.disk.filling.1| < E ∧
    |(S03.redPerimeter (ST1.representative z.2.1.1.1) (around z (sideAddress s (b ++ [i]))) : ℝ) - c.disk.filling.1| < E := by
  have har : around z (sideAddress s (b ++ [i])) = (ST1.interfaceGraph (ST1.representative z.2.1.1.1).1.val
      (ST1.representative z.2.1.1.1).2).connectedComponentMk c.disk.outerFlag := by unfold around; rw [hc]
  have hc' := hc
  rw [side_child, P873.finiteCaller_child] at hc'
  obtain ⟨p, hq, hk⟩ := Option.bind_eq_some_iff.mp hc'
  obtain ⟨e, he, side, runs, hs, hd⟩ := positive_child (List.mem_of_getElem? hk) hpos
  rw [← P1480.trace_eq hq] at he
  obtain ⟨y, h1, h2⟩ := event_state hq he
  have h3 := hE e he side runs hs
  have hE0 : 0 < E := (abs_nonneg _).trans_lt h3
  have hsum : runs.sum = c.disk.filling.1 := by rw [hd]; exact (P1172.event_face h1 hs).2.1
  rw [hsum] at h3
  have h4 := face_perimeters h2 h1 hs (hd ▸ hp)
  rw [har]
  dsimp only at h4
  rw [← hd] at h4
  rcases h4 with ⟨h5, h6⟩ | ⟨h5, h6⟩
  · rw [h5, h6, sub_self, abs_zero]; exact ⟨h3, hE0⟩
  · rw [h5, h6, sub_self, abs_zero]; exact ⟨hE0, h3⟩

theorem close_limit {P N K : ℕ → ℝ} {l : ℝ} (hP : ∀ j, 0 < P j) (hN : Tendsto (fun j => N j / P j) atTop (𝓝 l))
    (h : ∀ ε > 0, ∀ᶠ j in atTop, |K j - N j| < ε * P j) : Tendsto (fun j => K j / P j) atTop (𝓝 l) := by
  have h1 : Tendsto (fun j => K j / P j - N j / P j) atTop (𝓝 0) := by
    refine Metric.tendsto_nhds.2 fun ε hε => (h ε hε).mono fun j hj => ?_
    rw [Real.dist_eq, sub_zero, ← sub_div, abs_div, abs_of_pos (hP j), div_lt_iff₀ (hP j)]
    exact hj
  simpa using h1.add hN

/-- **`P1702.Gap4`**, without hypotheses. -/
theorem Gap4_of : CriticalFK.P1702.Gap4 := by
  intro Ω Z Y _ _ _ T Φ x q e y h s a ha hpos
  obtain ⟨b, i, rfl⟩ : ∃ b i, a = b ++ [i] := ⟨_, _, (List.dropLast_append_getLast ha).symm⟩
  have hP := h.seen.1
  have hl := h.len (sideAddress s (b ++ [i]))
  rw [side_of] at hl
  have h0 : 0 < (q y).2.1 * Φ.size ((q y).2.2 s) (b ++ [i]) :=
    mul_pos h.seen.2.2.1 (P660.size_pos (h.tame.typ.pair s).2.1 _ [])
  obtain ⟨-, -, -, hb, -⟩ := P1179.one_mesh_iff.1 h.mesh
  have key : ∀ ε > 0, ∀ᶠ j in atTop,
      |(S03.bluePerimeter (ST1.representative (x.primary.finite j y).2.1.1.1) (around (x.primary.finite j y) (sideAddress s (b ++ [i]))) : ℝ) -
        P594.diskPerimeter (sideAddress s (b ++ [i])) (x.primary.finite j y)| < ε * x.primary.scale j ∧
      |(S03.redPerimeter (ST1.representative (x.primary.finite j y).2.1.1.1) (around (x.primary.finite j y) (sideAddress s (b ++ [i]))) : ℝ) -
        P594.diskPerimeter (sideAddress s (b ++ [i])) (x.primary.finite j y)| < ε * x.primary.scale j := by
    intro ε hε
    filter_upwards [h.near (sideAddress s (b ++ [i])) one_pos, hl.eventually (lt_mem_nhds h0), hb (sideAddress s b) ε hε]
      with j ⟨c, hc, h1⟩ h2 h3
    have hpc : c.positive = true := by
      have := h1.2.2.2.2.1
      rw [side_of] at this
      exact this.trans hpos
    have hd : P594.diskPerimeter (sideAddress s (b ++ [i])) (x.primary.finite j y) = c.disk.filling.1 := by simp [P594.diskPerimeter, hc]
    rw [hd] at h2 ⊢
    have hp : 0 < c.disk.filling.1 := by
      rw [lt_div_iff₀ (hP j), zero_mul] at h2; exact_mod_cast h2
    exact around_near hc hpc hp h3
  exact ⟨close_limit hP hl fun ε hε => (key ε hε).mono fun j hj => hj.1, close_limit hP hl fun ε hε => (key ε hε).mono fun j hj => hj.2⟩

end CriticalFK.P1731
#print axioms CriticalFK.P1731.Gap4_of
