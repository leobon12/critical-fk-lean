import CriticalFK.P84Labels
import CriticalFK.P495CutArea

/-! P495: the side classification retains the actual dart identification of the cut. -/
noncomputable section
open Set Topology
open scoped Classical
namespace CriticalFK.P495
open Equiv ST1 S03 P84 P84.RingData

/-- The ring and the two fillings, for the specified dart map. -/
theorem dart_sides {n : ℕ+} {N : Decorated n} (hSF : SideFacts N)
    {t : Flag n} {k l : ℕ} (hkl : 0 < k + l) {w : RingWord k l} {D : Disk k} {E : Disk l}
    (g : TutteSide N ≃ RingDart D E)
    (hg : Iso (tutteFlip N) (tutteNext N) (linkSide N) (ringFlip D E) (ringNext w D E)
      (ringCrossed D E) g)
    (i₀ : Fin (k + l)) (h0 : g (.inl t) = .inr (i₀, true)) (hb : t.2 = false) :
    (∀ u, comp N u = comp N t ↔ ∃ y, g (.inl u) = .inr y) ∧
      Sides N (comp N t)
        (fun u => ∃ x, g (.inl u) = .inl x ∧ x.isLeft = true)
        (fun u => ∃ x, g (.inl u) = .inl x ∧ x.isLeft = false)
        (fun u => ∃ x, g (.inr (triangleOf N u)) = .inl x ∧ x.isLeft = true) := by
  obtain ⟨G, ga, gp, gw, gs, gb, gf, gn⟩ := glue_exists hkl w D E
  obtain ⟨al, ph, c, hal, hph, hc, hS⟩ := glue_sphere hkl w D E
  have hcol : Col G.gFlip G.gNext (ringCrossed D E) c := by
    have h1 := (hS (.inr (⟨0, hkl⟩, true)) trivial (hc _ _)).col
    rwa [show (al : RingDart D E → RingDart D E) = G.gFlip from
      funext fun y => (hal y).trans (gf y).symm,
      show (ph : RingDart D E → RingDart D E) = G.gNext from
      funext fun y => (hph y).trans (gn y).symm] at h1
  have hgG : Iso (tutteFlip N) (tutteNext N) (linkSide N) G.gFlip G.gNext (ringCrossed D E) g :=
    ⟨fun y => (hg.flip y).trans (gf _).symm, fun y => (hg.face y).trans (gn _).symm, hg.cross⟩
  have hcolor : ∀ y, P70.sideColor N y = (t.2 ^^ c (g y)) := by
    refine congrFun (col_unique hSF.conn (side_col N) ((hcol.pull hgG).xor t.2)
      (x := .inl t) ?_)
    change (!t.2) = (t.2 ^^ c (g (.inl t)))
    rw [h0, hc]; cases t.2 <;> rfl
  have hbx : ∀ i, ¬ ringCrossed D E (.inl (G.base i)) := fun i => base_uncrossed (gb i)
  have hcb : ∀ i, c (.inl (G.base i)) = w.val i := by
    intro i
    have h1 := hcol.1 (.inr (i, !G.w i))
    rw [G.gNext_diff] at h1
    rw [← h1, ← gw]
    cases G.w i <;> exact hc _ _
  have hcr : ∀ u, ringCrossed D E (g (.inl u)) := fun u => (hg.cross _).mp ⟨u, rfl⟩
  have hncr : ∀ q, ¬ ringCrossed D E (g (.inr q)) := fun q h => by
    obtain ⟨u, hu⟩ := (hg.cross _).mpr h; cases hu
  have hpl : ∀ x, (G.p x).isLeft = x.isLeft := by rw [gp]; rintro (x | x) <;> rfl
  have hal' : ∀ x, (G.a x).isLeft = x.isLeft := by rw [ga]; rintro (x | x) <;> rfl
  have hout : ∀ u x, g (.inl u) = .inl x →
      (∃ x', g (.inl (seam N u)) = .inl x' ∧ x'.isLeft = x.isLeft) ∧
      ∃ x', g (.inr (triangleOf N u)) = .inl x' ∧ x'.isLeft = x.isLeft := by
    intro u x hx
    have h1 : ∀ i, G.base i ≠ x := by
      rintro i rfl; exact hbx i (hx ▸ hcr u)
    have e1 : g (tutteNext N (.inl u)) = .inl (G.p x) := by
      rw [hgG.face, hx, G.gNext_out x h1]
    have e2 : g (tutteNext N (tutteNext N (.inl u))) = .inl (G.p (G.p x)) := by
      rw [hgG.face, e1, G.gNext_out _ (G.p_out x h1)]
    rcases next_cases N u with ⟨h2, h3⟩ | ⟨h2, h3⟩
    · rw [h2] at e1 e2; rw [h3] at e2
      exact ⟨⟨_, e1, hpl _⟩, _, e2, by rw [hpl, hpl]⟩
    · rw [h2] at e1 e2; rw [h3] at e2
      exact ⟨⟨_, e2, by rw [hpl, hpl]⟩, _, e1, hpl _⟩
  have hin : ∀ u i b, g (.inl u) = .inr (i, b) →
      (∃ b', g (.inl (seam N u)) = .inr (i, b')) ∧ g (.inr (triangleOf N u)) = .inl (G.base i) := by
    intro u i b hx
    have e1 : g (tutteNext N (.inl u)) = G.gNext (.inr (i, b)) := by rw [hgG.face, hx]
    have e2 : g (tutteNext N (tutteNext N (.inl u))) = G.gNext (G.gNext (.inr (i, b))) := by
      rw [hgG.face, e1]
    have hb : b = G.w i ∨ b = !G.w i := by cases b <;> cases G.w i <;> simp
    rcases next_cases N u with ⟨h2, h3⟩ | ⟨h2, h3⟩ <;> rw [h2] at e1 e2 <;> rw [h3] at e2 <;>
      rcases hb with rfl | rfl
    · rw [G.gNext_same] at e1 e2; rw [G.gNext_diff] at e2; exact ⟨⟨_, e1⟩, e2⟩
    · rw [G.gNext_diff] at e1; exact (hbx i (e1 ▸ hcr _)).elim
    · rw [G.gNext_same] at e1; exact (hncr _ (by rw [e1]; trivial)).elim
    · rw [G.gNext_diff] at e1 e2; rw [G.gNext_base] at e2; exact ⟨⟨_, e2⟩, e1⟩
  let ring : Flag n → Prop := fun u => ∃ y, g (.inl u) = .inr y
  have r1 : ∀ u, ring u → ring (across N.1.val 1 u) := by
    rintro u ⟨⟨i, b⟩, hy⟩
    have h1 := hgG.flip (.inl u)
    rw [hy] at h1
    change g (.inl (across N.1.val 1 u)) = _ at h1
    cases b
    · exact ⟨_, h1⟩
    · exact ⟨_, h1⟩
  have rS : ∀ u, ring u → ring (seam N u) := by
    rintro u ⟨⟨i, b⟩, hy⟩
    obtain ⟨⟨b', h1⟩, -⟩ := hin u i b hy
    exact ⟨_, h1⟩
  have hring : ∀ u, comp N u = comp N t ↔ ring u := by
    intro u
    constructor
    · intro hu
      have h1 := P70.reachable_invariant (interfaceGraph N.1.val N.2) ring (fun a b hab => ?_)
        (SimpleGraph.ConnectedComponent.exact hu)
      · rw [h1]; exact ⟨_, h0⟩
      · have h2 : ∀ a, ring (across N.1.val 1 a) = ring a := fun a => propext
          ⟨fun h => by have := r1 _ h; rwa [P70.across_involutive] at this, r1 a⟩
        have h3 : ∀ a, ring (seam N a) = ring a := fun a => propext
          ⟨fun h => by have := rS _ h; rwa [P70.seam_involutive] at this, rS a⟩
        rcases hab.2 with (h | h) | (h | h)
        · rw [← h, h2]
        · rw [← h]; exact (h3 a).symm
        · rw [← h, h2]
        · rw [← h]; exact h3 b
    · have hstep : ∀ i u, g (.inl u) = .inr (i, true) → comp N u = comp N t →
          ∀ b u', g (.inl u') = .inr (G.s i, b) → comp N u' = comp N t := by
        intro i u hu hc1 b u' hu'
        have e1 : g (.inl (across N.1.val 1 u)) = .inr (G.s i, false) := by
          have h1 := hgG.flip (.inl u)
          rw [hu] at h1; exact h1
        have e2 : comp N (across N.1.val 1 u) = comp N t := by
          rw [← hc1]
          exact SimpleGraph.ConnectedComponent.sound
            (SimpleGraph.Adj.reachable ⟨P70.across_ne _ _ _, Or.inr (Or.inl rfl)⟩)
        cases b
        · rwa [Sum.inl.inj (g.injective (hu'.trans e1.symm))]
        · obtain ⟨⟨b', e3⟩, -⟩ := hin _ _ _ e1
          have hb' : b' = true := by
            by_contra hb
            rw [Bool.not_eq_true] at hb
            rw [hb, ← e1] at e3
            exact P70.seam_ne N _ (Sum.inl.inj (g.injective e3))
          rw [hb', ← hu'] at e3
          rw [← Sum.inl.inj (g.injective e3)]
          exact (P70.seam_component N _).trans e2
      have hall : ∀ i u, g (.inl u) = .inr (i, true) → comp N u = comp N t := by
        intro i
        refine G.ind_fwd (Q := fun i => ∀ u, g (.inl u) = .inr (i, true) → comp N u = comp N t)
          (j := i₀) (fun i hi u hu => ?_) (fun u hu => ?_) i
        · obtain ⟨v, hv⟩ := (hg.cross (g.symm (.inr (i, true)))).mpr (by rw [Equiv.apply_symm_apply]; trivial)
          have hv' : g (.inl v) = .inr (i, true) := by rw [← hv, Equiv.apply_symm_apply]
          exact hstep i v hv' (hi v hv') true u hu
        · rw [Sum.inl.inj (g.injective (hu.trans h0.symm))]
      rintro ⟨⟨i, b⟩, hy⟩
      obtain ⟨j, rfl⟩ := G.s.surjective i
      obtain ⟨v, hv⟩ := (hg.cross (g.symm (.inr (j, true)))).mpr (by rw [Equiv.apply_symm_apply]; trivial)
      have hv' : g (.inl v) = .inr (j, true) := by rw [← hv, Equiv.apply_symm_apply]
      exact hstep j v hv' (hall j v hv') b u hy
  let P : Bool → Flag n → Prop := fun σ u => ∃ x, g (.inl u) = .inl x ∧ x.isLeft = σ
  let bl : Flag n → Prop := fun u => ∃ x, g (.inr (triangleOf N u)) = .inl x ∧ x.isLeft = true
  have hP1 : ∀ σ u, P σ u → P σ (across N.1.val 1 u) := by
    rintro σ u ⟨x, hx, hs⟩
    have h1 := hgG.flip (.inl u)
    rw [hx] at h1
    exact ⟨_, h1, (hal' x).trans hs⟩
  have hPS : ∀ σ u, P σ u → P σ (seam N u) := by
    rintro σ u ⟨x, hx, hs⟩
    obtain ⟨⟨x', h1, h2⟩, -⟩ := hout u x hx
    exact ⟨x', h1, h2.trans hs⟩
  have hPr : ∀ σ u, P σ u → ¬ ring u := by
    rintro σ u ⟨x, hx, -⟩ ⟨y, hy⟩; rw [hx] at hy; cases hy
  have hbo : ∀ u, bl u → bl (P70.otherSeam N u) := by
    rintro u ⟨x, hx, hs⟩
    have h1 := hgG.flip (.inr (triangleOf N u))
    rw [hx, P70.tutteFlip_triangleOf] at h1
    exact ⟨_, h1, (hal' x).trans hs⟩
  have hPb : ∀ σ u, P σ u → (bl u ↔ σ = true) := by
    rintro σ u ⟨x, hx, hs⟩
    obtain ⟨-, x', h1, h2⟩ := hout u x hx
    constructor
    · rintro ⟨x'', h3, h4⟩
      rw [h1] at h3
      rw [← hs, ← h2, Sum.inl.inj h3, h4]
    · intro h; exact ⟨x', h1, by rw [h2, hs, h]⟩
  have hrb : ∀ u, ring u → ((bl u ↔ c (g (.inr (triangleOf N u))) = true)) := by
    rintro u ⟨⟨i, b⟩, hy⟩
    obtain ⟨-, h1⟩ := hin u i b hy
    rw [h1, hcb, ← base_left (gb i)]
    constructor
    · rintro ⟨x, h2, h3⟩; rw [h1] at h2; rwa [Sum.inl.inj h2]
    · intro h2; exact ⟨_, h1, h2⟩
  have hocc : ∀ u, decide (Occ N u) = (t.2 ^^ c (g (.inr (triangleOf N u)))) :=
    fun u => (base_color N u).symm.trans (hcolor _)
  have hcov : ∀ u, P true u ∨ P false u ∨ ring u := by
    intro u
    rcases hy : g (.inl u) with x | y
    · cases hs : x.isLeft
      · exact Or.inr (Or.inl ⟨x, hy, hs⟩)
      · exact Or.inl ⟨x, hy, hs⟩
    · exact Or.inr (Or.inr ⟨y, hy⟩)
  have hdis : ∀ u, P true u → ¬ P false u := by
    rintro u ⟨x, h1, h2⟩ ⟨x', h3, h4⟩
    rw [h1] at h3; rw [Sum.inl.inj h3, h4] at h2; cases h2
  have hbo' : ∀ u, bl (P70.otherSeam N u) ↔ bl u := fun u =>
    ⟨fun h => by have := hbo _ h; rwa [P70.otherSeam_involutive] at this, hbo u⟩
  refine ⟨hring, ?_⟩
  refine ⟨fun u => by rw [hring]; exact hcov u, hdis, fun u h h' => hPr _ u h ((hring u).mp h'),
    fun u h h' => hPr _ u h ((hring u).mp h'), hP1 _, hP1 _, hPS _, hPS _, hbo',
    fun u h => (hPb _ u h).mpr rfl, fun u h h' => by simpa using (hPb _ u h).mp h', fun u h => ?_⟩
  change bl u ↔ Occ N u
  rw [hrb u ((hring u).mp h)]
  have := hocc u
  rw [hb, Bool.false_xor] at this
  rw [← this, decide_eq_true_iff]

#print axioms dart_sides
end CriticalFK.P495
