import CriticalFK.P468TreeRims
import IGBlueprint.Lib.N5_3GeneralPaste
import MoT.S28C1C
import MoT.S16C5B

/-! The closed real base of a pocket and its ordered finite endpoints. -/
set_option autoImplicit false
noncomputable section
open Set Filter Topology IGBlueprint MoT IGBlueprint.Lib
open scoped Classical
namespace CriticalFK.P468
open P25

theorem pocket_shore_closure {c : Curve} {p : Pocket}
    (hc : c.Simple ∧ halfChord c) (hp : p.ofChord c) :
    closure (onSphere p.dom) ∩ closure p.side.physicalRay = closure p.base := by
  apply Subset.antisymm
  · rintro z ⟨hz, hs⟩
    rcases N6_6Region.closed_cases hp hz with hi | hb | ⟨t, ht, rfl⟩
    · exact (S12G.shore_not_half hs (N6_6Region.dom_in hp hi).1).elim
    · exact subset_closure hb
    · have he : t = p.first ∨ t = p.last := by
        by_contra hn
        push Not at hn
        exact disjoint_left.1 (N5_3.gap_side hc hp rfl)
          ⟨lt_of_le_of_ne ht.1 hn.1.symm, lt_of_le_of_ne ht.2 hn.2⟩
          ⟨Icc_subset_Icc hp.1 hp.2.2.1 ht, hs⟩
      rw [S12G.closure_base hp]
      rcases he with rfl | rfl <;> simp
  · exact fun z hz => ⟨closure_minimal (N6_6Region.base_closure hp) isClosed_closure hz,
      closure_mono hp.2.2.2.2.2.1 hz⟩

theorem sign_twice (s : Side) (x : ℝ) : s.sign * (s.sign * x) = x := by
  cases s <;> simp [Side.sign]

theorem pocket_finite_base {c : Curve} {p : Pocket}
    (hc : c.Simple ∧ halfChord c) (hp : p.ofChord c)
    (h0 : 0 < p.first) (h1 : p.last < 1) :
    ∃ X Y : ℝ, 0 < X ∧ X < Y ∧
      c.run p.first = realPt (p.side.sign * X) ∧
      c.run p.last = realPt (p.side.sign * Y) ∧
      p.base = (fun x => realPt (p.side.sign * x)) '' Ioo X Y ∧
      closure p.base = (fun x => realPt (p.side.sign * x)) '' Icc X Y := by
  obtain ⟨x, hx, hfx, hr | ⟨-, y, hxy, hly, hb, hcl⟩⟩ :=
    (S12G.pocket_shape hc hp).interval
  · exact (h1.ne hr.1).elim
  have hx0 : 0 < p.side.sign * x := by
    apply lt_of_le_of_ne hx
    intro he
    have hxz : x = 0 := S12G.side_inj (s := p.side) (by rw [mul_zero, ← he])
    have hf0 : p.first = 0 := hc.1 ⟨hp.1, hp.2.1.le.trans hp.2.2.1⟩
      ⟨le_rfl, zero_le_one⟩ (by
        calc c.run p.first = IGBlueprint.pt 0 := by simpa only [hxz, realPt, Complex.ofReal_zero] using hfx
             _ = c.run 0 := hc.2.1.symm)
    exact h0.ne' hf0
  refine ⟨p.side.sign * x, p.side.sign * y, hx0, hxy, ?_, ?_, ?_, ?_⟩
  · simpa only [sign_twice] using hfx
  · simpa only [sign_twice] using hly
  · rw [hb]
    ext z
    constructor
    · rintro ⟨r, hr, rfl⟩
      exact ⟨p.side.sign * r, hr, by simp only [sign_twice]⟩
    · rintro ⟨r, hr, rfl⟩
      exact ⟨p.side.sign * r, by simpa only [mem_setOf_eq, sign_twice, mem_Ioo] using hr, rfl⟩
  · rw [hcl]
    ext z
    constructor
    · rintro ⟨r, hr, rfl⟩
      exact ⟨p.side.sign * r, hr, by simp only [sign_twice]⟩
    · rintro ⟨r, hr, rfl⟩
      exact ⟨p.side.sign * r, by simpa only [mem_setOf_eq, sign_twice, mem_Icc] using hr, rfl⟩

end CriticalFK.P468

#print axioms CriticalFK.P468.pocket_finite_base
