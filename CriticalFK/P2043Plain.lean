import CriticalFK.P2043Kept
import CriticalFK.P2043Size
import CriticalFK.P2043Parts
import CriticalFK.P2042
import CriticalFK.P1992

/-! P2043, part 10: **what holds for almost every exploration of a surface of every kind** (`plain_ae`), and what follows for its visits: `Solo`, `Measured`, `Unique` (cells are nested as the addresses, so no
two are equal), and that every route begins at the source. -/
set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped ENNReal NNReal Classical
namespace CriticalFK.P2043
open CriticalFK.I01
open P1552 P1553
open P598 (core kid)
open K13 (Data IsExploration)
open P1855 (Nest cell Over)

/-- The named earlier statements which are used. -/
structure Named : Prop where
  base : P2042.Named
  signs : S43.U6_1a_signs
  tree : S48.TreeExists
  fan : S48.FanTheorem
  sphere : S02.T1_1
  loops : S08.P5_9
  fork : S44.Q13_fork
  branches : S07.P5_7a

/-- One exploration without its visits. -/
structure Plain (w : Full) : Prop where
  whole : P2042.Whole w
  good1 : ∀ n, K13.Met w.2.1 n → P1991.Good1 (w.1.1,w.2) n
  rimmed : P1992.Rimmed (w.1.1,w.2)
  marks : ST2.DistinctMarks w.1.1.2.1.1.1.2

/-- **Almost every exploration.** -/
theorem plain_ae (H : Named) {κ : SurfaceKind} {Ω : Type} [MeasurableSpace Ω] {x : RawSurfaceData Ω} (hx : IsSurface κ x) {q : Kernel K13.Input Data}
    (hq : IsExploration q (inputLaw x)) : ∀ᵐ r ∂K13.jointInput x q, Plain r := by
  have := K13.surface_finite hx
  have hc := H.base.cuts.cut
  have h1 := P1992.lower H.base.input hx hq (P1991.good1_ae ⟨hc,H.fork,H.branches,H.base.cuts.meas,H.base.cuts.law,H.base.sphere,H.base.walls⟩ (K13.surface_onSphere hx) hq)
  have h2 := P1992.lower H.base.input hx hq (P1992.sound_ae H.sphere H.base.sphere H.loops H.base.walls H.signs H.tree H.fan hc.h53' (P460.Q13_loops_of P201.U6_1a_new)
    (P460.Q13_meet_of P201.U6_1a_new) hc.dense hc.clock hx hq)
  filter_upwards [P2042.whole_ae H.base hx hq, h1, h2] with r a b c
  exact ⟨a,b,c.1,c.2⟩

section One
variable {w : Full} {V : Visits}

/-- **No two cells are equal.** -/
theorem unique_of (hT : Tour w V) (hN : Nest (w.1.1,w.2) V) : Unique w := by
  have hc : ∀ a, core .marks w.1.1 a = closure (cell (w.1.1,w.2) (V a)) := fun a => (hT.2 a).2.1
  have ovr : ∀ {a b : S12.Address}, Over b a → core .marks w.1.1 a ≠ core .marks w.1.1 b := by
    rintro _ b ⟨j,e,rfl⟩ h
    rw [hc, hc] at h
    have h1 : closure (cell (w.1.1,w.2) (V b)) ⊆ closure (cell (w.1.1,w.2) (V (kid b j))) := by
      rw [← h]; exact closure_minimal (P1855.cell_below hN (P1855.kid_ne b j).1 e) isClosed_closure
    obtain ⟨z,hz⟩ := P1855.cell_ne (r := (w.1.1,w.2)) hT.1 (kid b (j + 1))
    exact disjoint_left.1 ((hN.apart b (j + 1) j (by omega)).closure_right (hN.opens _)) hz (h1 (hN.sub b _ hz))
  have apart : ∀ {a b : S12.Address}, Disjoint (cell (w.1.1,w.2) (V b)) (cell (w.1.1,w.2) (V a)) → core .marks w.1.1 a ≠ core .marks w.1.1 b := fun {a b} hd h => by
    rw [hc, hc] at h
    obtain ⟨z,hz⟩ := P1855.cell_ne (r := (w.1.1,w.2)) hT.1 b
    exact disjoint_left.1 (hd.closure_right (hN.opens _)) hz (h ▸ subset_closure hz)
  have key : ∀ a b, a ≠ [] → a ≠ [0] → core .marks w.1.1 a = core .marks w.1.1 b → a = b := fun a b h0 h1 h => by
    rcases P1855.position hN h0 h1 b with ⟨e,rfl⟩ | k | k
    · cases e with
      | nil => rw [List.append_nil]
      | cons i e => exact absurd h.symm (ovr ⟨i,e,by rw [P1855.kid_of h0]; simp⟩)
    · exact absurd h (ovr k)
    · exact absurd h (apart k)
  intro a b h
  by_cases h0 : a ≠ [] ∧ a ≠ [0]
  · exact key a b h0.1 h0.2 h
  by_cases h1 : b ≠ [] ∧ b ≠ [0]
  · exact (key b a h1.1 h1.2 h.symm).symm
  have ha : a = [] ∨ a = [0] := by tauto
  have hb : b = [] ∨ b = [0] := by tauto
  rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
  · rfl
  · exact absurd h (apart hN.roots.symm)
  · exact absurd h (apart hN.roots)
  · rfl

variable (hw : Plain w)
include hw

theorem Plain.unique (hT : Tour w V) : Unique w := unique_of hT (hw.rimmed.sound.nest V hT.1 fun a => (hT.2 a).2.1)

theorem Plain.solo (h : Good w V) (hF : Finish w V) : Solo w V := solo_of h hF hw.good1 hw.whole.able.ends

theorem Plain.measured (hT : Tour w V) : Measured w V := by
  refine ⟨fun n hn j => ⟨(hw.whole.callers hT n hn j).1,(hw.whole.callers hT n hn j).2.toSoft⟩,?_⟩
  rintro n ⟨a,rfl⟩
  exact hw.rimmed.tour.charts.disks _ (P1991.tour_met hT.1 a)

/-- **Every route begins at the source.** -/
theorem Plain.starts {n : ℕ} (hn : K13.Met w.2.1 n) (j : ℕ) : track w.2 n j 0 = (K13.quantum w.2.1 n).embed (K13.source w.2.1 n) := by
  obtain ⟨H,g,e,E,-⟩ := (hw.good1 n hn).rim.full j
  rw [P1991.br_eq] at e
  unfold P1552.track
  refine congrArg _ ?_
  change (K13.branchOf (w.1.1,w.2).2.1 n j).exploration.geometry.trunk 0 = _
  rw [e]; exact E.env.smp.source
end One

/-- **Two typical explorations with one real field on U.** -/
theorem sized_plain {U W P O : Window} {w w' : Full} {V V' : Visits} (hw : Plain w) (hw' : Plain w') (h : Good w V) (h' : Good w' V') (hF : Finish w V) (hF' : Finish w' V')
    (hN : Near W P O w V w' V') (hPW : onSphere P ⊆ onSphere W) (hPU : onSphere P ⊆ onSphere U) (hL : restrictField U w.2.1.1.2.1 = restrictField U w'.2.1.1.2.1) :
    Sized P O w V w' V' :=
  sized_of h h' hF hF' hN hPW hPU (hw.measured h.tour) (hw'.measured h'.tour) hL fun a b _ _ _ _ _ ht => by
    rw [← hw.starts (P1991.tour_met h.tour.1 a) (V a).goal, ← hw'.starts (P1991.tour_met h'.tour.1 b) (V' b).goal]; exact ht

end CriticalFK.P2043
#print axioms CriticalFK.P2043.plain_ae
#print axioms CriticalFK.P2043.sized_plain
