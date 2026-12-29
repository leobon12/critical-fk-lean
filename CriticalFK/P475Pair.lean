import CriticalFK.P475Area
import CriticalFK.P475Repair
import CriticalFK.P475Const

/-! P475: **two charts of one input have the same laws read off**: the same life time, the same length path (`P475.pathReadout`), and invariant
tests agree on corresponding cut disks and on corresponding remaining disks. -/

set_option autoImplicit false
noncomputable section
open MeasureTheory Set Filter Topology IGBlueprint MoT
open scoped ENNReal NNReal Classical

namespace CriticalFK.P475
open S05
open S04 (diskState DiskAut autMap)
open S07 (freshMarked)
open P231 (mv gm Twin regap)
open P100 (state)

variable {θ : DiskAut} {b u : ℝ} {d d' : S05.D} {J : Fld dWin}

/-- The remaining disk at the clock time `t`. -/
def rem (D : MarkedD) (g : Geometry) (t : ℝ≥0) : MarkedD := state 2 D g (completeAt 2 D g t)

/-- The input is good for the laws: regular cut disks with regular areas, and regular remaining disks at almost every time. -/
structure Gg (b : ℝ) (d : S05.D) (u : ℝ) (J : Fld dWin) : Prop where
  ok : OA d
  frac : u ∈ Ioo (0 : ℝ) 1
  good : Gd b d J u
  kids : ∀ n ch, kid b d J u n = some ch → OA ch.disk
  rest : ∀ᵐ t : ℝ, 0 < t → (t.toNNReal : ℝ≥0∞) < duration 2 (freshMarked d u) (gm b (freshMarked d u) J) →
    OA (rem (freshMarked d u) (gm b (freshMarked d u) J) t.toNNReal).1

/-- What two corresponding remaining disks have in common. -/
structure Rtw (θ : DiskAut) (D D' : MarkedD) (g g' : Geometry) : Prop where
  dur : duration 2 D g = duration 2 D' g'
  rel : ∀ t : ℝ≥0, ∃ ψ : DiskAut, Rel ψ (rem D g t).1 (rem D' g' t).1 ∧ autMap ψ (rem D' g' t).2 = (rem D g t).2 ∧
    ‖(rem D' g' t).1.2‖ = 1 ∧ ‖(rem D' g' t).2‖ = 1 ∧ ‖(rem D g t).1.2‖ = 1
  split : ∀ t : ℝ≥0, OK (rem D g t).1 → OK (rem D' g' t).1 → splitAt 2 D g (completeAt 2 D g t) = splitAt 2 D' g' (completeAt 2 D' g' t)

theorem rem_form (D : MarkedD) (g : Geometry) (t : ℝ≥0) : (rem D g t).1.1 = diskState 2 (rem D g t).1.1.1 := rfl

theorem rest_twin (h : OK d) (h' : OK d') (r : Rel θ d d') (hu : u ∈ Ioo (0 : ℝ) 1) (g1 : Gd b d J u) (g2 : Gd b d' (mv θ J) u)
    (hk : ∀ n ch, kid b d J u n = some ch → OK ch.disk) :
    Rtw θ (freshMarked d u) (freshMarked d' u) (gm b (freshMarked d u) J) (gm b (freshMarked d' u) (mv θ J)) := by
  obtain ⟨c, t⟩ := twin h h' r hu g1 g2 hk
  obtain ⟨f1, p1⟩ := gm_fine h hu g1
  obtain ⟨f2, p2⟩ := gm_fine h' hu g2
  have e1 : ∀ s, completeAt 2 (freshMarked d u) (gm b (freshMarked d u) J) s =
      c * completeAt 2 (freshMarked d' u) (gm b (freshMarked d' u) (mv θ J)) s := fun s => by
    rw [← P231.complete_regap p1, ← P231.complete_regap p2, t.complete]
  refine ⟨?_, fun s => ?_, fun s a1 a2 => ?_⟩
  · rw [← P231.duration_regap p1, ← P231.duration_regap p2, t.duration]
  · obtain ⟨ψ, -, k1, k2, k3, k4, k5, -⟩ := P231.state_twin t.cov t.scl t.fin t.fin' (completeAt 2 (freshMarked d' u) (gm b (freshMarked d' u) (mv θ J)) s)
    rw [← e1] at k1 k2 k3
    exact ⟨ψ, ⟨k1, k2⟩, k3, k4, k5, by rw [show (rem _ _ s).1.2 = _ from k2.symm]; exact P88.autMap_circle ψ k4⟩
  · have := P231.split_twin t.cov t.scl t.fin t.fin' (completeAt 2 (freshMarked d' u) (gm b (freshMarked d' u) (mv θ J)) s) (by
      rw [← e1]; exact intr_state a1.fld a1.form) (intr_state a2.fld a2.form)
    rw [← e1] at this
    exact this

theorem Gg.rtw (h : Gg b d u J) (h' : Gg b d' u (mv θ J)) (r : Rel θ d d') :
    Rtw θ (freshMarked d u) (freshMarked d' u) (gm b (freshMarked d u) J) (gm b (freshMarked d' u) (mv θ J)) :=
  rest_twin h.ok.ok h'.ok.ok r h.frac h.good h'.good fun n ch hc => (h.kids n ch hc).ok

/-- **The same length path.** -/
theorem Gg.path (h : Gg b d u J) (h' : Gg b d' u (mv θ J)) (r : Rel θ d d') :
    pathReadout 2 (freshMarked d u) (gm b (freshMarked d u) J) = pathReadout 2 (freshMarked d' u) (gm b (freshMarked d' u) (mv θ J)) := by
  have t := h.rtw h' r
  refine pathReadout_congr ?_
  filter_upwards [h.rest, h'.rest] with s a1 a2 hs
  unfold rawSplit
  rw [t.dur]
  by_cases hl : (s.toNNReal : ℝ≥0∞) < duration 2 (freshMarked d' u) (gm b (freshMarked d' u) (mv θ J))
  · rw [ite_eq_left hl, ite_eq_left hl]
    exact t.split _ (a1 hs (by rw [t.dur]; exact hl)).ok (a2 hs hl).ok
  · rw [ite_eq_right hl, ite_eq_right hl]

/-- **Invariant tests of the remaining disk agree.** -/
theorem Rtw.test {D D' : MarkedD} {g g' : Geometry} (t : Rtw θ D D' g g') {s : ℝ≥0} (a1 : OA (rem D g s).1) (a2 : OA (rem D' g' s).1)
    {F : MarkedD → ℝ≥0∞} (hF : MarkInvariant 2 F) : F (rem D g s) = F (rem D' g' s) := by
  obtain ⟨ψ, k1, k2, k3, k4, -⟩ := t.rel s
  exact a1.mark a2 k1 k4.le k2 hF

/-- The remaining disks are regular in both charts or in none. -/
theorem Rtw.regular {D D' : MarkedD} {g g' : Geometry} (t : Rtw θ D D' g g') {s : ℝ≥0} (a1 : OA (rem D g s).1) : OA (rem D' g' s).1 := by
  obtain ⟨ψ, k1, k2, k3, k4, -⟩ := t.rel s
  exact a1.move (a1.ok.move (rem_form _ _ _) k1.1 k3) k1

/-! ## The cut disks -/

/-- **Invariant tests of the cut disks agree**, if each jump belongs to one cut only. -/
theorem Gg.payload (h : Gg b d u J) (h' : Gg b d' u (mv θ J)) (r : Rel θ d d') {p : ℝ≥0 × Bool}
    (o : ∀ n n' ch ch', kid b d J u n = some ch → kid b d J u n' = some ch' → ch.time = p.1 → ch.side = p.2 → ch'.time = p.1 → ch'.side = p.2 → n = n')
    {F : S05.D → ℝ≥0∞} (hF : RootInvariant 2 F) :
    jumpPayload (S44.branchInField (freshMarked d u) b J).exploration p F =
      jumpPayload (S44.branchInField (freshMarked d' u) b (mv θ J)).exploration p F := by
  obtain ⟨k1, k2⟩ := partner h.ok.ok h'.ok.ok r h.frac h.good h'.good fun n ch hc => (h.kids n ch hc).ok
  unfold jumpPayload cutAt
  by_cases H : ∃ n c, (S44.branchInField (freshMarked d u) b J).exploration.offspring n = some c ∧ c.time = p.1 ∧ c.side = p.2
  · obtain ⟨n0, c0, a1, a2, a3⟩ := id H
    obtain ⟨n1, c1, b1, K⟩ := k2 n0 c0 a1
    have H' : ∃ n c, (S44.branchInField (freshMarked d' u) b (mv θ J)).exploration.offspring n = some c ∧ c.time = p.1 ∧ c.side = p.2 :=
      ⟨n1, c1, b1, K.time.symm.trans a2, K.side.symm.trans a3⟩
    rw [dite_eq_left H, dite_eq_left H']
    obtain ⟨c2, e1, e2, e3⟩ := Nat.find_spec H
    obtain ⟨c3, f1, f2, f3⟩ := Nat.find_spec H'
    simp only [e1, f1]
    obtain ⟨m, c4, g1, K'⟩ := (k1 _ c3 f1).2
    have em := o _ _ _ _ e1 g1 e2 e3 (K'.time.trans f2) (K'.side.trans f3)
    rw [← em] at g1
    have ec : c2 = c4 := Option.some.inj (e1.symm.trans g1)
    subst ec
    obtain ⟨η, -, rη⟩ := K'.aut
    exact (h.kids _ _ e1).root (h'.kids _ _ f1) rη hF
  · have H' : ¬ ∃ n c, (S44.branchInField (freshMarked d' u) b (mv θ J)).exploration.offspring n = some c ∧ c.time = p.1 ∧ c.side = p.2 := by
      rintro ⟨n, c, a1, a2, a3⟩
      obtain ⟨m, c4, g1, K'⟩ := (k1 _ c a1).2
      exact H ⟨m, c4, g1, K'.time.trans a2, K'.side.trans a3⟩
    rw [dite_eq_right H, dite_eq_right H']

end CriticalFK.P475
