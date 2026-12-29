import CriticalFK.P475Pair

/-! P475: **good inputs**: regular cut disks and remaining disks, cuts matched with the jumps, regular length path. This does not depend on the
chart, and two charts of a good input give the same life time, length path and invariant payloads. -/

set_option autoImplicit false
noncomputable section
open MeasureTheory Set Filter Topology IGBlueprint MoT
open scoped ENNReal NNReal Classical

namespace CriticalFK.P475
open S05
open S04 (diskState DiskAut autMap)
open S07 (freshMarked branchPath MatchedJumps CornerRegular IsJump toBool)
open P231 (mv gm Twin regap)
open P88 (autI)

variable {θ : DiskAut} {b u : ℝ} {d d' : S05.D} {J : Fld dWin}

/-- **The new text of `S05.lengthReadout` at charge 2**. -/
def LengthReadoutTwo : Prop := ∀ (d : MarkedD) (g : Geometry), S05.lengthReadout 2 d g = P475.pathReadout 2 d g

/-- The branch of an input. -/
abbrev br (b : ℝ) (d : S05.D) (u : ℝ) (J : Fld dWin) : S07.CriticalBranch := S44.branchInField (freshMarked d u) b J

theorem br_eq (b : ℝ) (d : S05.D) (u : ℝ) (J : Fld dWin) :
    (br b d u J).exploration = pinchRun 2 (freshMarked d u) (gm b (freshMarked d u) J) := rfl

/-- Regions with corresponding charts. -/
theorem chart_region {F F1 F2 : ℂ → ℂ} {U1 U2 : Set ℂ} (h1 : P112.Cht U1 F1) (h2 : P112.Cht U2 F2) (s1 : U1 ⊆ IGBlueprint.D) (s2 : U2 ⊆ IGBlueprint.D)
    {η1 η2 : DiskAut} (q1 : ∀ z : ℂ, ‖z‖ ≤ 1 → F (autMap η1 z) = autMap θ (F1 z)) (q2 : ∀ z : ℂ, ‖z‖ ≤ 1 → F (autMap η2 z) = autMap θ (F2 z)) : U1 ⊆ U2 := by
  intro w hw
  obtain ⟨z, hz, rfl⟩ := h1.bij.surjOn hw
  have n1 : ‖z‖ < 1 := mem_ball_zero_iff.1 hz
  have a1 : autMap η1 z ∈ IGBlueprint.D := P100.aut_ball _ (P100.mem_D.2 n1)
  have a2 : autMap (autI η2) (autMap η1 z) ∈ IGBlueprint.D := P100.aut_ball _ a1
  have n2 := P100.mem_D.1 a2
  have e := q2 _ n2.le
  rw [P100.aut_right η2 (P100.mem_D.1 a1).le, q1 z n1.le] at e
  have hm : F2 (autMap (autI η2) (autMap η1 z)) ∈ U2 := h2.bij.mapsTo (mem_ball_zero_iff.2 n2)
  rw [P100.aut_inj θ (P100.mem_D.1 (s1 hw)).le (P100.mem_D.1 (s2 hm)).le e]
  exact hm

/-- A child determines its partner. -/
theorem kin_inj (h' : OK d') (hu : u ∈ Ioo (0 : ℝ) 1) (g2 : Gd b d' (mv θ J) u) {ch : PinchDisk S05.D} {n1 n2 : ℕ} {c1 c2 : PinchDisk S05.D}
    (e1 : kid b d' (mv θ J) u n1 = some c1) (e2 : kid b d' (mv θ J) u n2 = some c2) (k1 : Kin θ ch c1) (k2 : Kin θ ch c2) : n1 = n2 := by
  have m := ok_marks h' hu
  obtain ⟨f, -⟩ := gm_fine h' hu g2
  obtain ⟨x1, a1, rfl⟩ := kid_raw e1
  obtain ⟨x2, a2, rfl⟩ := kid_raw e2
  obtain ⟨b1, -, d1⟩ := P100.raw_iff.1 a1
  obtain ⟨b2, -, d2⟩ := P100.raw_iff.1 a2
  obtain ⟨η1, q1, -⟩ := k1.aut
  obtain ⟨η2, q2, -⟩ := k2.aut
  refine P100.raw_index a1 a2 ?_
  subst d1 d2
  exact (chart_region (b1.chart m f.fair) (b2.chart m f.fair) b1.sub b2.sub q1 q2).antisymm
    (chart_region (b2.chart m f.fair) (b1.chart m f.fair) b2.sub b1.sub q2 q1)

/-- **Good inputs.** -/
structure Gp (b : ℝ) (d : S05.D) (u : ℝ) (J : Fld dWin) : Prop where
  gg : Gg b d u J
  mat : MatchedJumps (br b d u J)
  cor : CornerRegular (branchPath (br b d u J))

theorem Gg.move (h : Gg b d u J) (h' : OK d') (g2 : Gd b d' (mv θ J) u) (r : Rel θ d d') : Gg b d' u (mv θ J) := by
  have hk : ∀ n ch, kid b d J u n = some ch → OK ch.disk := fun n ch hc => (h.kids n ch hc).ok
  have t := rest_twin h.ok.ok h' r h.frac h.good g2 hk
  refine ⟨h.ok.move h' r, h.frac, g2, fun n ch hc => ?_, ?_⟩
  · obtain ⟨o, m, c, hc', K⟩ := (partner h.ok.ok h' r h.frac h.good g2 hk).1 n ch hc
    obtain ⟨η, -, rη⟩ := K.aut
    exact (h.kids m c hc').move o rη
  · filter_upwards [h.rest] with s a hs hl
    exact t.regular (a hs (by rw [t.dur]; exact hl))

/-- The same life time and length path. -/
theorem Gg.same_path (hL : LengthReadoutTwo) (h : Gg b d u J) (h' : Gg b d' u (mv θ J)) (r : Rel θ d d') :
    (br b d u J).exploration.lifetime = (br b d' u (mv θ J)).exploration.lifetime ∧
      (br b d u J).exploration.lengths = (br b d' u (mv θ J)).exploration.lengths := by
  refine ⟨(h.rtw h' r).dur, ?_⟩
  show lengthReadout 2 _ _ = lengthReadout 2 _ _
  rw [hL, hL]
  exact h.path h' r

theorem same_branch {b1 b2 : S07.CriticalBranch} (h1 : b1.exploration.lifetime = b2.exploration.lifetime)
    (h2 : b1.exploration.lengths = b2.exploration.lengths) : branchPath b1 = branchPath b2 := Prod.ext h1 h2

/-- **Good inputs in all charts.** -/
theorem Gp.move (hL : LengthReadoutTwo) (h : Gp b d u J) (h' : OK d') (g2 : Gd b d' (mv θ J) u) (r : Rel θ d d') : Gp b d' u (mv θ J) := by
  have G := h.gg.move h' g2 r
  obtain ⟨e1, e2⟩ := h.gg.same_path hL G r
  have e := same_branch e1 e2
  obtain ⟨k1, k2⟩ := partner h.gg.ok.ok h' r h.gg.frac h.gg.good g2 fun n ch hc => (h.gg.kids n ch hc).ok
  refine ⟨G, ⟨fun n c hc => ?_, fun j hj => ?_⟩, by rw [← e]; exact h.cor⟩
  · obtain ⟨-, m, c0, hc0, K⟩ := k1 n c hc
    obtain ⟨a, a1, a2, a3, a4⟩ := h.mat.1 m c0 hc0
    rw [← e, ← K.time, ← K.side, ← K.perimeter, ← K.positive]
    exact ⟨a, a1, a2, a3, a4⟩
  · rw [← e] at hj
    obtain ⟨m, ⟨c0, hc0, t0, s0⟩, hun⟩ := h.mat.2 j hj
    obtain ⟨n, c, hc, K⟩ := k2 m c0 hc0
    refine ⟨n, ⟨c, hc, K.time.symm.trans t0, K.side.symm.trans s0⟩, ?_⟩
    rintro n1 ⟨c1, hc1, t1, s1⟩
    obtain ⟨-, m1, c2, hc2, K1⟩ := k1 n1 c1 hc1
    have em := hun m1 ⟨c2, hc2, K1.time.trans t1, K1.side.trans s1⟩
    subst em
    have ec : c2 = c0 := Option.some.inj (hc2.symm.trans hc0)
    subst ec
    exact kin_inj h' h.gg.frac g2 hc1 hc K1 K

/-- The cuts of a good input at one time and side. -/
theorem Gp.one (h : Gp b d u J) (p : ℝ≥0 × Bool) (n n' : ℕ) (ch ch' : PinchDisk S05.D) (h1 : kid b d J u n = some ch) (h2 : kid b d J u n' = some ch')
    (t1 : ch.time = p.1) (s1 : ch.side = p.2) (t2 : ch'.time = p.1) (s2 : ch'.side = p.2) : n = n' := by
  obtain ⟨a, a1, a2, -⟩ := h.mat.1 n ch h1
  obtain ⟨m, -, hun⟩ := h.mat.2 _ a2
  exact (hun n ⟨ch, h1, rfl, a1.symm⟩).trans (hun n' ⟨ch', h2, t2.trans t1.symm, by rw [s2, ← s1]; exact a1.symm⟩).symm

/-- **Invariant payloads agree.** -/
theorem Gp.payload (h : Gp b d u J) (h' : Gp b d' u (mv θ J)) (r : Rel θ d d') (p : ℝ≥0 × Bool) {F : S05.D → ℝ≥0∞} (hF : RootInvariant 2 F) :
    jumpPayload (br b d u J).exploration p F = jumpPayload (br b d' u (mv θ J)).exploration p F :=
  h.gg.payload h'.gg r (h.one p) hF

/-- **Invariant tests of the remaining disk agree** where it is regular. -/
theorem Gg.post (h : Gg b d u J) (h' : Gg b d' u (mv θ J)) (r : Rel θ d d') {t : ℝ≥0} {F : MarkedD → ℝ≥0∞} (hF : MarkInvariant 2 F)
    (a1 : (t : ℝ≥0∞) < (br b d u J).exploration.lifetime → OA (rem (freshMarked d u) (gm b (freshMarked d u) J) t).1)
    (a2 : (t : ℝ≥0∞) < (br b d' u (mv θ J)).exploration.lifetime → OA (rem (freshMarked d' u) (gm b (freshMarked d' u) (mv θ J)) t).1) :
    postValue (br b d u J).exploration t F = postValue (br b d' u (mv θ J)).exploration t F := by
  have k := h.rtw h' r
  have e : (br b d u J).exploration.lifetime = (br b d' u (mv θ J)).exploration.lifetime := k.dur
  by_cases hl : (t : ℝ≥0∞) < (br b d u J).exploration.lifetime
  · have E : ∀ {d0 : S05.D} {J0 : Fld dWin}, (t : ℝ≥0∞) < (br b d0 u J0).exploration.lifetime →
        postValue (br b d0 u J0).exploration t F = F (rem (freshMarked d0 u) (gm b (freshMarked d0 u) J0) t) := by
      intro d0 J0 h0
      have : (br b d0 u J0).exploration.remaining t = some (stateAt 2 (freshMarked d0 u) (gm b (freshMarked d0 u) J0)
        (completeAt 2 (freshMarked d0 u) (gm b (freshMarked d0 u) J0) t)) := ite_eq_left h0
      unfold postValue; rw [this]; rfl
    rw [E hl, E (by rw [← e]; exact hl)]
    exact k.test (a1 hl) (a2 (by rw [← e]; exact hl)) hF
  · have E : ∀ {d0 : S05.D} {J0 : Fld dWin}, ¬ (t : ℝ≥0∞) < (br b d0 u J0).exploration.lifetime → postValue (br b d0 u J0).exploration t F = 0 := by
      intro d0 J0 h0
      have : (br b d0 u J0).exploration.remaining t = none := ite_eq_right h0
      unfold postValue; rw [this]
    rw [E hl, E (by rw [← e]; exact hl)]

end CriticalFK.P475
