import CriticalFK.P2182Spots
import CriticalFK.P2182Ready
import CriticalFK.P2153Plan

/-! P2182: `P2153.Gap7`: two good charts whose blocks ask for partner families in W have the same modes and trees of the entries. An entry of a terminal is a caller from the time s on; partners have `SameEnd`. The other entries are the
children cut off in the passages, in the order of their perimeters; partners have paired children, because all of them lie in W. -/
noncomputable section
open Set MeasureTheory Filter Topology IGBlueprint
open scoped ENNReal NNReal Classical
namespace CriticalFK.P2182
open I01 P598 P1548 P1996 P1997 P2153
open P2177 (Site)

variable {Ω : Type} [MeasurableSpace Ω] {y : RawSurfaceData Ω} {b b' : Block Ω}

/-- **The entries of two blocks which ask for partners in W**, at one pair of good samples. -/
theorem entries_same {W : Window} (E : Twin (points W) b b') (hin : Within W b.r b.π) (S : Site y b.ω b.u) (S' : Site y b'.ω b'.u) (e : surfaceInput y b.ω = b.r.1.1) (e' : surfaceInput y b'.ω = b'.r.1.1)
    (hc : ∀ᶠ j in atTop, b.e.1.Realized (y.primary.finite j b.ω) (y.primary.scale j) b.u) (hc' : ∀ᶠ j in atTop, b'.e.1.Realized (y.primary.finite j b'.ω) (y.primary.scale j) b'.u)
    {l l' : ℕ → Spot} (H : Placed y b.e.1 b.e.2 (b.ω,b.u) l) (H' : Placed y b'.e.1 b'.e.2 (b'.ω,b'.u) l') {C : ChartCut b.e.1} {C' : ChartCut b'.e.1} {N N' : ℕ}
    (R : Ready y b.e.1 (b.ω,b.u) C N) (R' : Ready y b'.e.1 (b'.ω,b'.u) C' N') (i : ℕ) :
    normalMode (C.2.1 (some b.e.2) i) = normalMode (C'.2.1 (some b'.e.2) i) ∧
      normalTree (C.2.1 (some b.e.2) i) (C.2.2 (some b.e.2) i) = normalTree (C'.2.1 (some b'.e.2) i) (C'.2.2 (some b'.e.2) i) := by
  obtain ⟨_, h0⟩ := hc.exists
  obtain ⟨_, h0'⟩ := hc'.exists
  obtain ⟨len, pos⟩ := E.terminals h0 h0'
  have T := R.sane.tidy
  have T' := R'.sane.tidy
  cases hi : terminalAt b.e.1 b.e.2 i with
  | some k =>
    have hi' := (pos i).symm.trans hi
    obtain ⟨hk, h1⟩ := stopped_ready R H hi
    obtain ⟨-, h2⟩ := stopped_ready R' H' hi'
    obtain ⟨n, q, g1, g2, g3⟩ := request_of hk
    rw [group_eq E.tidy] at g1
    obtain ⟨n', P, P', g4, g5, g6, g7, -⟩ := E.at_ g1
    have g2 : (mosaicRequests b.h)[n]? = some q := g2
    cases P with
    | rest a c =>
      cases P' with
      | rest a' c' =>
        obtain ⟨-, s, s', q1, q2, q3⟩ := g7
        rw [← e] at g5 q1 q3
        rw [← e'] at g6 q2 q3
        obtain ⟨u1, u2, u3⟩ := rest_spot S hc H E.tidy g1 g5 q1
        obtain ⟨u1', u2', -⟩ := rest_spot S' hc' H' E.tidy' g4 g6 q2
        exact stopped_equal T T' (ends_of R.sane) (ends_of R'.sane) (by rw [u1, u2, u1', u2']; exact q3) u3 h1 h2 (stopped_size R H hi) (stopped_size R' H' hi')
      | _ => exact g7.elim
    | sweep a c d => obtain ⟨_, _, _, f, -⟩ := g5; cases g2.symm.trans f; simp [requestKind] at g3
    | bridge a c => obtain ⟨_, _, f, -⟩ := g5; cases g2.symm.trans f; simp [requestKind] at g3
    | slice a c d f' => obtain ⟨_, _, _, _, f, -⟩ := g5; cases g2.symm.trans f; simp [requestKind] at g3
    | central c d => obtain ⟨_, _, f, -⟩ := g5; cases g2.symm.trans f; simp [requestKind] at g3
  | none =>
    have h1 : (compiledLayout b.e.1 b.e.2).terminals.length ≤ i := List.getElem?_eq_none_iff.1 (Option.map_eq_none_iff.1 hi)
    have s1 := swept_ready R H h1
    have s2 := swept_ready R' H' (len ▸ h1)
    have k1 := swept_size R H h1
    have k2 := swept_size R' H' (len ▸ h1)
    have hk : {k | kindAt b'.e.1 b'.e.2 k = some 1} = {k | kindAt b.e.1 b.e.2 k = some 1} := by ext k; exact iff_of_eq (by rw [mem_ofPred_eq, mem_ofPred_eq, E.kind k])
    rw [hk, ← len] at s2 k2
    refine swept_equal (R := fun _ _ => True) (Paired.iUnion fun k hk => ?_) ?_ s1 s2 k1 k2
    · obtain ⟨n, q, g1, g2, g3⟩ := request_of hk
      rw [group_eq E.tidy] at g1
      obtain ⟨n', P, P', g4, g5, g6, g7, g8⟩ := E.at_ g1
      have g2 : (mosaicRequests b.h)[n]? = some q := g2
      cases P with
      | sweep a c d =>
        cases P' with
        | sweep a' c' d' =>
          obtain ⟨-, -, s, t, s', q1, q2, -, q4, q5, q6⟩ := g7
          have hb : P1996.span b.r.1.1 a s t ⊆ pt '' points W := fun z hz => hin _ g8 ⟨s, t, q1, q2, hz⟩
          rw [← e] at g5 q1 q2 q6 hb
          rw [← e'] at g6 q4 q5 q6
          rw [sweep_spot S hc H E.tidy g1 g5 q1 q2, sweep_spot S' hc' H' E.tidy' g4 g6 q4 q5]
          exact kids_paired q6 hb
        | _ => exact g7.elim
      | rest a c => obtain ⟨_, _, f, -⟩ := g5; cases g2.symm.trans f; simp [requestKind] at g3
      | bridge a c => obtain ⟨_, _, f, -⟩ := g5; cases g2.symm.trans f; simp [requestKind] at g3
      | slice a c d f' => obtain ⟨_, _, _, _, f, -⟩ := g5; cases g2.symm.trans f; simp [requestKind] at g3
      | central c d => obtain ⟨_, _, f, -⟩ := g5; cases g2.symm.trans f; simp [requestKind] at g3
    · intro d h d' h' p p' e1 e2 e3
      obtain ⟨k, -, i, _, _, rfl, -⟩ := mem_iUnion₂.1 h
      obtain ⟨k', -, i', _, _, rfl, -⟩ := mem_iUnion₂.1 h'
      exact T'.apart _ _ _ _ _ _ e1 e2 e3

/-- **The task.** Both hypotheses are named statements. -/
theorem Gap7_of (h1 : CriticalFK.S48.TreeExists) (h3 : CriticalFK.S48.FanTheorem) : CriticalFK.P2153.Gap7 := by
  intro Ω _ _ y hy q _ K U W _ _ _
  refine ⟨{ω | ∀ᵐ u ∂mosaicMarkLaw, Site y ω u ∧ Known y ω u}, univ, ?_, .of_forall fun _ => trivial, ?_⟩
  · filter_upwards [P2177.site_ae h1 h3 hy, known_ae h1 h3 hy] with ω a1 a2 using a1.and a2
  intro ω hω r _ ω' hω' r' _ e e' _
  refine ⟨{u | ¬ (Site y ω u ∧ Known y ω u)}, {u | ¬ (Site y ω' u ∧ Known y ω' u)}, ae_iff.1 hω, ae_iff.1 hω', fun u hu u' hu' => ?_⟩
  obtain ⟨S, G⟩ := not_not.1 hu
  obtain ⟨S', G'⟩ := not_not.1 hu'
  intro c c' J J' π π' A hin A' hπ C C' hC hC'
  obtain ⟨⟨l, H⟩, g⟩ := G c A.1.1.1 A.1.1.2.1
  obtain ⟨⟨l', H'⟩, g'⟩ := G' c' A'.1.1.1 A'.1.1.2.1
  obtain ⟨N, R⟩ := g C hC
  obtain ⟨N', R'⟩ := g' C' hC'
  obtain ⟨_, hb⟩ := A.1.1.2.1
  obtain ⟨_, hb'⟩ := A'.1.1.2.1
  have key := entries_same (b := ⟨ω,r,u,c,J,π⟩) (b' := ⟨ω',r',u',c',J',π'⟩) ⟨A.2.1, A'.2.1, A.2.2.1, A'.2.2.1, hπ⟩ hin S S' e e' (hb.mono fun j hj => hj.2) (hb'.mono fun j hj => hj.2) H H' R R'
  exact Prod.ext (funext fun i => (key i).1) (funext fun i => (key i).2)

end CriticalFK.P2182
#print axioms CriticalFK.P2182.Gap7_of
#check (CriticalFK.P2182.Gap7_of : CriticalFK.S48.TreeExists → CriticalFK.S48.FanTheorem → CriticalFK.P2153.Gap7)
