import CriticalFK.P1047Pair
import CriticalFK.P1047Rim
import CriticalFK.P1104Cuts

/-! P1047, part 7: all welded arcs along one line of the cut tree. -/

set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory IGBlueprint MoT
open MoT.Anc (Weld)
open MoT.S12E1 (PieceOf)
open IGBlueprint.Lib.N5_3Fin (shore)
open scoped ENNReal Classical

namespace CriticalFK.P1047
open S49 ST3 S44 P721

/-- The line of a bead as a configuration. -/
abbrev bw (s : Side) (n : ℕ) (b : Node) : Weld :=
  S41.Cut.weld (b.duo.1, nodeLine s n b.duo.2) (nodeLists s n b)

/-- All cuts are good, and all fields of beads and pieces are good. -/
def TreeGood (x : Duo) : Prop := P1104.CutsGood x ∧ ∀ s σ b, bead s x σ = some b →
  P291.CG {0}ᶜ b.duo.1 ∧ ∀ t k q, (nodeLists s σ.length b t).out k = some q → P291.CG {0}ᶜ q.2

theorem treeGood_ae (c1 : S41.C1) (c2 : S41.C2) : ∀ᵐ x ∂duoLaw, TreeGood x := by
  have hlines := P615.lines_ok (𝒞 := Set.univ)
    (fun _ _ _ _ => Filter.Eventually.of_forall fun _ => mem_univ _) c1 c2
  filter_upwards [P1104.cuts_good_ae c1 c2, hlines, ae_all_iff.2 (P467.root_ok c1)]
    with x hc hx hr
  refine ⟨hc, fun s σ b hb => ?_⟩
  obtain ⟨hN, -⟩ := hx s σ b hb
  have hT : ∀ t, S41.Cut.side 2 t (b.duo.1, nodeLine s σ.length b.duo.2) ∈
      P467.T0 (if σ.length = 0 then t.opp else s.opp) := by
    intro t
    by_cases h0 : σ.length = 0
    · obtain rfl := List.length_eq_zero_iff.1 h0
      simp only [bead, Option.some.injEq] at hb
      subst b
      simpa only [List.length_nil, ite_true, P467.node_zero] using (hr t).side t
    · simpa only [ite_eq_right h0] using hN.side t
  refine ⟨(P467.fit hN.g0).1.cg, fun t k q hq => ?_⟩
  have h1 := hT t
  rw [P291.side_eq (P467.good_Gc hN.gc) (hc s σ b hb).1 t, P467.mem_T0] at h1
  exact (P467.fit (h1.1 k q hq)).1.cg

/-- The node of a listed piece. -/
theorem next_data {x : Duo} (hx : TreeGood x) {s t : Side} {σ : List ℕ} {b : Node}
    (hb : bead s x σ = some b) {k : ℕ} (hk : ((nodeLists s σ.length b t).out k).isSome) :
    ∃ w : Node, w.chart = b.chart ∘ ((nodeLists s σ.length b t).piece k).F ∧
      w.duo.1 = chg 2 hWin (localCoord ((nodeLists s σ.length b t).piece k).F) b.duo.1 ∧
      NodeData x w := by
  obtain ⟨q, hq⟩ := Option.isSome_iff_exists.1 hk
  have hw : b.piece t (if σ.length = 0 then t.opp else s.opp) (nodeLine s σ.length b.duo.2) k =
      some ⟨q.1, (q.2, S41.psiIn ((nodeLists s σ.length b t).piece k) b.duo.2),
        b.chart ∘ ((nodeLists s σ.length b t).piece k).F⟩ := by
    show ((nodeLists s σ.length b t).out k).map _ = _
    rw [hq]; rfl
  have he := P468.cutList_entry (s := t) (x := b.duo) hq
  refine ⟨_, rfl, he.2, (P468.bead_charted s x σ hb).piece hw, ?_, (hx.2 s σ b hb).2 t k q hq⟩
  exact (P468.bead_cont s x σ hb).comp (P468.piece_cont he.1) (P468.piece_closure he.1)

theorem piece_into {c : Curve} {t : Side} {P : Piece} (hP : S13V.PieceOn c t P) :
    MapsTo P.F half P.U := fun _ hz => (hP.2 .left).1.1.1.2.2.1.mapsTo hz

theorem line_atlas {x : Duo} (hx : TreeGood x) {s t : Side} {σ : List ℕ} {b : Node}
    (hb : bead s x σ = some b) {w : ℂ} {hw : w ∈ H} {L : Loop} {v : Node}
    (hv : NodeData x v)
    (hD : ∀ z ∈ points (winOf w v), gl w hw v.chart z ∈ inside L)
    (hout : ∀ v' : Node, NodeData x v' → Disjoint (v'.chart '' half) (v.chart '' half) →
      ∀ z ∈ points (winOf w v'), gl w hw v'.chart z ∈ outside pWin L)
    (hrim : ∀ r : ℝ, gl w hw v.chart r ∈ flat L.trace)
    (hinj : ∀ r r' : ℝ, gl w hw v.chart r = gl w hw v.chart r' → r = r')
    {P : Piece} (hP : PieceOf (bw s σ.length b) t P) {F : SphereMap}
    (hF : v.chart = b.chart ∘ F) (hFP : MapsTo F half P.U) {t' : Side} {τ : ℝ → ℝ}
    (H0 : Along (bw s σ.length b) F v.duo.1 t' τ) :
    ∃ A : ℕ → Set ℂ, (∀ k, WeldArc (chg 2 pWin (rootH w) x.1) L (A k)) ∧
      ∀ r > 0, (bw s σ.length b).c.run (τ r) ∉ shore t.opp →
        gl w hw v.chart ((t'.sign * r : ℝ) : ℂ) ∈ ⋃ k, A k := by
  set y := bw s σ.length b with hy
  obtain ⟨hcut, hweld⟩ := hx.1 s σ b hb
  have hchart := P468.bead_charted s x σ hb
  have hbi := P1104.bead_inj hx.1 s σ hb
  let d := nodeLists s σ.length b
  have hpc : ∀ k, ((d t.opp).out k).isSome → PieceOf y t.opp ((d t.opp).piece k) :=
    fun k hk => P611.piece_of (x := y) hcut hk
  have hne : t ≠ t.opp := by cases t <;> simp [Side.opp]
  have hex : ∀ k, ∃ A : Set ℂ, WeldArc (chg 2 pWin (rootH w) x.1) L A ∧
      (((d t.opp).out k).isSome →
        lineAt w hw b.chart y '' (τ '' Ioi 0 ∩ ((d t.opp).piece k).u t.opp.opp '' Ioi 0) ⊆ A) := by
    intro k
    by_cases hk : ((d t.opp).out k).isSome
    · obtain ⟨v', h1, h2, h3⟩ := next_data hx hb hk
      have hp' := hpc k hk
      have hdis : Disjoint (v'.chart '' half) (v.chart '' half) := by
        rw [disjoint_left]
        rintro _ ⟨z, hz, rfl⟩ ⟨z', hz', he⟩
        rw [h1, hF] at he
        have m1 := piece_into hp' hz
        have m2 := hFP hz'
        have h4 := hbi (subset_closure (S12E2.piece_sub hP m2).1)
          (subset_closure (S12E2.piece_sub hp' m1).1) he
        have h5 := S12E2.comp_eq (S12E2.piece_comp hP) (S12E2.piece_comp hp') m2 (h4 ▸ m1)
        exact hne (P436.side_unique hweld hP hp' h5)
      have H1 := along_piece hweld hp'
      rw [show y.h = b.duo.1 from rfl, ← h2] at H1
      exact ⟨_, weld_pair hv h3 hD (hout v' h3 hdis) (fun a => inside_trace)
        (fun a => outside_trace) hF h1 H0 H1 (fun r _ => hrim _)
        (fun r _ r' _ he => mul_left_cancel₀ (P291.sgn_ne t') (hinj _ _ he)), fun _ => Subset.rfl⟩
    · exact ⟨∅, Or.inl rfl, fun h => absurd h hk⟩
  choose A hA hsub using hex
  refine ⟨A, hA, fun r hr hs => ?_⟩
  have hθ := H0.maps hr
  obtain ⟨q, hq, hq'⟩ := P436.chord_cover hweld (Ioo_subset_Icc_self hθ) hs
  obtain ⟨a, m, hm, hU⟩ := (P436.weld_chain hweld).2.2 d hcut q.U (S12E2.piece_comp hq)
  obtain rfl : a = t.opp := P436.side_unique hweld (P611.piece_of (x := y) hcut hm) hq hU
  have ht := P436.same_times hweld (hpc m hm) hq hU
  refine mem_iUnion.2 ⟨m, hsub m hm ⟨τ r, ⟨⟨r, hr, rfl⟩, ?_⟩, ?_⟩⟩
  · rw [(S12E1.piece_in (hpc m hm)).2.2.2.2.2.2.1, ht.1, ht.2]
    exact hq'
  · rw [hF]; exact (H0.at hr).symm

end CriticalFK.P1047
