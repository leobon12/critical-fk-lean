import CriticalFK.P766JOutline
import CriticalFK.P155Push

/-! Copy of `P470Contin` for the path `jumpReadout` (P766).
P470: behind the passage the exploration is the exploration of the remaining disk (`Contin`); the passage happens (`Finite1`). -/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint MoT
open scoped ENNReal NNReal BoundedContinuousFunction Classical
namespace CriticalFK.P766.J
open CriticalFK.P470
open S05 S07 S11 S44
open P112 (Marks)
open P100 (state)
open P104 (cn ctest GoodD jInt)
open F04 (positiveQuadrant)

/-- A property of the sample which holds almost surely in terms of the disk and the label. -/
theorem ae_of_inp {z : ℝ × ℝ} (hz : z ∈ positiveQuadrant) {p : MarkedD × Fld dWin → Prop} (h : ∀ᵐ ω ∂Pw (total z), p (inp (ratio z) ω)) : ∀ᵐ w ∂sL z, p w := by
  have s1 : StandardBorelSpace (FiniteMeasure ℂ) := P189.finite_standard
  have s2 : StandardBorelSpace MarkedD := P155.marked_standard
  have s3 : StandardBorelSpace (Fld dWin) := LQGMetric.standardBorelSpace_distOn _
  have s4 : StandardBorelSpace S05.D := inferInstance
  have := K_prob' (add_pos hz.1 hz.2 : 0 < total z)
  rw [← inp_law hz]
  exact ae_map_of (Sep.of _) (measurable_inp _).aemeasurable h

theorem ae_double (H : Hyp) {z : ℝ × ℝ} {a : Bool} {r : ℝ} (h0 : 0 < r) (T : Typ z) (T' : Typ (cutT a r z)) :
    ∀ᵐ ω ∂Pw (total z), ∃ n n₂ ch ch₂ t t₂, Dbl z (cutT a r z) ω n n₂ ch ch₂ t t₂ := by
  refine H.ae_dbl T T' (cutT_total a r z).symm fun h => ?_
  have h1 := congrArg (fun u => sideValue u a) h
  simp only [cutT, mk2_a] at h1
  have := mul_pos h0 (side_pos T.pos a)
  linarith

/-- The notions at the passage are those of the separation. -/
theorem Dbl.at {a : Bool} {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1) {z : ℝ × ℝ} {ω : S05.D × Fld dWin} {n n₂ : ℕ} {ch ch₂ : PinchDisk S05.D} {t t₂ : ℝ≥0}
    (hz : z ∈ positiveQuadrant) (Q : Dbl z (cutT a r z) ω n n₂ ch ch₂ t t₂) :
    hit a r (Ln (inp (ratio z) ω)) = base (inp (ratio z) ω).1 (gE (inp (ratio z) ω)) t ∧ eT a r (inp (ratio z) ω) = base (inp (ratio z) ω).1 (gE (inp (ratio z) ω)) t ∧
      sT a r (inp (ratio z) ω) = t ∧
      cS a r (inp (ratio z) ω) = Fork.disk ω.1.1 ω.1.2 (lab (ratio z) ω.1) (lab (ratio (cutT a r z)) ω.1) ω.2 ch ∧
      cK a r (inp (ratio z) ω) = Fork.fld ω.2 ch := by
  have h1 := hit_eq.2 (Q.sep hr0 hr1 hz rfl).2.hit
  have h2 : eT a r (inp (ratio z) ω) = base (inp (ratio z) ω).1 (gE (inp (ratio z) ω)) t := by unfold eT; rw [h1, ENNReal.toNNReal_coe]
  have h3 : sT a r (inp (ratio z) ω) = t := by unfold sT; rw [h2]; exact Q.pair.start.2
  refine ⟨h1, h2, h3, ?_, ?_⟩
  · unfold cS; rw [h3]; exact Q.pair.fork.state_eq Q.pair.view Q.pair.fin
  · obtain ⟨-, -, -, e, -⟩ := Q.pair.fork.region_eq Q.pair.view
    unfold cK Fork.fld; rw [h3, e]; rfl

theorem finite_of (H : Hyp) (z : ℝ × ℝ) (a : Bool) (r : ℝ) (h0 : 0 < r) (h1 : r < 1) (T : Typ z) (T' : Typ (cutT a r z)) : Finite1 z a r := by
  refine ae_of_inp T.pos ?_
  filter_upwards [ae_double H h0 T T'] with ω ⟨n, n₂, ch, ch₂, t, t₂, Q⟩
  exact ⟨_, (Q.at h0 h1 T.pos).1, Q.pair.start.1, (Q.sep h0 h1 T.pos rfl).2.val⟩

theorem contin_of (H : Hyp) (z : ℝ × ℝ) (a : Bool) (r : ℝ) (h0 : 0 < r) (h1 : r < 1) (T : Typ z) (T' : Typ (cutT a r z)) : Contin z a r := by
  refine ae_of_inp T.pos ?_
  filter_upwards [ae_double H h0 T T'] with ω ⟨n, n₂, ch, ch₂, t, t₂, Q⟩
  obtain ⟨e1, e2, e3, e4, e5⟩ := Q.at h0 h1 T.pos
  have P := Q.pair
  have hm : Marks (Fork.disk ω.1.1 ω.1.2 (lab (ratio z) ω.1) (lab (ratio (cutT a r z)) ω.1) ω.2 ch) := P.child_marks
  obtain ⟨-, -, -, k1, k2⟩ := P.fork.region_eq P.view
  have e6 : vE a r (inp (ratio z) ω) = (len ω.1.1 ω.1.2 (lab (ratio z) ω.1) ω.2).val
      (base ((ω.1.1, ω.1.2), lab (ratio z) ω.1) (geo 0 ω.1.2 (lab (ratio z) ω.1) ω.2) t) := by unfold vE; rw [e2]; rfl
  have hD : DOK (Fork.disk ω.1.1 ω.1.2 (lab (ratio z) ω.1) (lab (ratio (cutT a r z)) ω.1) ω.2 ch) := by
    refine ⟨hm, ?_, ?_, P.good'.cuts n ch P.fork.cut⟩
    · obtain ⟨h2, h3⟩ := target_is P.view.marks P.view.fin t
      show P158.Fine ch.disk.1
      rw [k2, k1]; exact (P158.fine_pulled P.fine h2 h3).1
    · show ch.disk.1 = S04.diskState 2 ch.disk.1.1
      rw [k2]; rfl
  obtain ⟨b, hb, L⟩ := P.fork.linkB P.view P.fin
  have hn := (P.fork.free P.good'.tour).2
  have eg : Fork.geom ω.1.1 ω.1.2 (lab (ratio z) ω.1) (lab (ratio (cutT a r z)) ω.1) ω.2 ch = S44.crit _ := S44.geometry_eq _ _ _ _ hm
  have hT : IsTour (chordField 0 (Fork.disk ω.1.1 ω.1.2 (lab (ratio z) ω.1) (lab (ratio (cutT a r z)) ω.1) ω.2 ch).1.2
      (Fork.disk ω.1.1 ω.1.2 (lab (ratio z) ω.1) (lab (ratio (cutT a r z)) ω.1) ω.2 ch).2 (Fork.fld ω.2 ch))
      (Fork.geom ω.1.1 ω.1.2 (lab (ratio z) ω.1) (lab (ratio (cutT a r z)) ω.1) ω.2 ch) := by rw [eg]; exact Q.fok.tour
  have hR := RawOK.link L hn P.raw hT Q.fok.lps hD.fine
  rw [e4, e5]
  refine ⟨hD, ?_, hR, ?_⟩
  · rw [e6, P.val_split]
    have k3 : ∀ p q : ℝ, q = p + (q - p) := fun p q => by ring
    exact ⟨rfl, k3 _ _⟩
  · rw [e2, e6]
    unfold rd rd0
    refine Prod.ext ?_ (Prod.ext ?_ (Prod.ext ?_ ?_))
    · exact (raw_shift L hn P.raw hR P.good).symm
    · funext q G
      by_cases hq : 0 < q.1
      · simp only [hq, ite_true]
        exact raw_payload L hn P.raw hR hq q.2 G.2
      · simp only [hq, ite_false]
    · funext t' Φ
      exact raw_post L hn P.raw hR P.fork.cont.2.1 t' Φ
    · funext t'
      exact raw_rem L hn P.raw hR P.fork.cont.2.1 t'

end CriticalFK.P766.J
