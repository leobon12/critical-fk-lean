import CriticalFK.P2038Curve
import CriticalFK.P1862Marks
import CriticalFK.P1862Transfer
import CriticalFK.P1901Disk
import CriticalFK.P1860Chain
import CriticalFK.P476Transport
import CriticalFK.P212Marks
import CriticalFK.P158Law
import CriticalFK.S44StatementsField
import CriticalFK.S44StatementsContacts
import CriticalFK.S10StatementsCapture

/-! P2038, part 2: **almost surely every caller which a tree can visit has continuous simple trunks which are its level lines** (`levels_ae`), for every probability
law with `K13.IsExploration` whose marked sphere has the class of the critical one (all kinds of surfaces). -/
noncomputable section
open Set MeasureTheory ProbabilityTheory Filter Topology IGBlueprint
open scoped ENNReal NNReal Classical
namespace CriticalFK.P2038
open K13 (Input Data IsExploration OnSphere)
open S10 (MarkSample heightGap)

/-- The branches of a fresh disk are straight, and the targets lie on the circle. -/
theorem fresh_straight (h4 : S10.P5_7_line) (ht : S44.Q13_transport) (hc : S44.Q16_curve) (hk : S44.Q17_clock) :
    P1862.OnFresh fun m c h => ∀ j, m.2.2 j ∈ closure IGBlueprint.D ∧
      Straight (P1862.br m c h j) (S10.branch dWin c (pt m.2.1) (pt (m.2.2 j)) h) := by
  intro P hF c
  have hP := P1862.ordinary P158.l44 hF
  have hR := P1862.readable P158.l44 hF
  have := hP.1
  have := P212.prob_gff (c * heightGap)
  refine ae_all_iff.2 fun j => ?_
  have a1 := P476.cut_transfer ht hP hR (c * heightGap) j (R := fun p => S07.CornerRegular (S07.branchPath (S07.cutReadout 2 p)))
    fun ρ hρ => (hk ρ hρ).mono fun _ h => h.1
  have a2 := P476.cut_transfer ht hP hR (c * heightGap) j (R := fun p => S07.CompletedSimpleTrunk (S07.cutReadout 2 p))
    fun ρ hρ => (hc ρ hρ).mono fun _ h => h.1
  have a3 : ∀ᵐ w ∂P.prod (gffLaw dWin fun _ => c * heightGap), S10.OrdinaryTargets dWin (pt w.1.2.1) fun n => pt (w.1.2.2 n) :=
    Measure.quasiMeasurePreserving_fst.ae hP.2
  filter_upwards [a1, a2, a3, h4.2 P hP hR c, P212.raw_marks hP c] with w b1 b2 b3 b4 b5
  refine ⟨?_, b1.1, b1.2.1, b2, b4 j, (b5 j).2.2.2⟩
  rw [P212.closure_discT]
  exact mem_closedBall_zero_iff.2 (le_of_eq (P212.ordinary_marks b3 j).2.1)

variable {Λ : Measure Input} [IsProbabilityMeasure Λ] {q : Kernel Input Data}

/-- **Every caller, for every exploration.** -/
theorem levels_ae (hC : S02.CLE4SphereLaw) (h6 : S10.P6_1) (h4 : S10.P5_7_line) (ht : S44.Q13_transport) (hc : S44.Q16_curve) (hk : S44.Q17_clock)
    (hΛ : OnSphere Λ) (hq : IsExploration q Λ) : ∀ᵐ r ∂(Λ ⊗ₘ q), ∀ n, K13.Met r.2.1 n → LevelOn r.2 n := by
  filter_upwards [P1862.transfer P158.l44 (fresh_straight h4 ht hc hk) Λ q inferInstance hΛ hq, P1901.mean_int_ae hC h6 hΛ hq, hq.shown] with r a b s n hn
  obtain ⟨z, hz⟩ := b n hn
  have h := a n hn z hz
  exact levelOn_of (r := r) (s.charts n hn).2.1 (fun j => (h j).1) fun j => (h j).2

/-- The callers of a tour can be visited. -/
theorem tour_met {D : Data} {V : P1552.Visits} (h : K13.IsTour D V) : ∀ a, K13.Met D.1 (V a).caller := by
  refine K13.address_cases _ ?_ ?_ fun a i ih => ?_
  · rw [h.blue.caller]; exact (h.roots true).1
  · rw [h.red.caller]; exact (h.roots false).1
  · obtain ⟨j, -, hj⟩ := h.children a i
    exact (P1860.child_met hj ih).1

/-- From callers to tours: only the exploration is read, not the input. -/
theorem level_of {w : P1552.Full} {V : P1552.Visits} (h : ∀ n, K13.Met w.2.1 n → LevelOn w.2 n) (hV : K13.IsTour w.2 V) : P1552.Level w V := by
  have m : ∀ n, P1552.Visited V n → LevelOn w.2 n := by
    rintro _ ⟨a, rfl⟩; exact h _ (tour_met hV a)
  exact ⟨fun n hn => (m n hn).cont, fun n hn => (m n hn).inj, fun n hn => (m n hn).line⟩

end CriticalFK.P2038
