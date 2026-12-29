import CriticalFK.P2029Ends
import CriticalFK.P2008
import CriticalFK.P2055
import CriticalFK.P2054
import CriticalFK.P2058Final
import CriticalFK.P2042

/-! P2029, part 6: **`P2043.Both` for surfaces of every kind on any sample space.** `Ready`: what holds for almost every exploration; `Side`: with one similarity. The gaps of P1993 and P2058 are stated for standard sample
spaces with block limits; here their deterministic parts are put together from the law of the exploration alone. -/
set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped ENNReal NNReal Classical
namespace CriticalFK.P2029
open CriticalFK.I01
open K13 (Data Input IsExploration Met)
open P1552 P1553 P1993
open P598 (Inside)

/-- The named steps. -/
structure Steps : Prop where
  base : P2008.Named
  fresh : S44.Q13_fresh
  large : S10.L6_8

namespace Steps
variable (H : Steps)
include H
theorem loops : S02.CLE4SphereLaw := H.base.base.base.sphere
theorem walls : S10.P6_1 := H.base.base.base.walls
theorem cut : P1860.CutInputs := H.base.base.base.cuts.cut
theorem input : FieldInputMeasurable := H.base.base.base.input
theorem curve : S44.Q16_curve := P472.Q16_curve_of (P474.critMap_exists_of H.cut.h53') P460.Q13_trunk_of (P460.Q13_loops_of P201.U6_1a_new) (P460.Q13_meet_of P201.U6_1a_new) H.cut.dense H.cut.clock
  H.base.base.base.cuts.meas H.base.base.base.cuts.law
theorem order : P2161.Steps := P2161.steps_of H.loops H.base.base.loops H.walls (P202.U6_1c_disk_of P201.U6_1a_new) P200.U6_1c_removal_of H.base.base.signs H.base.line H.base.base.branches
  H.cut.h53 H.cut.h57 H.cut.h53' H.cut.mixed H.cut.dense H.cut.clock H.base.base.fork H.base.base.base.cuts.meas H.base.base.base.cuts.law
theorem wall : P1761.WallInputs := ⟨P201.U6_1a_new,H.base.base.signs,H.loops,P202.U6_1c_disk_of P201.U6_1a_new,P200.U6_1c_removal_of,H.walls⟩
theorem maps : P1758.MapInputs := ⟨P463.Q13_chart_of P201.U6_1a_new,H.fresh,P463.Q13_transport_of,P474.critMap_exists_of H.cut.h53',P460.Q13_trunk_of,P460.Q13_loops_of P201.U6_1a_new,H.cut.dense⟩
end Steps

/-- One exploration. -/
structure Ready (w : Full) : Prop where
  typ : P2008.Typical w
  good : ∀ A, Tour w A → Good w A
  finish : ∀ A, Tour w A → Finish w A
  fine : ∀ A, Tour w A → P1991.Fine w A
  tree : P2036.TreeFacts w.1.1
  lines : ∀ n, Met w.2.1 n → P2055.Lines w.2 n
  once : ∀ A, Tour w A → P2058.Once w A
  single : ∀ A, Tour w A → P2058.Single w A
  marks : Function.Injective w.1.1.2.1.1.1.2

/-- One exploration which is to be moved. -/
structure Side (z a : ℂ) (r : Full) : Prop where
  able : P2055.Able z a r.2
  sweeps : P1991.Sweeps z a (r.1.1,r.2)
  walls : ∀ ha : a ≠ 0, S10.SameSystem (P1018.mapSystem (P1991.move z a ha).symm (S10.walls false (P1864.signs (r.1.1,r.2)))) (S10.walls false (P1915.pull z a (P1864.signs (r.1.1,r.2))))

section Law
variable {Ω : Type} [MeasurableSpace Ω] {κ : SurfaceKind} {x : RawSurfaceData Ω} {q : Kernel Input Data}

theorem ready_ae (H : Steps) (hx : IsSurface κ x) (hq : IsExploration q (inputLaw x)) : ∀ᵐ r ∂K13.jointInput x q, Ready r := by
  have := K13.surface_finite hx
  have iq := hq.markov
  have ox := K13.surface_onSphere hx
  have hF := H.input
  have O := H.order
  filter_upwards [P2008.typical_ae H.base hx hq,P2036.marks_every H.cut hF H.base.base.tree H.base.base.fan hx hq,P2037.coverings_every O.base hF hx hq,
    P2038.level_every H.loops H.walls H.base.line P463.Q13_transport_of H.curve H.cut.clock κ Ω x hx q hq,P2005.joint_ae hF hx (P2005.finish_ae O.ends ox hq),
    P2056.fst_ae hF hx hq (P2036.facts_ae H.base.base.tree H.base.base.fan hx),P1992.lower hF hx hq (P2055.lines_ae H.loops H.walls H.base.line H.curve H.cut.clock ox hq),
    P2160.once_every O.once hx hq,P2161.single_every O hx hq,P1991.joint_of hF hx hq (P1860.nice_ae H.cut hq)] with r a1 a2 a3 a4 a5 a6 a7 a8 a9 b1
  exact ⟨a1,fun A hA => ⟨hA,(a2 A hA).births hA,a3 A hA,a4 A hA⟩,a5 r rfl,
    fun A hA => ⟨hA,a1.plain.whole.able.known.shown,(a2 A hA).births hA,a5 r rfl A hA,P1991.contacts_of a1.plain.good1 hA,b1⟩,a6,a7,a8,a9,a1.plain.marks⟩

theorem side_ae (H : Steps) (hx : IsSurface κ x) (hq : IsExploration q (inputLaw x)) (z : ℂ) {a : ℂ} (ha : a ≠ 0) : ∀ᵐ r ∂K13.jointInput x q, Side z a r := by
  have := K13.surface_finite hx
  have iq := hq.markov
  have ox := K13.surface_onSphere hx
  have hF := H.input
  filter_upwards [P1992.lower hF hx hq (P2055.able_ae H.base.base.base.nodes H.loops H.walls H.base.base.signs H.cut H.fresh ox hq z ha),
    P1992.lower hF hx hq (P1991.sweeps_ae H.loops H.walls ox hq z ha),P1992.lower hF hx hq (P1853.field_ae H.loops H.walls (P1915.pull_walls H.wall H.maps z ha) ox hq)] with r a1 a2 a3
  exact ⟨a1,a2,fun _ => a3⟩

end Law

section Pair
variable {t : ℝ} {z a : ℂ} {r r' w : Full} {A A' B : Visits} {U V W P Q : Window}

theorem Ready.tour (R : Ready r) : ∃ B, Tour r B := R.typ.plain.whole.able.known.shown.tour

/-- The moved exploration. -/
theorem moved_ex (ht : 0 < t) (ha : a ≠ 0) (R : Ready r) (S : Side z a r) : ∃ w A, Moved t z a r w ∧ Good w A ∧ Finish w A := by
  obtain ⟨B,hB⟩ := R.tour
  exact ⟨P2055.moved t z ha r,P2055.seen t z ha r.2 B,P2055.moved_of ha S.able,P2055.good_seen ht S.able R.lines R.marks (R.good B hB),P2055.finish_seen S.able R.marks hB (R.finish B hB)⟩

/-- **Everything which is used of the pair w, r'.** -/
theorem both_of (ht : 0 < t) (ha : a ≠ 0) (R : Ready r) (S : Side z a r) (R' : Ready r') (S' : P2056.Second z a (r'.1.1,r'.2)) (hM : Moved t z a r w) (g : Good w A) (f : Finish w A)
    (hA' : Tour r' A') (al : Alike U V W w A r') (hVU : Inside V U) (hWV : Inside W V) (hPW : points P ⊆ points W) (hPQ : Inside P Q) :
    P2043.Both W P Q w A r' A' ∧ P2043.Measured w A := by
  obtain ⟨B,hB⟩ := R.tour
  have gB := R.good B hB
  have fB := R.finish B hB
  have g' := R'.good A' hA'
  have f' := R'.finish A' hA'
  have r1 := R.typ.plain
  have r1' := R'.typ.plain
  have b7 := r1.whole.able.known
  have k' := S'.known
  have hw := S.walls ha
  have o : P1853.Over (w.1.1,w.2) (r'.1.1,r'.2) := ⟨al.signed.symm,al.root.symm⟩
  have e1 : r'.2.1.1.1 = w.2.1.1.1 := al.signed
  have e2 : r'.2.1.1.2.2.1 = w.2.1.1.2.2.1 := al.root
  have c1 : P231.Fair r'.2.1.1.1 := k'.facts.fair
  have c2 : P1896.Rooted r'.2.1.1.1 r'.2.1.1.2.2.1 := P1991.centred_of k'
  have hW : Ways P w A r' A' := P2057.ways hM.sharp hM.sharp.ends r1'.whole.able g f hPW al
  have hH : P2058.Held w A := P2162.held_of ⟨ht,ha,hM,R.fine B hB,gB.level.cont,R.marks,R.tree.labels,g,f,b7.facts.fair,e1 ▸ c1,P1991.centred_of b7,e1 ▸ e2 ▸ c2⟩
  have hPW' : onSphere P ⊆ onSphere W := image_mono hPW
  have hPQ' : onSphere P ⊆ onSphere Q := image_mono (subset_closure.trans hPQ.2)
  have hp := P2163.partners ⟨g,g',al,hW,hH,(R'.fine A' hA').contacts,hM.sharp.charts,k'.shown.charts,hPW'⟩
  have X : P2058.Uses U V W P Q w A r' A' := ⟨g,g',f,al,hW,hH,R'.once A' hA',R'.single A' hA',hp,image_mono (subset_closure.trans hWV.2),hPW',hPQ'⟩
  have met : ∀ n, Visited A n → Met w.2.1 n := by rintro n ⟨b,rfl⟩; exact P1991.tour_met g.tour.1 b
  have sp : ∀ n, Visited A n → P2008.Spots w.2 n := fun n hn => by
    have mn := met n hn
    obtain ⟨k,_,hk,C,e2⟩ := P2008.charts_moved ha r1.whole.able S.sweeps hw S' o hM mn
    exact (P2008.kin_of C (r1.whole.able.node hk) (fun j => hM.sharp.nodes n j mn (hM.sharp.ends n mn j)) ha (fun j => r1.whole.firm k j hk)
      (r1.rimmed.tour.charts.disks k hk) (hM.sharp.disks n mn) e2).spots (R.typ.raw k hk).spots
  have hWU : points W ⊆ points U := (subset_closure.trans hWV.2).trans (subset_closure.trans hVU.2)
  have rd : Readouts W P Q w A r' A' := P2042.readouts (U := U) hWU hPW (subset_closure.trans hPQ.2)
    (fun n hn j => P2042.soft_moved ha r1.whole.able S.sweeps hw r1.whole.firm S' o hM (met n hn) j) (r1'.whole.callers g'.tour) g.level g'.level al.real.symm X.jumps
  have hN : P2043.Near W P Q w A r' A' := ⟨X.arrivals,X.jumps,X.breaks,rd,P2008.rims_pair g g' f f' X.arrivals X.jumps rd hPQ' hPW' sp (R'.typ.typ g'.tour)⟩
  have mw := P2043.measured_moved ha r1 S' o hM g S.sweeps hw
  exact ⟨⟨g,g',f,f',hN,hPQ',hPW',P2043.solo_moved ha r1 gB S' o hM g ht fB,r1'.solo g' f',r1'.unique g'.tour,
    P2043.sized_moved r1' o hM al g g' f f' mw hN hPW' (hPW'.trans (image_mono hWU))⟩,mw⟩

end Pair
end CriticalFK.P2029
#print axioms CriticalFK.P2029.ready_ae
#print axioms CriticalFK.P2029.side_ae
#print axioms CriticalFK.P2029.moved_ex
#print axioms CriticalFK.P2029.both_of
