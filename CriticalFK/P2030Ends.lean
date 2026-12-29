import CriticalFK.P2030Family
import CriticalFK.P2029

/-! P2030: **`EndsSupply`** from named steps (`EndsSupply_of`). As in `P2029.Gap4_named`: a number m above k, above the blue root caller and above all callers which cross from V out of O; if the balls miss the rims of
the callers below m, then `P2029.ends_of` gives the shared ends. -/
set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology
open IGBlueprint hiding Wall Frame
open scoped ENNReal NNReal Classical
namespace CriticalFK.P2030
open CriticalFK.I01
open S11 (CrossingCaller InternalCaller)
open P1868 (Full)
open P1602 (shellShift shellSphere)
open P1899 (ExploredAlike size ratio disk Off)
open P701 (affineSphere)
open P1998 (seen MovedEnds)
open K13 (Met caller Data)
open P598 (Inside)
open P1895 (Scales)
open P2029 (Gap All Clear)

theorem ends_mono {z a : ℂ} {V O : Window} {n m : ℕ} (h : n ≤ m) {D D' : Data} (H : MovedEnds z a V O m D D') : MovedEnds z a V O n D D' :=
  ⟨H.field,H.root,H.spot,fun k hk k' h1 h2 => ⟨(H.first k (hk.trans_le h) k' h1 h2).1,fun i hi => (H.first k (hk.trans_le h) k' h1 h2).2 i (hi.trans_le h)⟩,H.inner,H.crossing⟩

/-- The number m: above the callers and cells which come near V and leave O, and above the blue root caller. -/
def High (c : S15.GridCode) (V : Window) (d : ℝ) (m : ℕ) (r : Full) : Prop := P2056.Below (seen (shellShift c) (size c) V) d m r ∧ K13.rootCaller r.2.1 true < m

section Pair
variable {ε : Finset ℕ → Option IGBlueprint.Lib.N21_2Fin.CodeIx → ℕ → ℝ} {c : S15.GridCode} {i m : ℕ} {S : Finset ℂ} {ρ : ℝ} {r r' : Full}

theorem moved_of (hε : Scales ε) {V O : Window} {d : ℝ} (g : Gap c V O d) (hO : Inside O (disk 4)) (hA : All ε c r) (hA' : All ε c r') (hS : Off S ρ) (N : High c V d m r)
    (hr : ∀ k < m, Met r.2.1 k → Clear c S ρ k r) (E : ExploredAlike c i S ρ r r') : MovedEnds (shellShift c) (size c) V O m r.2 r'.2 := by
  have rp := hA.ready.typ.plain
  have rp' := hA'.ready.typ.plain
  have kn := rp.whole.able.known
  obtain ⟨B,hB⟩ := hA.ready.tour
  obtain ⟨B',hB'⟩ := hA'.ready.tour
  refine P2029.ends_of hε hA.fit hA'.fit rp.rimmed.sound rp'.rimmed.sound kn hA'.second (hB.1.roots true) (hB'.1.roots true) hO.1 ?_ hr N.2 (fun k hk hc => ?_) E
  · refine disjoint_left.2 ?_
    rintro _ ⟨v,hv,rfl⟩ ⟨u,hu,e⟩
    obtain rfl : u = v := OnePoint.coe_injective e
    obtain ⟨s,hs,hu⟩ := mem_iUnion₂.1 hu
    exact disjoint_left.1 (hS.2 s hs) hu (hO.2 (subset_closure hv))
  · obtain ⟨-,⟨v,h1,h2⟩,h3⟩ := hc
    have n1 : (closure (S11.callerRegion (K13.alone r.2.1) 0 k) ∩ onSphere (seen (shellShift c) (size c) V)).Nonempty :=
      ⟨pt v,subset_closure ((P1864.mem_region (kn.shown.charts k hk)).2 h1),⟨v,h2,rfl⟩⟩
    have n2 : ¬closure (S11.callerRegion (K13.alone r.2.1) 0 k) ⊆ onSphere (seen (shellShift c) (size c) O) := fun h4 => h3 (P2056.internal_of (kn.shown.charts k hk) h4)
    obtain ⟨-,e,he,hgap⟩ := g
    obtain ⟨p,hp,hp'⟩ := not_subset.1 n2
    exact N.1.1 k (P2056.caller_test he hk n1 hp fun u hu => hgap u hu p hp')
end Pair

theorem ends_supply (H : P2029.Steps) : EndsSupply := by
  intro Ω₀ _ x hx q hq ht c i hc hl S ρ hS h0 O V hO hV k
  obtain ⟨ε,hε,hf⟩ := P1895.fine_ae H.wall H.maps
  obtain ⟨d,e1⟩ := P2029.gap_ex c hV
  have ha : size c ≠ 0 := P1897.rad_ne c
  have aa := P2029.all_ae H hf hx hq ht c
  have nm : ∀ m n, NullMeasurableSet ({r : Full | High c V d m r} ∩ ⋂ j, {r : Full | j < m → Met r.2.1 j → Clear c S (ρ n) j r}) (K13.jointInput x q) := fun m n =>
    ((P2056.below_null H.input H.loops H.walls hx hq _ d m).inter (P2029.root_null H hx hq m)).inter (.iInter fun j => by
      by_cases hj : j < m
      · simpa only [hj, true_imp_iff] using P2029.clear_null H.input H.loops H.walls hx hq c S (ρ n) j
      · simp only [hj, false_imp_iff]; exact nullMeasurableSet_univ)
  choose C C1 C2 C3 using fun m n => (nm m n).exists_measurable_subset_ae_eq
  obtain ⟨K,mK,K1,K2⟩ := K13.borel_inside (μ := fun _ => K13.jointInput x q) (P := All ε c) fun _ => aa
  refine ⟨fun n => K ∩ ⋃ m, C (k + m) n,{r' | All ε c r'},fun n => mK.inter (.iUnion fun m => C2 _ n),?_,aa,?_⟩
  · filter_upwards [K2 0,ae_all_iff.2 fun m => ae_all_iff.2 fun n => (C3 m n).mem_iff,
      P2029.clear_ev H.loops H.walls H.base.base.signs H.cut.h53' H.cut.dense H.fresh H.input hx hq c S h0] with r hr hC hcl
    have h := K1 r hr
    obtain ⟨n1,a1⟩ := P2056.below_some (P1990.inside_seen ha hV).1 e1.1 h.ready.typ.plain.whole.able.known h.large h.ready.tree
    let m := n1 + K13.rootCaller r.2.1 true + 1
    have hm : High c V d (k + m) r := ⟨⟨fun j hj => (a1.1 j hj).trans_le (by omega),fun b hb => (a1.2 b hb).trans_le (by omega)⟩,by omega⟩
    have h4 : ∀ᶠ n in atTop, ∀ j ∈ Finset.range (k + m), Met r.2.1 j → Clear c S (ρ n) j r := (eventually_all_finset _).2 fun j _ => by
      by_cases hj : Met r.2.1 j
      · exact (hcl j hj).mono fun n hn _ => hn
      · exact .of_forall fun n h => absurd h hj
    filter_upwards [h4] with n h6
    exact ⟨hr,mem_iUnion.2 ⟨m,(hC _ n).2 ⟨hm,mem_iInter.2 fun j hj => h6 j (Finset.mem_range.2 hj)⟩⟩⟩
  · rintro n r ⟨hr,hr2⟩ r' k1 E
    obtain ⟨m,h1⟩ := mem_iUnion.1 hr2
    obtain ⟨h3,h4⟩ := C1 _ n h1
    exact ends_mono (Nat.le_add_right k m) (moved_of hε e1 hO (K1 r hr) k1 (hS n) h3 (fun j hj => mem_iInter.1 h4 j hj) E)

/-- **The shared ends**, from named steps. -/
theorem EndsSupply_of (hT : CriticalFK.S02.T1_1) (hC : CriticalFK.S02.CLE4SphereLaw) (h9 : CriticalFK.S08.P5_9) (h61 : CriticalFK.S10.P6_1) (h68 : CriticalFK.S10.L6_8) (hl : CriticalFK.S10.P5_7_line)
    (hsg : CriticalFK.S43.U6_1a_signs) (h1 : CriticalFK.S48.TreeExists) (h3 : CriticalFK.S48.FanTheorem) (h53 : CriticalFK.S07.P5_3) (ha : CriticalFK.S07.P5_7a) (h57 : CriticalFK.S07.P5_7_repaired)
    (h53' : CriticalFK.S44.P5_3) (hm : CriticalFK.S44.P5_3_mixed) (hd : CriticalFK.S44.Q13_dense) (hk : CriticalFK.S44.Q17_clock) (hf : CriticalFK.S44.Q13_fork) (hw : CriticalFK.S44.Q17_law)
    (hJ : CriticalFK.S44.R_jumpNodes) (m2 : CriticalFK.S44.Q13_fresh) (hr : CriticalFK.S44.CriticalReadout_measurable) : EndsSupply :=
  ends_supply ⟨⟨⟨⟨⟨⟨h53,h53',h57,hm,hd,hk⟩,hr,hw⟩,hJ,hC,h61⟩,hsg,h1,h3,hT,h9,hf,ha⟩,hl⟩,m2,h68⟩

end CriticalFK.P2030
#print axioms CriticalFK.P2030.EndsSupply_of
