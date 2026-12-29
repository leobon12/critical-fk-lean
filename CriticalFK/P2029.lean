import CriticalFK.P2029Tree
import CriticalFK.P2029Rims
import CriticalFK.P2029Both
import CriticalFK.P1815
import CriticalFK.P2028Final

/-! P2029: **`P1899.Gap4`** from named steps (`Gap4_of`); `Gap4_named` takes it from `P1899.Gap3`, which is `P2028.Gap3_of`. m: a number above all callers and addresses which come near the disk of radius 3 (or the windows between 7/2 and 4) and leave them. B n: the rims of the
callers below m miss the images of the balls, and `P1899.Gap3` holds for n and m. Then `P1899.ExploredAlike` gives `P1998.MovedEnds` (`ends_of`), so `P1993.Alike` (`P2056.alike_of`), so `P2043.Both` (`both_of`); the addresses above are
`Seen` by `P1899.FirstAlike`; `same_nodes` goes down the tree. -/
set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology
open IGBlueprint hiding Wall Frame
open scoped ENNReal NNReal Classical
namespace CriticalFK.P2029
open CriticalFK.I01
open S11 (CrossingCaller InternalCaller)
open P1868 (Full)
open P1602 (shellShift shellSphere)
open P1899 (ExploredAlike FirstAlike InnerAlike SameCell size ratio balls disk Off noArea)
open P701 (affineSphere)
open P1998 (seen)
open P1991 (Known)
open P1552 (Tour Visits Good)
open P1553 (Finish)
open P1993 (Moved)
open K13 (Met caller Data Input IsExploration)
open P598 (Inside core kid nodeAt below')
open P1895 (Scales)
open P1897 (Fit)
open IGBlueprint.Lib.N21_2Fin (CodeIx)

/-! ### Windows -/

theorem disk_lt {R R' : ℝ} (h : R < R') : Inside (disk R) (disk R') :=
  ⟨(isCompact_closedBall _ _).of_isClosed_subset isClosed_closure (P2027.closure_disk R),(P2027.closure_disk R).trans (Metric.closedBall_subset_ball h)⟩

/-- Cells of numbers ≥ m which meet Y are small. -/
def Low (Y : Window) (δ : ℝ) (m : ℕ) (r : Full) : Prop := ∀ b, P2056.CellTest Y δ b r.1.1 → Encodable.encode b < m

/-- The number d is a lower bound for the distance from W to the outside of V, both seen from the shell. -/
def Gap (c : S15.GridCode) (W V : Window) (d : ℝ) : Prop := 0 < d ∧ ∃ e, d < e ∧ ∀ p ∈ onSphere (seen (shellShift c) (size c) W), ∀ q ∉ onSphere (seen (shellShift c) (size c) V), e ≤ dist p q

theorem gap_ex (c : S15.GridCode) {W V : Window} (h : Inside W V) : ∃ d, Gap c W V d := by
  obtain ⟨δ,h1,h2⟩ := P2056.gap_of (P1990.inside_seen (z := shellShift c) (P1897.rad_ne c) h)
  exact ⟨δ/2,by linarith,δ,by linarith,h2⟩

/-- **The number m of an exploration.** -/
structure Num (c : S15.GridCode) (d₁ d₂ d₃ : ℝ) (m : ℕ) (r : Full) : Prop where
  near : P2056.Below (seen (shellShift c) (size c) (disk (7/2))) d₁ m r
  mid : P2056.Below (seen (shellShift c) (size c) (disk (31/8))) d₂ m r
  root : K13.rootCaller r.2.1 true < m
  cells : Low (seen (shellShift c) (size c) (disk 3)) d₃ m r
  first : Encodable.encode ([] : S12.Address) < m
  second : Encodable.encode ([0] : S12.Address) < m

section Words
variable {ε : Finset ℕ → Option CodeIx → ℕ → ℝ} {c : S15.GridCode} {i m : ℕ} {S : Finset ℂ} {ρ : ℝ} {r r' w : Full} {A A' : Visits}

/-- One exploration, all that is used. -/
structure All (ε : Finset ℕ → Option CodeIx → ℕ → ℝ) (c : S15.GridCode) (r : Full) : Prop where
  ready : Ready r
  side : Side (shellShift c) (size c) r
  second : P2056.Second (shellShift c) (size c) (r.1.1,r.2)
  own : P2056.Own r.2.1.1.1
  fit : Fit ε (K13.frameOf r)
  large : P1896.Good r.2.1.1.1

theorem core_below (w : Full) (b : S12.Address) : ∀ d, core .marks w.1.1 (below' d b) ⊆ core .marks w.1.1 d := by
  induction b with
  | nil => intro d; rw [P1553.below_nil]
  | cons j e ih => intro d; rw [P1553.below_cons]; exact (ih _).trans (P2043.core_kid w d j)

/-- **The first addresses are seen.** -/
theorem seen_of (hA : All ε c r) (M : Moved (ratio i) (shellShift c) (size c) r w) (F : FirstAlike c i m r.1.1 r'.1.1) {d : S12.Address} (hd : Encodable.encode d < m) : Seen w r' d := by
  have ha : size c ≠ 0 := P1897.rad_ne c
  have inj : Function.Injective (shellSphere c) := P1990.aff_injective ha
  have cell : ∀ {b}, SameCell c r.1.1 r'.1.1 b → core .marks w.1.1 b = core .marks r'.1.1 b := fun {b} h => by
    rw [P2043.core_moved ha hA.ready.marks M b, show core .marks r.1.1 b = _ from h]; exact preimage_image_eq _ inj
  obtain ⟨f1,f2,f3⟩ := F d hd
  refine ⟨cell f1,fun p q hp hq => ?_,fun j => ⟨cell (f3 j).1,fun p q hp hq => ?_⟩⟩
  · rw [P2043.node_moved M d] at hp
    rw [hq] at f2
    cases e : nodeAt r.1.1 d with
    | none => rw [e] at hp; cases hp
    | some p₀ =>
      rw [e] at f2 hp
      have h1 : noArea q = noArea (convertNode (ratio i) p₀) := Option.some.inj f2
      obtain rfl : convertNode (ratio i) p₀ = p := Option.some.inj hp
      refine ⟨(congrArg (fun p : S12.PrimaryNode => p.1) h1).symm,(congrArg (fun p : S12.PrimaryNode => P598.sourceOf p) h1).symm,
        (congrArg (fun p : S12.PrimaryNode => p.2.2.2.2.2.2.2) h1).symm⟩
  · rw [P2043.node_moved M (kid d j)] at hp
    cases e : nodeAt r.1.1 (kid d j) with
    | none => rw [e] at hp; cases hp
    | some p₀ =>
      rw [e] at hp
      obtain rfl : convertNode (ratio i) p₀ = p := Option.some.inj hp
      obtain ⟨g1,-,g3,-,g5⟩ := (f3 j).2 p₀ q e hq
      exact ⟨g1.symm,g3.symm,g5.symm⟩

/-- **One pair.** -/
theorem inner_of (hε : Scales ε) {d₁ d₂ d₃ : ℝ} (g1 : Gap c (disk (7/2)) (disk (31/8)) d₁) (g2 : Gap c (disk (31/8)) (disk (63/16)) d₂) (g3 : Gap c (disk 3) (disk (7/2)) d₃)
    (hA : All ε c r) (hA' : All ε c r') (hS : Off S ρ) (N : Num c d₁ d₂ d₃ m r) (hr : ∀ k < m, Met r.2.1 k → Clear c S ρ k r) (F : FirstAlike c i m r.1.1 r'.1.1)
    (E : ExploredAlike c i S ρ r r') : InnerAlike c i r.1.1 r'.1.1 := by
  have ha : size c ≠ 0 := P1897.rad_ne c
  have ht : 0 < ratio i := by unfold P1899.ratio; positivity
  have rp := hA.ready.typ.plain
  have rp' := hA'.ready.typ.plain
  have kn := rp.whole.able.known
  obtain ⟨w,A,M,g,f⟩ := moved_ex ht ha hA.ready hA.side
  obtain ⟨A',hA2⟩ := hA'.ready.tour
  have T := g.tour
  have i1 : Inside (disk (7/2)) (disk (31/8)) := disk_lt (by norm_num)
  have i2 : Inside (disk (31/8)) (disk (63/16)) := disk_lt (by norm_num)
  have i3 : Inside (disk (63/16)) (disk 4) := disk_lt (by norm_num)
  have i4 : Inside (disk (7/2)) (disk (15/4)) := disk_lt (by norm_num)
  have i5 : Inside (disk 3) (disk (7/2)) := disk_lt (by norm_num)
  have big : ∀ {W V : Window} {d : ℝ}, Gap c W V d → P2056.Below (seen (shellShift c) (size c) W) d m r → ∀ k, Met r.2.1 k →
      (closure (S11.callerRegion (K13.alone r.2.1) 0 k) ∩ onSphere (seen (shellShift c) (size c) W)).Nonempty →
      ¬closure (S11.callerRegion (K13.alone r.2.1) 0 k) ⊆ onSphere (seen (shellShift c) (size c) V) → k < m := fun {W V d} gp b k hk n1 n2 => by
    obtain ⟨-,e,he,hgap⟩ := gp
    obtain ⟨p,hp,hp'⟩ := not_subset.1 n2
    exact b.1 k (P2056.caller_test he hk n1 hp fun u hu => hgap u hu p hp')
  have MF := fields_of (U := disk 4) E.base
  obtain ⟨B,hB⟩ := hA.ready.tour
  obtain ⟨B',hB'⟩ := hA'.ready.tour
  have ME : P1998.MovedEnds (shellShift c) (size c) (disk (31/8)) (disk (63/16)) m r.2 r'.2 := by
    refine ends_of hε hA.fit hA'.fit rp.rimmed.sound rp'.rimmed.sound kn hA'.second (hB.1.roots true) (hB'.1.roots true) i3.1 ?_ hr N.root (fun k hk hc => ?_) E
    · refine disjoint_left.2 ?_
      rintro _ ⟨v,hv,rfl⟩ ⟨u,hu,e⟩
      obtain rfl : u = v := OnePoint.coe_injective e
      obtain ⟨s,hs,hu⟩ := mem_iUnion₂.1 hu
      exact disjoint_left.1 (hS.2 s hs) hu (i3.2 (subset_closure hv))
    · obtain ⟨-,⟨v,h1,h2⟩,h3⟩ := hc
      refine big g2 N.mid k hk ⟨pt v,subset_closure ((P1864.mem_region (kn.shown.charts k hk)).2 h1),⟨v,h2,rfl⟩⟩ fun h4 => h3 ?_
      exact P2056.internal_of (kn.shown.charts k hk) h4

  have al : P1993.Alike (disk 4) (disk (31/8)) (disk (7/2)) w A r' := by
    refine P2056.alike_of ha i2 i1 kn hA'.second rp.whole.able.ends hA'.own hS.2 MF ME M T (big g1 N.near) fun b n1 n2 => ?_
    rw [← P2056.goal_moved ht M g f hA.ready.tree.labels b]
    rw [P2056.cell_seen ha kn hA.ready.marks M T] at n1 n2
    obtain ⟨-,e,he,hgap⟩ := g1
    obtain ⟨p,hp,hp'⟩ := n1
    obtain ⟨u,hu,hu'⟩ := not_subset.1 n2
    have p1 := (P1990.aff_mem (z := shellShift c) ha (disk (7/2)) p).2 hp'
    exact N.near.2 b (P2056.cell_test he hp p1 hu (hgap _ p1 _ fun h => hu' ((P1990.aff_mem ha (disk (31/8)) u).1 h)))
  obtain ⟨Bo,mw⟩ := both_of ht ha hA.ready hA.side hA'.ready hA'.second M g f hA2 al (P1990.inside_trans i2 i3) i1 (P := disk (7/2)) (Q := disk (15/4)) Subset.rfl i4
  have hPU : onSphere (disk (7/2)) ⊆ onSphere (disk 4) := image_mono (Metric.ball_subset_ball (by norm_num))
  -- cells which leave P are among the first
  have hC : ∀ d, (core .marks w.1.1 d ∩ onSphere (disk 3)).Nonempty → ¬core .marks w.1.1 d ⊆ onSphere (disk (7/2)) → Seen w r' d := fun d n1 n2 => by
    refine seen_of hA M F (N.cells d ?_)
    have e : core .marks w.1.1 d = P1993.cell w.2 A d := (T.2 d).2.1
    rw [e, P2056.cell_seen ha kn hA.ready.marks M T] at n1 n2
    obtain ⟨-,e,he,hgap⟩ := g3
    obtain ⟨p,hp,hp'⟩ := n1
    obtain ⟨u,hu,hu'⟩ := not_subset.1 n2
    have p1 := (P1990.aff_mem (z := shellShift c) ha (disk 3) p).2 hp'
    exact P2056.cell_test he hp p1 hu (hgap _ p1 _ fun h => hu' ((P1990.aff_mem ha (disk (7/2)) u).1 h))
  intro d hd b
  have hsub : core .marks w.1.1 (below' d b) ⊆ onSphere (disk 3) := by
    refine (core_below w b d).trans ?_
    rw [P2043.core_moved ha hA.ready.marks M d]
    intro u hu
    obtain ⟨v,hv,e⟩ := hd hu
    exact (P1990.aff_injective ha e) ▸ hv
  have hne := (P2043.core_joined g f (below' d b)).2
  have key := same_nodes Bo hPU mw (rp'.measured hA2) al.real.symm (seen_of hA M F N.first) (seen_of hA M F N.second) hC
    (d := below' d b) (hne.mono fun u hu => ⟨hu,hsub hu⟩) (hsub.trans (image_mono (Metric.ball_subset_ball (by norm_num))))
  refine ⟨?_,?_⟩
  · show core .marks r.1.1 _ = shellSphere c '' core .marks r'.1.1 _
    rw [← key.1, P2043.core_moved ha hA.ready.marks M]
    exact (image_preimage_eq _ (P1990.aff_surjective ha)).symm
  · rw [← key.2]; exact P2043.node_moved M _

end Words

/-! ### Almost every exploration -/

section Law
variable {Ω : Type} [MeasurableSpace Ω] {x : RawSurfaceData Ω} {q : Kernel Input Data}

theorem all_ae (H : Steps) {ε : Finset ℕ → Option CodeIx → ℕ → ℝ} (hf : ∀ᵐ J ∂S10.auxiliaryLaw, P1895.Fine ε J) (hx : IsSurface .free x) (hq : IsExploration q (inputLaw x))
    (ht : P1868.IsTidy q (inputLaw x)) (c : S15.GridCode) : ∀ᵐ r ∂K13.jointInput x q, All ε c r := by
  have := K13.surface_finite hx
  have ha : size c ≠ 0 := P1897.rad_ne c
  filter_upwards [ready_ae H hx hq,side_ae H hx hq (shellShift c) ha,P2056.second_ae H.loops H.walls H.base.base.signs H.cut.h53' H.cut.dense H.fresh H.input hx hq (shellShift c) ha,
    P2056.own_ae H.input H.loops H.walls hx hq,ae_of_ae_map K13.frameOf_measurable.aemeasurable (P1897.fit_ae H.wall H.maps H.large hf hx hq ht),
    P1992.lower H.input hx hq (P1853.field_ae H.loops H.walls (P1896.good_ae H.loops H.walls H.large) (K13.surface_onSphere hx) hq)] with r a1 a2 a3 a4 a5 a6
  exact ⟨a1,a2,a3,a4,a5,a6⟩

theorem root_null (H : Steps) (hx : IsSurface .free x) (hq : IsExploration q (inputLaw x)) (m : ℕ) : NullMeasurableSet {r : Full | K13.rootCaller r.2.1 true < m} (K13.jointInput x q) := by
  have im := hq.markov
  have iΛ := K13.surface_finite hx
  have hF := H.input
  have hr : AEMeasurable (fun d : K13.Base => K13.rootCaller (K13.withBase d) true) ((K13.jointInput x q).map fun w => w.2.1.1) := by
    have hin := hF .free Ω x hx .marks P1602.marks_ok
    have i0 := hin.1
    have ip : IsProbabilityMeasure (fieldInputLaw .marks x) := (Measure.isProbabilityMeasure_map_iff hin.2.2.1).2 i0
    have e := P599.map_compProd_pull (fieldInputLaw .marks x) (q.comap Prod.fst measurable_fst) q measurable_fst.aemeasurable (ae_of_all _ fun u => rfl)
    rw [P1868.inputLaw_fst hF hx] at e
    have e2 := congrArg (Measure.map fun r : SurfaceInput × K13.Data => r.2.1.1) e
    rw [Measure.map_map (by fun_prop) (by fun_prop)] at e2
    have h3 := hq.root
    rw [← Measure.snd_compProd, Measure.snd, Measure.map_map measurable_fst.fst measurable_snd] at h3
    have e3 : (K13.jointInput x q).map (fun w => w.2.1.1) = ((inputLaw x) ⊗ₘ q).map ((fun D : K13.Data => D.1.1) ∘ Prod.snd) := e2
    rw [e3]; exact h3
  have h4 : AEMeasurable (fun r : Full => K13.rootCaller r.2.1 true) (K13.jointInput x q) := hr.comp_measurable measurable_snd.fst.fst
  exact h4.nullMeasurable measurableSet_Iio

theorem num_null (H : Steps) (hx : IsSurface .free x) (hq : IsExploration q (inputLaw x)) (c : S15.GridCode) (d₁ d₂ d₃ : ℝ) (m : ℕ) :
    NullMeasurableSet {r : Full | Num c d₁ d₂ d₃ m r} (K13.jointInput x q) := by
  have e : {r : Full | Num c d₁ d₂ d₃ m r} = ({r | P2056.Below (seen (shellShift c) (size c) (disk (7/2))) d₁ m r} ∩ {r | P2056.Below (seen (shellShift c) (size c) (disk (31/8))) d₂ m r}) ∩
      ({r | K13.rootCaller r.2.1 true < m} ∩ ((⋂ b, ({r : Full | P2056.CellTest (seen (shellShift c) (size c) (disk 3)) d₃ b r.1.1}ᶜ ∪ {_r : Full | Encodable.encode b < m})) ∩
        {_r : Full | Encodable.encode ([] : S12.Address) < m ∧ Encodable.encode ([0] : S12.Address) < m})) := by
    ext r
    simp only [mem_inter_iff, mem_iInter, mem_union, mem_compl_iff, mem_ofPred_eq, ← imp_iff_not_or]
    exact ⟨fun h => ⟨⟨h.near,h.mid⟩,h.root,h.cells,h.first,h.second⟩,fun h => ⟨h.1.1,h.1.2,h.2.1,h.2.2.1,h.2.2.2.1,h.2.2.2.2⟩⟩
  rw [e]
  have b := fun Y d => P2056.below_null H.input H.loops H.walls hx hq Y d m
  refine ((b _ _).inter (b _ _)).inter ((root_null H hx hq m).inter (MeasurableSet.nullMeasurableSet ?_))
  exact (MeasurableSet.iInter fun b => (P2056.cellTest_measurable _ _ b).compl.union (.const _)).inter (.const _)

theorem num_ex {ε : Finset ℕ → Option CodeIx → ℕ → ℝ} {c : S15.GridCode} {r : Full} (h : All ε c r) {d₁ d₂ d₃ : ℝ} (h1 : 0 < d₁) (h2 : 0 < d₂) (h3 : 0 < d₃) : ∃ m, Num c d₁ d₂ d₃ m r := by
  have ha : size c ≠ 0 := P1897.rad_ne c
  have kn := h.ready.typ.plain.whole.able.known
  have cp : ∀ R : ℝ, IsCompact (closure (points (seen (shellShift c) (size c) (disk R)))) := fun R => (P1990.inside_seen ha (disk_lt (lt_add_one R))).1
  obtain ⟨n1,a1⟩ := P2056.below_some (cp (7/2)) h1 kn h.large h.ready.tree
  obtain ⟨n2,a2⟩ := P2056.below_some (cp (31/8)) h2 kn h.large h.ready.tree
  obtain ⟨n3,a3⟩ := ((P2056.cells_finite (seen (shellShift c) (size c) (disk 3)) h3 h.ready.tree).image Encodable.encode).bddAbove
  let m := n1 + n2 + n3 + K13.rootCaller r.2.1 true + Encodable.encode ([] : S12.Address) + Encodable.encode ([0] : S12.Address) + 1
  exact ⟨m,⟨fun k hk => (a1.1 k hk).trans_le (by omega),fun b hb => (a1.2 b hb).trans_le (by omega)⟩,⟨fun k hk => (a2.1 k hk).trans_le (by omega),fun b hb => (a2.2 b hb).trans_le (by omega)⟩,
    by omega,fun b hb => by have := a3 ⟨b,hb,rfl⟩; omega,by omega,by omega⟩

end Law

/-- **`P1899.Gap4`** from `P1899.Gap3` and named steps. -/
theorem Gap4_named (H : Steps) (g3 : P1899.Gap3) : P1899.Gap4 := by
  intro Ω₀ _ x hx q hq ht c i hc hl S ρ hS h0
  obtain ⟨ε,hε,hf⟩ := P1895.fine_ae H.wall H.maps
  obtain ⟨d₁,e1⟩ := gap_ex c (disk_lt (by norm_num) : Inside (disk (7/2)) (disk (31/8)))
  obtain ⟨d₂,e2⟩ := gap_ex c (disk_lt (by norm_num) : Inside (disk (31/8)) (disk (63/16)))
  obtain ⟨d₃,e3⟩ := gap_ex c (disk_lt (by norm_num) : Inside (disk 3) (disk (7/2)))
  have aa := all_ae H hf hx hq ht c
  choose B₃ G₃ b1 b2 b3 b4 using g3 Ω₀ x hx q hq ht c i hc hl S ρ hS h0
  have nm : ∀ m n, NullMeasurableSet ({r : Full | Num c d₁ d₂ d₃ m r} ∩ ⋂ k, {r : Full | k < m → Met r.2.1 k → Clear c S (ρ n) k r}) (K13.jointInput x q) := fun m n =>
    (num_null H hx hq c d₁ d₂ d₃ m).inter (.iInter fun k => by
      by_cases hk : k < m
      · simpa only [hk, true_imp_iff] using clear_null H.input H.loops H.walls hx hq c S (ρ n) k
      · simp only [hk, false_imp_iff]; exact nullMeasurableSet_univ)
  choose C C1 C2 C3 using fun m n => (nm m n).exists_measurable_subset_ae_eq
  obtain ⟨K,mK,K1,K2⟩ := K13.borel_inside (μ := fun _ => K13.jointInput x q) (P := All ε c) fun _ => aa
  refine ⟨fun n => K ∩ ⋃ m, C m n ∩ B₃ m n,{r' | All ε c r' ∧ ∀ m, r' ∈ G₃ m},fun n => mK.inter (.iUnion fun m => (C2 m n).inter (b1 m n)),?_,aa.and (ae_all_iff.2 b3),?_⟩
  · filter_upwards [K2 0,ae_all_iff.2 b2,ae_all_iff.2 fun m => ae_all_iff.2 fun n => (C3 m n).mem_iff,
      clear_ev H.loops H.walls H.base.base.signs H.cut.h53' H.cut.dense H.fresh H.input hx hq c S h0] with r hr h3 hC hcl
    obtain ⟨m,hm⟩ := num_ex (K1 r hr) e1.1 e2.1 e3.1
    have h4 : ∀ᶠ n in atTop, ∀ k ∈ Finset.range m, Met r.2.1 k → Clear c S (ρ n) k r := (eventually_all_finset _).2 fun k _ => by
      by_cases hk : Met r.2.1 k
      · exact (hcl k hk).mono fun n hn _ => hn
      · exact .of_forall fun n h => absurd h hk
    filter_upwards [h3 m,h4] with n h5 h6
    exact ⟨hr,mem_iUnion.2 ⟨m,(hC m n).2 ⟨hm,mem_iInter.2 fun k hk => h6 k (Finset.mem_range.2 hk)⟩,h5⟩⟩
  · rintro n r ⟨hr,hr2⟩ r' ⟨k1,k2⟩ E
    obtain ⟨m,h1,h2⟩ := mem_iUnion.1 hr2
    obtain ⟨h3,h4⟩ := C1 m n h1
    exact inner_of hε e1 e2 e3 (K1 r hr) k1 (hS n) h3 (fun k hk => mem_iInter.1 h4 k hk) (b4 m n r h2 r' (k2 m) E) E

/-- **`P1899.Gap4`: inside the disk of radius 3 the trees of shell and prototype are the same.** Hypotheses: named steps only. -/
theorem Gap4_of (hT : CriticalFK.S02.T1_1) (hC : CriticalFK.S02.CLE4SphereLaw) (h9 : CriticalFK.S08.P5_9) (h61 : CriticalFK.S10.P6_1) (h68 : CriticalFK.S10.L6_8) (hl : CriticalFK.S10.P5_7_line)
    (hsg : CriticalFK.S43.U6_1a_signs) (h1 : CriticalFK.S48.TreeExists) (h3 : CriticalFK.S48.FanTheorem) (h53 : CriticalFK.S07.P5_3) (ha : CriticalFK.S07.P5_7a) (h57 : CriticalFK.S07.P5_7_repaired)
    (h53' : CriticalFK.S44.P5_3) (hm : CriticalFK.S44.P5_3_mixed) (hd : CriticalFK.S44.Q13_dense) (hk : CriticalFK.S44.Q17_clock) (hf : CriticalFK.S44.Q13_fork) (hw : CriticalFK.S44.Q17_law)
    (hJ : CriticalFK.S44.R_jumpNodes) (m2 : CriticalFK.S44.Q13_fresh) (hr : CriticalFK.S44.CriticalReadout_measurable) : CriticalFK.P1899.Gap4 :=
  Gap4_named ⟨⟨⟨⟨⟨⟨h53,h53',h57,hm,hd,hk⟩,hr,hw⟩,hJ,hC,h61⟩,hsg,h1,h3,hT,h9,hf,ha⟩,hl⟩,m2,h68⟩
    (CriticalFK.P2028.Gap3_of h53 h53' h57 hm hd hk hf hl ha hr hw hC h61 h9 hsg h1 h3 hJ h68 m2 hT)

end CriticalFK.P2029
#print axioms CriticalFK.P2029.inner_of
#print axioms CriticalFK.P2029.Gap4_named
#print axioms CriticalFK.P2029.Gap4_of
#check @CriticalFK.P2029.Gap4_of
