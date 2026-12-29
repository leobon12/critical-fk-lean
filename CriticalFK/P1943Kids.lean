import CriticalFK.P1943Rim
import CriticalFK.P1943Tree
import CriticalFK.P912Rim

/-! P1943: **the piece with a target**: all that `Again` asks holds almost surely for a uniform place on the rim of the piece, and then also for
the place which a uniform place on the rim of the disk has there. -/
set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped ENNReal NNReal Classical
namespace CriticalFK.P1943
open P1854 S07 S05
open S44 (levelLaw)
open P650 (dsk fld cht pc path law Smp Inp inpLaw)
open P231 (GoodNode)

/-- Pull back along a map with a known law. -/
theorem ae_pull {Ω X Y : Type} [MeasurableSpace Ω] [MeasurableSpace X] [MeasurableSpace Y] {μ : Measure Ω} [SFinite μ] {ν : Measure X} [SFinite ν] {σ : Measure Y} [SFinite σ]
    {F : Ω → X} (hF : AEMeasurable F μ) (h : μ.map F = ν) {P : X → Y → Prop} (hP : ∀ᵐ x ∂ν.prod σ, P x.1 x.2) : ∀ᵐ x ∂μ.prod σ, P (F x.1) x.2 := by
  have h1 : μ.map (hF.mk F) = ν := by rwa [← Measure.map_congr hF.ae_eq_mk]
  have q := (⟨hF.measurable_mk, h1⟩ : MeasurePreserving (hF.mk F) μ ν).prod (MeasurePreserving.id σ)
  filter_upwards [q.quasiMeasurePreserving.ae hP, Measure.quasiMeasurePreserving_fst.ae hF.ae_eq_mk] with x h2 h3
  rw [h3]; exact h2

/-- **Change of the place**: an affine map which depends on the sample. -/
theorem reparam {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ] {o r : Ω → ℝ} (ho : AEMeasurable o μ) (hr : AEMeasurable r μ)
    {Q : Ω → ℝ → Prop} (h : ∀ᵐ x ∂μ.prod P475.un, Q x.1 x.2) :
    ∀ᵐ x ∂μ.prod unif, r x.1 ≠ 0 → (x.2 - o x.1) * r x.1 ∈ Ioo (0 : ℝ) 1 → Q x.1 ((x.2 - o x.1) * r x.1) := by
  set N := toMeasurable (μ.prod P475.un) {x | ¬ Q x.1 x.2} with hN
  have mN : MeasurableSet N := measurableSet_toMeasurable _ _
  have h0 : (μ.prod P475.un) N = 0 := by rw [hN, measure_toMeasurable]; exact h
  have h1 : ∀ᵐ x ∂μ.prod P475.un, x ∉ N := measure_eq_zero_iff_ae_notMem.1 h0
  have h2 : ∀ᵐ ω ∂μ, ∀ᵐ q : ℝ, q ∈ Ioo (0 : ℝ) 1 → (ω,q) ∉ N :=
    (Measure.ae_ae_of_ae_prod h1).mono fun ω hω => (ae_restrict_iff' measurableSet_Ioo).1 hω
  set o' := ho.mk o
  set r' := hr.mk r
  have mo : Measurable o' := ho.measurable_mk
  have mr : Measurable r' := hr.measurable_mk
  have m : Measurable fun x : Ω × ℝ => (x.2 - o' x.1) * r' x.1 := (measurable_snd.sub (mo.comp measurable_fst)).mul (mr.comp measurable_fst)
  have mE : MeasurableSet {x : Ω × ℝ | r' x.1 ≠ 0 → (x.2 - o' x.1) * r' x.1 ∈ Ioo (0 : ℝ) 1 → (x.1,(x.2 - o' x.1) * r' x.1) ∉ N} := by
    have e1 : MeasurableSet {x : Ω × ℝ | r' x.1 ≠ 0} := ((mr.comp measurable_fst) (measurableSet_singleton 0)).compl
    have e2 : MeasurableSet {x : Ω × ℝ | (x.2 - o' x.1) * r' x.1 ∈ Ioo (0 : ℝ) 1} := m measurableSet_Ioo
    have e3 : MeasurableSet {x : Ω × ℝ | (x.1,(x.2 - o' x.1) * r' x.1) ∉ N} := ((measurable_fst.prodMk m) mN).compl
    exact e1.imp (e2.imp e3)
  have h3 : ∀ᵐ x ∂μ.prod unif, r' x.1 ≠ 0 → (x.2 - o' x.1) * r' x.1 ∈ Ioo (0 : ℝ) 1 → (x.1,(x.2 - o' x.1) * r' x.1) ∉ N := by
    refine (Measure.ae_prod_iff_ae_ae mE).2 (h2.mono fun ω hω => ?_)
    by_cases hz : r' ω = 0
    · exact Eventually.of_forall fun p k => absurd hz k
    · have q1 : Measure.QuasiMeasurePreserving (fun p : ℝ => p - o' ω) volume volume := (measurePreserving_sub_right volume (o' ω)).quasiMeasurePreserving
      have q2 : Measure.QuasiMeasurePreserving (fun p : ℝ => p * r' ω) volume volume := by
        refine ⟨measurable_id.mul_const _, ?_⟩
        rw [Real.map_volume_mul_right hz]
        exact Measure.smul_absolutelyContinuous
      exact ae_restrict_of_ae (((q2.comp q1).ae hω).mono fun p hp _ => hp)
  filter_upwards [h3, Measure.quasiMeasurePreserving_fst.ae ho.ae_eq_mk, Measure.quasiMeasurePreserving_fst.ae hr.ae_eq_mk] with x a b c k1 k2
  rw [b, c] at k2 ⊢
  rw [c] at k1
  by_contra hn
  exact a k1 k2 (subset_toMeasurable _ _ hn)

/-! ### The law of a piece -/

/-- Redrawn disk, field and size. -/
def pieceOf (n : ℕ) (w : Smp) : (S05.D × Fld dWin) × ℝ := ((dsk w n,fld w n),|jumpSize (path w) n|)
/-- The law of the size. -/
def sizeLaw (n : ℕ) : Measure ℝ := (uniformSplitLaw 1).map fun v => |jumpSize v n|

theorem piece_law (r : P650.Roots) (m : P650.ChartsMeas) (a : P650.FreshAll) (n : ℕ) : AEMeasurable (pieceOf n) law ∧ IsProbabilityMeasure (sizeLaw n) ∧
    law.map (pieceOf n) = ((S05.K 2 1).prod (levelLaw 0)).prod (sizeLaw n) := by
  have aD : AEMeasurable dsk law := AEMeasurable.of_eval (P650.dsk_meas r)
  have aF : AEMeasurable fld law := AEMeasurable.of_eval m.1
  have aT : AEMeasurable (fun w => ((path w,dsk w),fld w)) law := (r.1.prodMk aD).prodMk aF
  have hT : law.map (fun w => ((path w,dsk w),fld w)) =
      ((uniformSplitLaw 1).prod (Measure.infinitePi fun _ : ℕ => S05.K 2 1)).prod (Measure.infinitePi fun _ : ℕ => levelLaw 0) :=
    (P650.fresh_of r m a).trans (by rw [P650.disks_of r])
  have hu : IsProbabilityMeasure (uniformSplitLaw 1) := by
    have h := P650.disks_of r
    have h' := congrArg (Measure.map Prod.fst) h
    rw [Measure.map_fst_prod, measure_univ, one_smul, AEMeasurable.map_map_of_aemeasurable measurable_fst.aemeasurable (r.1.prodMk aD)] at h'
    rw [← h']
    exact (Measure.isProbabilityMeasure_map_iff (measurable_fst.comp_aemeasurable (r.1.prodMk aD))).2 inferInstance
  have ms : Measurable fun v : CornerPath => |jumpSize v n| := (P156.measurable_jumpSize n).abs
  have e1 : MeasurePreserving (fun v : CornerPath => |jumpSize v n|) (uniformSplitLaw 1) (sizeLaw n) := ⟨ms,rfl⟩
  have hs : IsProbabilityMeasure (sizeLaw n) := (Measure.isProbabilityMeasure_map_iff ms.aemeasurable).2 inferInstance
  have e2 := e1.prod (measurePreserving_eval_infinitePi (fun _ : ℕ => S05.K 2 1) n)
  have e3 := (Measure.measurePreserving_swap (μ := sizeLaw n) (ν := S05.K 2 1)).comp e2
  have e4 := e3.prod (measurePreserving_eval_infinitePi (fun _ : ℕ => levelLaw 0) n)
  have a1 := measurePreserving_prodAssoc (S05.K 2 1) (sizeLaw n) (levelLaw 0)
  have a2 := (MeasurePreserving.id (S05.K 2 1)).prod (Measure.measurePreserving_swap (μ := sizeLaw n) (ν := levelLaw 0))
  have a3 := (measurePreserving_prodAssoc (S05.K 2 1) (levelLaw 0) (sizeLaw n)).symm
  have G := a3.comp (a2.comp (a1.comp e4))
  refine ⟨G.measurable.comp_aemeasurable aT, hs, ?_⟩
  rw [← G.map_eq, ← hT, AEMeasurable.map_map_of_aemeasurable G.measurable.aemeasurable aT]
  rfl

/-- What is good for the piece: disk d, field J, size s, target q. -/
def Fit (x : (S05.D × Fld dWin) × ℝ) (q : ℝ) : Prop := 0 < x.2 →
  GoodNode 0 (freshMarked x.1.1 q) x.1.2 ∧ Timed (ray x.1.1 x.1.2 q) ∧ GoodNode 0 (freshMarked (scaled x.2 x.1.1) q) x.1.2

theorem unit_timed (h1 : S44.P5_3) (h2 : S44.TourUnique) (h3 : S44.Q13_fresh) (h4 : S44.Q17_return) (h5 : S44.Q17_clock) (h10 : S44.P5_3_mixed) :
    ∀ᵐ x ∂inpLaw, Timed (ray x.1 x.2.2 x.2.1) := by
  filter_upwards [Measure.ae_ae_of_ae_prod (timed_ae h1 h2 h3 h4 h5 h10)] with x hx
  obtain ⟨e, he⟩ := hx.exists
  exact he

theorem fit_ae (hT : ∀ᵐ x ∂inpLaw, Timed (ray x.1 x.2.2 x.2.1)) (hJ : S44.R_jumpNodes) (κ : Measure ℝ) [IsProbabilityMeasure κ] :
    ∀ᵐ x ∂(((S05.K 2 1).prod (levelLaw 0)).prod κ).prod P475.un, Fit x.1 x.2 := by
  have h : ∀ᵐ x ∂inpLaw.prod κ, Fit ((x.1.1,x.1.2.2),x.2) x.1.2.1 := by
    filter_upwards [scaled_good hJ κ, Measure.quasiMeasurePreserving_fst.ae (hT.and (unit_good hJ))] with x a b hr
    have e : posi x.2 = x.2 := ite_eq_left hr
    rw [e] at a
    exact ⟨b.2, b.1, a.1⟩
  have a1 := measurePreserving_prodAssoc ((S05.K 2 1).prod (levelLaw 0)) κ P475.un
  have a2 := (MeasurePreserving.id ((S05.K 2 1).prod (levelLaw 0))).prod (Measure.measurePreserving_swap (μ := κ) (ν := P475.un))
  have a3 := (measurePreserving_prodAssoc ((S05.K 2 1).prod (levelLaw 0)) P475.un κ).symm
  have b1 := (MeasurePreserving.id (S05.K 2 1)).prod (Measure.measurePreserving_swap (μ := levelLaw 0) (ν := P475.un))
  have b2 := b1.comp (measurePreserving_prodAssoc (S05.K 2 1) (levelLaw 0) P475.un)
  have b3 := b2.prod (MeasurePreserving.id κ)
  exact (b3.comp (a3.comp (a2.comp a1))).quasiMeasurePreserving.ae h

/-- The piece number n of the sample with a uniform target. -/
theorem fit_piece (hT : ∀ᵐ x ∂inpLaw, Timed (ray x.1 x.2.2 x.2.1)) (hJ : S44.R_jumpNodes) (r : P650.Roots) (m : P650.ChartsMeas) (a : P650.FreshAll) (n : ℕ) :
    ∀ᵐ x ∂law.prod P475.un, Fit (pieceOf n x.1) x.2 := by
  obtain ⟨k1, k2, k3⟩ := piece_law r m a n
  exact ae_pull k1 k3 (P := Fit) (fit_ae hT hJ (sizeLaw n))

/-- The cut disk number n of the sample with a uniform target. -/
theorem child_piece (hJ : S44.R_jumpNodes) (n : ℕ) :
    ∀ᵐ x ∂law.prod P475.un, Pair n ((x.1.1.1,x.1.1.2.2),(x.1.1.2.1,x.2)) := by
  have a1 := (P650.pres_inp).prod (MeasurePreserving.id P475.un)
  have b1 := (MeasurePreserving.id (S05.K 2 1)).prod (Measure.measurePreserving_swap (μ := P475.un) (ν := levelLaw 0))
  have b2 := (measurePreserving_prodAssoc (S05.K 2 1) (levelLaw 0) P475.un).symm.comp b1
  have b3 := b2.prod (MeasurePreserving.id P475.un)
  have b4 := measurePreserving_prodAssoc ((S05.K 2 1).prod (levelLaw 0)) P475.un P475.un
  exact (b4.comp (b3.comp a1)).quasiMeasurePreserving.ae (pair_ae hJ n)

/-! ### The place on the rim -/

/-- The rim behind the jump number n, in coordinates. -/
def rimAt (n : ℕ) (v : CornerPath) : P912.Coord := P912.childM [0] n (P912.toCoord (S48.Rim.whole [])) v

theorem rimAt_eq {v : CornerPath} (h0 : ∀ a t, 0 ≤ sidePath v a t) {n : ℕ} {j : ℝ≥0 × S07.Side} (hj : jumpEnumeration v n = some j)
    (hn : sideJump v j.2 j.1 < 0) : rimAt n v = P912.toCoord ((S48.Rim.whole []).pass v j.1 j.2 [0]) := by
  have hp : 0 < j.1 := (((P142.isJumpEnumeration.2 v).1 j).2 ⟨_, hj⟩).1
  unfold rimAt P912.childM P660.jumpAt
  rw [hj]
  simp only [Option.isSome_some, ite_true, Option.getD_some, not_lt.2 hn.le, ite_false]
  obtain ⟨t, a⟩ := j
  cases a
  · simp only [S48.Rim.pass, P912.passM, P912.ends, P912.toCoord, S48.Rim.back, S48.Rim.whole, P912.lowest_eq h0 _ hp, decide_true, ite_true]
    split_ifs <;> rfl
  · simp only [S48.Rim.pass, P912.passM, P912.ends, P912.toCoord, S48.Rim.back, S48.Rim.whole, P912.lowest_eq h0 _ hp, reduceCtorEq, decide_false,
      Bool.false_eq_true, ite_false]
    split_ifs <;> rfl

theorem rimAt_meas (n : ℕ) : Measurable (rimAt n) := (P912.measurable_childM [0] n).comp (measurable_const.prodMk measurable_id)

theorem rate_ne {v : CornerPath} {j : ℝ≥0 × S07.Side} (hn : sideJump v j.2 j.1 < 0) : ((S48.Rim.whole []).pass v j.1 j.2 [0]).rate ≠ 0 := by
  have h : (1 : ℝ) / |sideJump v j.2 j.1| ≠ 0 := one_div_ne_zero (abs_pos.2 hn.ne).ne'
  unfold S48.Rim.pass
  simp only []
  split_ifs
  · exact h
  · exact one_ne_zero

/-- **The pieces with the place of the second target.** -/
theorem again_ae (hT : ∀ᵐ x ∂inpLaw, Timed (ray x.1 x.2.2 x.2.1)) (hJ : S44.R_jumpNodes) (r : P650.Roots) (m : P650.ChartsMeas) (a : P650.FreshAll) :
    ∀ᵐ x ∂law.prod unif, ∀ n j c, jumpEnumeration (path x.1) n = some j → pc x.1 n = some c → sideJump (path x.1) j.2 j.1 < 0 →
      let R := (S48.Rim.whole []).pass (path x.1) j.1 j.2 [0]
      R.birth = [] → R.own x.2 ∈ Ioo (0 : ℝ) 1 → Again x.1 n c (R.own x.2) := by
  have hreg : ∀ᵐ w ∂law, Timed (P650.br w) := P650.pres_inp.quasiMeasurePreserving.ae hT
  have key : ∀ n, ∀ᵐ x ∂law.prod unif, (rimAt n (path x.1)).2.2.2.2 ≠ 0 →
      (x.2 - (rimAt n (path x.1)).2.2.2.1) * (rimAt n (path x.1)).2.2.2.2 ∈ Ioo (0 : ℝ) 1 →
      Fit (pieceOf n x.1) ((x.2 - (rimAt n (path x.1)).2.2.2.1) * (rimAt n (path x.1)).2.2.2.2) ∧
      Pair n ((x.1.1.1,x.1.1.2.2),(x.1.1.2.1,(x.2 - (rimAt n (path x.1)).2.2.2.1) * (rimAt n (path x.1)).2.2.2.2)) := fun n =>
    reparam (o := fun w => (rimAt n (path w)).2.2.2.1) (r := fun w => (rimAt n (path w)).2.2.2.2)
      ((rimAt_meas n).snd.snd.snd.fst.comp_aemeasurable r.1) ((rimAt_meas n).snd.snd.snd.snd.comp_aemeasurable r.1)
      (Q := fun w q => Fit (pieceOf n w) q ∧ Pair n ((w.1.1,w.1.2.2),(w.1.2.1,q))) ((fit_piece hT hJ r m a n).and (child_piece hJ n))
  filter_upwards [ae_all_iff.2 key, Measure.quasiMeasurePreserving_fst.ae hreg] with x hx ht n j c hj hc hn R hb hq
  have h0 : ∀ a t, 0 ≤ sidePath (path x.1) a t := side_nonneg ht.1
  have e := rimAt_eq h0 hj hn
  have hx' := hx n
  rw [e] at hx'
  obtain ⟨k1, k2⟩ := hx' (rate_ne hn) hq
  have hsz : |jumpSize (path x.1) n| = |sideJump (path x.1) j.2 j.1| := by rw [P660.jumpSize_eq hj, abs_abs]
  have hjc : jumpComponent (P650.br x.1) j.1 j.2 = some c := by unfold P650.pc at hc; rw [hj] at hc; exact hc
  obtain ⟨n', a1, a2, a3⟩ := component_spec hjc
  have hM := k2.1.good.matched
  obtain ⟨b, b1, -, b3, b4⟩ := hM.1 _ _ a1
  obtain rfl : b = j.2 := P230.toBool_inj (b1.trans a3)
  rw [a2] at b3 b4
  have hper : c.perimeter = |jumpSize (path x.1) n| := b3.trans hsz.symm
  have hneg : S44.cutConst 0 c = 0 := by
    unfold S44.cutConst
    rw [ite_eq_right fun h => absurd (b4.1 h) (not_lt.2 hn.le)]
  have hch : S11.jumpChild (S44.branchInField (freshMarked x.1.1.1 x.1.1.2.1) 0 x.1.1.2.2) n = some c :=
    (P231.jumpChild_iff hM).2 ⟨j, n', hj, a1, a2, a3⟩
  obtain ⟨f1, f2, f3⟩ := k1 (by show 0 < |jumpSize (path x.1) n|; rw [hsz]; exact abs_pos.2 hn.ne)
  refine ⟨f1, f2, ?_, k2.2 c hch hneg⟩
  rw [hper]; exact f3

end CriticalFK.P1943
