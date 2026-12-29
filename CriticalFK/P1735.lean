import CriticalFK.P1735Limit
import CriticalFK.P1682Plan

/-! P1735: **`P1682.Gap3`**: source and path at an address, given everything which is not below it on both sides, from the statement for one pair of
fans (`FanOthers`) and the finite bound (`TwoSides`). -/
noncomputable section
open Set MeasureTheory Filter Topology TopologicalSpace
open scoped Classical ENNReal NNReal
namespace CriticalFK.P1735
open S48 I01 S03 S07 P659 P1160 P1645 P1682

/-! ## One pair of fans -/

section fan
variable {Ω Z : Type} [MeasurableSpace Ω] [MeasurableSpace Z] {T : TreeSpace Ω} {N : ℕ}

/-- All prefixes of the addresses which are read. -/
abbrev Ix (bs : Fin N → Bool × List ℕ) := Σ i : Fin N, Fin ((bs i).2.length + 1)

def nm (bs : Fin N → Bool × List ℕ) : Ix bs ≃ Fin (Fintype.card (Ix bs)) := Fintype.equivFin _

def allPre (bs : Fin N → Bool × List ℕ) (k : Fin (Fintype.card (Ix bs))) : Bool × List ℕ :=
  ((bs ((nm bs).symm k).1).1, (bs ((nm bs).symm k).1).2.take ((nm bs).symm k).2)

theorem allPre_nm (bs : Fin N → Bool × List ℕ) (x : Ix bs) : allPre bs (nm bs x) = ((bs x.1).1, (bs x.1).2.take x.2) := by
  unfold allPre; rw [Equiv.symm_apply_apply]

/-- What `FanOthers` gives. -/
abbrev Raw (M : ℕ) := (Fin M → CornerPath × ℝ) × ℝ × ℝ

/-- The given values in the unit of the scale. -/
def toGiven (bs : Fin N → Bool × List ℕ) (r : Raw (Fintype.card (Ix bs))) : Given N :=
  (fun i => (P661.limPath (r.1 (nm bs ⟨i, Fin.last _⟩)).1 (r.2.1 * P1679.sz (bs i).2 (bs i).2.length fun k => (r.1 (nm bs ⟨i, k.castSucc⟩)).1),
    (r.1 (nm bs ⟨i, Fin.last _⟩)).2), r.2.1, r.2.1 * r.2.2)

theorem toGiven_measurable (bs : Fin N → Bool × List ℕ) : Measurable (toGiven bs) := by
  have h : ∀ k, Measurable fun r : Raw (Fintype.card (Ix bs)) => r.1 k := fun k => (measurable_pi_apply k).comp measurable_fst
  refine (measurable_pi_iff.2 fun i => (limPath_measurable.comp ((h _).fst.prodMk ?_)).prodMk (h _).snd).prodMk
    (measurable_snd.fst.prodMk (measurable_snd.fst.mul measurable_snd.snd))
  exact measurable_snd.fst.mul ((P1679.sz_measurable _ _).comp (measurable_pi_iff.2 fun k => (h _).fst))

/-- The image map of `BranchLaw`. -/
def put (N : ℕ) (q : (Given N × ℝ) × CornerPath) : (Given N × ℝ) × S12.SidePath := (q.1, P661.limPath q.2 q.1.1.2.2)

theorem read_measurable (N : ℕ) : Measurable fun q : (Given N × ℝ) × CornerPath => P661.limPath q.2 q.1.1.2.2 :=
  limPath_measurable.comp (measurable_snd.prodMk measurable_fst.fst.snd.snd)
theorem put_measurable (N : ℕ) : Measurable (put N) := measurable_fst.prodMk (read_measurable N)

/-- Raw values which are given for the address `(s, a)`. -/
def past (Φ : FanSpace T Z) (s : Bool) (a : List ℕ) (bs : Fin N → Bool × List ℕ) (q : ℝ × (Bool → Z)) : Raw (Fintype.card (Ix bs)) :=
  (fun i => (Φ.path (q.2 (allPre bs i).1) (allPre bs i).2, Φ.marks (q.2 (allPre bs i).1) (allPre bs i).2 0), q.1, Φ.size (q.2 s) a)

/-- Everything, in the unit of the scale. -/
def scaled (Φ : FanSpace T Z) (s : Bool) (a : List ℕ) (bs : Fin N → Bool × List ℕ) (q : ℝ × (Bool → Z)) : (Given N × ℝ) × S12.SidePath :=
  put N ((toGiven bs (past Φ s a bs q), Φ.marks (q.2 s) a 0), Φ.path (q.2 s) a)

theorem scaled_ac (h1 : FanOthers) {Φ : FanSpace T Z} (h : IsFan Φ) (h0 : Φ.start = none) (s : Bool) (a : List ℕ) (bs : Fin N → Bool × List ℕ)
    (hb : ∀ i, ¬ ((bs i).1 = s ∧ a <+: (bs i).2)) :
    AEMeasurable (scaled Φ s a bs) (pairFanLaw Φ) ∧
    (∃ μ : Measure (Given N), SFinite μ ∧ (pairFanLaw Φ).map (fun q => (scaled Φ s a bs q).1) ≪ μ.prod seedLaw) ∧
    ∃ μ : Measure (Given N × ℝ), SFinite μ ∧ (pairFanLaw Φ).map (scaled Φ s a bs) ≪ (μ.prod (uniformSplitLaw 1)).map (put N) := by
  obtain ⟨mu, c1, c2⟩ := h1 Ω Z T Φ h h0 s a _ (allPre bs) fun k hk => hb _ ⟨hk.1, hk.2.trans (List.take_prefix _ _)⟩
  change AEMeasurable (past Φ s a bs) _ at mu
  change (pairFanLaw Φ).map (fun q => (past Φ s a bs q, Φ.marks (q.2 s) a 0)) ≪ ((pairFanLaw Φ).map (past Φ s a bs)).prod seedLaw at c1
  change (pairFanLaw Φ).map (fun q => ((past Φ s a bs q, Φ.marks (q.2 s) a 0), Φ.path (q.2 s) a)) ≪
    ((pairFanLaw Φ).map fun q => (past Φ s a bs q, Φ.marks (q.2 s) a 0)).prod (uniformSplitLaw 1) at c2
  have hΦ := h.2.2.2.1
  have sf : SFinite mixedLength := by unfold mixedLength S09.normalizedFinite; infer_instance
  have sf2 : SFinite (pairFanLaw Φ) := by unfold pairFanLaw; infer_instance
  have s1 : SFinite (uniformSplitLaw 1) := by
    have := P488.split_prob h.1
    infer_instance
  have s2 : SFinite seedLaw := by unfold seedLaw; infer_instance
  have me : Measurable fun q : ℝ × (Bool → Z) => q.2 s := (measurable_pi_apply s).comp measurable_snd
  have mp : Measurable fun q : ℝ × (Bool → Z) => Φ.path (q.2 s) a := (h.1.2.2.1.comp (h.2.2.2.2.1 a)).comp me
  have mm : Measurable fun q : ℝ × (Bool → Z) => Φ.marks (q.2 s) a 0 :=
    ((measurable_pi_apply 0).comp ((measurable_pi_apply a).comp h.2.2.2.2.2.1)).comp me
  have mG := toGiven_measurable bs
  have g1 : Measurable (Prod.map (toGiven bs) id : Raw _ × ℝ → Given N × ℝ) := mG.prodMap measurable_id
  have mc := mu.prodMk mm.aemeasurable
  have md := mc.prodMk mp.aemeasurable
  refine ⟨(put_measurable N).comp_aemeasurable ((mG.comp_aemeasurable mu).prodMk mm.aemeasurable |>.prodMk mp.aemeasurable),
    ⟨((pairFanLaw Φ).map (past Φ s a bs)).map (toGiven bs), inferInstance, ?_⟩,
    ⟨((pairFanLaw Φ).map fun q => (past Φ s a bs q, Φ.marks (q.2 s) a 0)).map (Prod.map (toGiven bs) id), inferInstance, ?_⟩⟩
  · have e : (fun q => (scaled Φ s a bs q).1) = Prod.map (toGiven bs) id ∘ fun q => (past Φ s a bs q, Φ.marks (q.2 s) a 0) := rfl
    rw [e, ← AEMeasurable.map_map_of_aemeasurable g1.aemeasurable mc]
    refine (c1.map g1).trans ?_
    rw [← Measure.map_prod_map _ _ mG measurable_id, Measure.map_id]
  · have g2 : Measurable (Prod.map (Prod.map (toGiven bs) id) id : (Raw _ × ℝ) × CornerPath → (Given N × ℝ) × CornerPath) :=
      g1.prodMap measurable_id
    have e : scaled Φ s a bs = (put N ∘ Prod.map (Prod.map (toGiven bs) id) id) ∘
        fun q => ((past Φ s a bs q, Φ.marks (q.2 s) a 0), Φ.path (q.2 s) a) := rfl
    rw [e, ← AEMeasurable.map_map_of_aemeasurable ((put_measurable N).comp g2).aemeasurable md]
    refine (c2.map ((put_measurable N).comp g2)).trans ?_
    rw [← Measure.map_map (put_measurable N) g2, ← Measure.map_prod_map _ _ g1 measurable_id, Measure.map_id]

end fan

/-! ## The limit -/

/-- The addresses which are read: the root, `A`, and the given ones. -/
def reads (A : S12.Address) {N : ℕ} (as : Fin N → S12.Address) : Fin (N + 2) → Bool × List ℕ :=
  Fin.cons (false, []) (Fin.cons (P661.sideOf A) fun i => P661.sideOf (as i))

/-- Everything of `BranchLaw` from the values at these addresses. -/
def arrange {N : ℕ} (e : P1679.Vals (N + 2)) : (Given N × ℝ) × S12.SidePath :=
  (((fun i => e i.succ.succ, P1153.tot (e 0).1 0, P1153.tot (e (Fin.succ 0)).1 0), (e (Fin.succ 0)).2), (e (Fin.succ 0)).1)

theorem arrange_measurable (N : ℕ) : Measurable (arrange (N := N)) := by
  have h : ∀ i, Measurable fun e : P1679.Vals (N + 2) => e i := fun i => measurable_pi_apply i
  exact (((measurable_pi_iff.2 fun i => h _).prodMk (((P1311.tot_measurable 0).comp (h _).fst).prodMk
    ((P1311.tot_measurable 0).comp (h _).fst))).prodMk (h _).snd).prodMk (h _).fst

theorem arrange_two (L : PrimaryLimit) (A : S12.Address) {N : ℕ} (as : Fin N → S12.Address) : arrange (two L (reads A as)) =
    ((given L A as, L.sources (Encodable.encode A)), pathAt L A) := by
  unfold arrange given two reads lims
  simp only [Fin.cons_succ, Fin.cons_zero, P661.sideAddress_sideOf, P1679.perimeter_path]
  rfl

theorem branch_of (hT : CriticalFK.S48.TreeExists) (hF : CriticalFK.S48.FanTheorem) (h1 : FanOthers) (h2 : TwoSides) : BranchLaw := by
  intro Ω _ p hp hm A N as hA
  obtain ⟨X, -⟩ := P1679.ext_of hT hF hp hm
  obtain ⟨t, ht, Y, _, y, ys, yp, yf, Ω', Z, _, _, T, Φ, h, h0, q, mq, lq, hy⟩ := P1679.free_exists hT hF p.scale X.pos X.scale
  have pp := X.prob
  obtain ⟨mu, mv, ac⟩ := two_ac X (bound_of h2 hp) ht ys yp yf (hy.mono fun _ h => h.1) (reads A as)
  obtain ⟨ms, ⟨μ₁, f1, c1⟩, μ₂, f2, c2⟩ := scaled_ac h1 h h0 (P661.sideOf A).1 (P661.sideOf A).2 (fun i => P661.sideOf (as i))
    fun i hi => hA i ⟨hi.1.symm, hi.2⟩
  have mA := arrange_measurable N
  -- the law of the pair of fans
  have ly : (y.law.map fun ω => two (y.limit ω) (reads A as)).map arrange =
      (pairFanLaw Φ).map (scaled Φ (P661.sideOf A).1 (P661.sideOf A).2 fun i => P661.sideOf (as i)) := by
    rw [← lq, AEMeasurable.map_map_of_aemeasurable mA.aemeasurable mv, AEMeasurable.map_map_of_aemeasurable (by rw [lq]; exact ms) mq.aemeasurable]
    refine Measure.map_congr ?_
    filter_upwards [hy] with ω ⟨_, hω⟩
    -- values at one address
    have val : ∀ B : S12.Address, pathAt (y.limit ω) B =
          P661.limPath (Φ.path ((q ω).2 (P661.sideOf B).1) (P661.sideOf B).2) ((q ω).1 * Φ.size ((q ω).2 (P661.sideOf B).1) (P661.sideOf B).2) ∧
        (y.limit ω).sources (Encodable.encode B) = Φ.marks ((q ω).2 (P661.sideOf B).1) (P661.sideOf B).2 0 ∧
        (y.limit ω).perimeter B = (q ω).1 * Φ.size ((q ω).2 (P661.sideOf B).1) (P661.sideOf B).2 := fun B => by
      have h5 := (hω (P661.sideOf B).1).2 (P661.sideOf B).2
      rw [P661.sideAddress_sideOf] at h5
      refine ⟨h5.1, h5.2.1, ?_⟩
      rw [P1679.perimeter_path, h5.1]
      change P661.limPath _ _ 0 0 + P661.limPath _ _ 0 1 = _
      rw [P661.limPath_start, h5.2.2, mul_one]
    simp only [Function.comp_apply]
    rw [arrange_two]
    refine Prod.ext (Prod.ext (Prod.ext (funext fun i => ?_) (Prod.ext ?_ (val A).2.2)) (val A).2.1) (val A).1
    · have h6 := P1679.sz_eq Φ ((q ω).2 (P661.sideOf (as i)).1) (P661.sideOf (as i)).2 (hω _).1 _ le_rfl
      rw [List.take_length] at h6
      change (pathAt _ _, _) = (toGiven _ _).1 i
      unfold toGiven past
      simp only [allPre_nm, Fin.val_last, List.take_length, Fin.val_castSucc]
      rw [h6]
      exact Prod.ext (val (as i)).1 (val (as i)).2.1
    · have h7 := (val []).2.2
      exact h7.trans (mul_one _)
  -- the law of the limit
  set F : Ω → (Given N × ℝ) × S12.SidePath := fun ω =>
    ((given (p.limit ω) A as, (p.limit ω).sources (Encodable.encode A)), pathAt (p.limit ω) A) with hF'
  have eF : F = arrange ∘ fun ω => two (p.limit ω) (reads A as) := funext fun ω => (arrange_two _ A as).symm
  have mF : AEMeasurable F p.law := by rw [eF]; exact mA.comp_aemeasurable mu
  have aF : p.law.map F ≪ (pairFanLaw Φ).map (scaled Φ (P661.sideOf A).1 (P661.sideOf A).2 fun i => P661.sideOf (as i)) := by
    rw [eF, ← AEMeasurable.map_map_of_aemeasurable mA.aemeasurable mu, ← ly]
    exact ac.map mA
  have l1 : (p.law.map F).map Prod.fst = p.law.map fun ω => (F ω).1 := AEMeasurable.map_map_of_aemeasurable measurable_fst.aemeasurable mF
  have l2 : (p.law.map fun ω => (F ω).1).map Prod.fst = p.law.map fun ω => (F ω).1.1 :=
    AEMeasurable.map_map_of_aemeasurable measurable_fst.aemeasurable mF.fst
  have s1 : SFinite (uniformSplitLaw 1) := by
    have := P488.split_prob h.1
    infer_instance
  have s2 : SFinite seedLaw := by unfold seedLaw; infer_instance
  refine ⟨mF.fst.fst, mF.fst.snd, mF.snd, ?_, ?_⟩
  · have a1 : (p.law.map fun ω => (F ω).1) ≪ μ₁.prod seedLaw := by
      rw [← l1]
      refine (aF.map measurable_fst).trans ?_
      rw [AEMeasurable.map_map_of_aemeasurable measurable_fst.aemeasurable ms]
      exact c1
    have a2 := P1679.ac_marginal_prod a1
    rw [l2] at a2
    exact a2
  · have a2 := P1679.ac_marginal (read_measurable N) (aF.trans c2)
    rw [l1] at a2
    exact a2

/-- **`P1682.Gap3`.** -/
theorem Gap3_of : CriticalFK.P1682.Gap3 := branch_of

end CriticalFK.P1735
#print axioms CriticalFK.P1735.Gap3_of
