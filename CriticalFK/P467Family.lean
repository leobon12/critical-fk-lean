import CriticalFK.P467Second
import CriticalFK.P467Nest
import CriticalFK.P467First
import CriticalFK.P452Exist
import CriticalFK.P435Masses
import CriticalFK.P281Disk
import CriticalFK.P280Exponent
import CriticalFK.S42Glue
import CriticalFK.P459Law

/-! P467, part 29: **`S44.Q14_family`**: the nested lengths are a recursive family with the kernels `Q`, `B` of S42. -/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint MoT
open scoped ENNReal NNReal Classical
namespace CriticalFK.P467
open S41 S44

variable {x : Duo}

/-! ## The nested lengths in the words of the pieces -/

theorem TreeOK.root (h : TreeOK x) (s : Side) : NodeOK s 0 x := h s [] (0, x) rfl

theorem rows_eq (h : TreeOK x) {s : Side} {σ : List ℕ} {v : ℝ × Duo} (hv : mb s σ x = some v) :
    (nestLens s x).row σ = chn s (lnsD (row (if σ = [] then s else s.opp) s.opp (v.2, nodeLine s σ.length v.2.2))) := by
  rw [← lo_cons hv, nest_ns h s]
  funext k
  show ns _ s (k :: σ) = _
  rw [ns, ite_eq_right (List.cons_ne_nil k σ)]; rfl

theorem mk_row (h : TreeOK x) {s : Side} {σ : List ℕ} {v : ℝ × Duo} (hv : mb s σ x = some v) : Chain.mk ((nestLens s x).row σ) = YY s σ.length v.2 := by
  have e : (if σ = [] then s else s.opp) = if σ.length = 0 then s else s.opp := by cases σ <;> simp
  rw [rows_eq h hv, e]; rfl

theorem nest_mb (h : TreeOK x) (s : Side) {σ : List ℕ} (hσ : σ ≠ []) : nestLens s x σ = (mb s σ x).map fun v => (v.1, pr s (sideLens 2 v.2.1)) := by
  rw [nest_ns h s, ns, ite_eq_right hσ, lo_bead]; cases mb s σ x <;> rfl

theorem trunk_tot (h : TreeOK x) (s : Side) : trunkLen s x = totL s.opp fun k => lo (s, true, [k]) x := by
  unfold totL trunkLen
  refine tsum_congr fun k => ?_
  have hb := bead_mb h s [k]
  beta_reduce
  rw [lo_bead, ← hb]
  cases hv : bead s x [k] with
  | none => rfl
  | some v =>
    rw [hv] at hb
    exact len_co (h s [k] (nd v) hb.symm).g0 s.opp

theorem tot_free {s t t' : Side} {h : HField} {c : Curve} (hc : c ∈ Gc) (h1 : Cut.side 2 s (h, c) ∈ T0 t) (h2 : Cut.side 2 s (h, c) ∈ T0 t') (a : Side) :
    totL a (lns (can t (Cut.side 2 s (h, c)))) = totL a (lns (can t' (Cut.side 2 s (h, c)))) := by
  rw [side_dt hc h 0] at h1 h2 ⊢; rw [tot_can h1, tot_can h2]

/-- **The trunk has the same length on both sides.** -/
theorem trunk_eq (h : TreeOK x) : trunkLen .right x = trunkLen .left x := by
  have a := h.root .left
  have b := h.root .right
  have r1 : lnsD (row .right .left (x, nodeLine .right 0 x.2)) = lns (can .left (Cut.side 2 .right (x.1, nodeLine .right 0 x.2))) := row_lns b.gc (b.side .right)
  have rr : lnsD (row .right .right (x, nodeLine .left 0 x.2)) = lns (can .right (Cut.side 2 .right (x.1, nodeLine .left 0 x.2))) := row_lns a.gc (a.side .right)
  have t1 : totL .right (lnsD (row .left .right (x, nodeLine .left 0 x.2))) = totL .left (lnsD (row .right .right (x, nodeLine .left 0 x.2))) := a.tot.2
  have en : nodeLine .left 0 x.2 = nodeLine .right 0 x.2 := by rw [node_zero, node_zero]
  have e1 : trunkLen .right x = totL .left (lnsD (row .right .left (x, nodeLine .right 0 x.2))) := by
    rw [trunk_tot h, lo_cons (s := .right) (σ := []) (v := (0, x)) rfl]; rfl
  have e2 : trunkLen .left x = totL .right (lnsD (row .left .right (x, nodeLine .left 0 x.2))) := by
    rw [trunk_tot h, lo_cons (s := .left) (σ := []) (v := (0, x)) rfl]; rfl
  have a' := a.side .right
  rw [en] at a'
  rw [e1, e2, t1, r1, rr, en]
  exact tot_free b.gc (b.side .right) a' .left

theorem canonical (h : TreeOK x) (s : Side) : S42.Canonical (nestLens s x) := by
  refine ⟨⟨_, by unfold nestLens; exact ite_eq_left rfl⟩, fun σ k p hp => ?_⟩
  cases hv : mb s σ x with
  | none =>
    have : mb s (k :: σ) x = none := by show (mb s σ x).bind _ = none; rw [hv]; rfl
    rw [nest_mb h s (List.cons_ne_nil k σ), this] at hp; simp at hp
  | some v =>
    have ok := h s σ v hv
    have e := rows_eq h hv
    have hT := ok.side (if σ = [] then s else s.opp)
    rw [row_lns ok.gc hT] at e
    rw [side_dt ok.gc v.2.1 0] at e hT
    have hp' : (nestLens s x).row σ k = some p := hp
    rw [e] at hp' ⊢
    obtain ⟨h1, h2⟩ := can_canon s hT hp'
    refine ⟨h1, fun j hj => ?_⟩
    obtain ⟨q, hq, hl⟩ := h2 j hj
    exact ⟨q, (congrFun e j).trans hq, hl⟩

/-- Outer lengths and trunk length, read from the data. -/
def aT (l : Ix → LP) : (S07.Side → ℝ) × ℝ :=
  (fun i => (totL (ofSide7 i) fun k => l (ofSide7 i, true, [k])).toReal, (totL .right fun k => l (.left, true, [k])).toReal)

theorem measurable_aT : Measurable aT := by
  have m0 : ∀ s : Side, Measurable fun l : Ix → LP => fun k : ℕ => l (s, true, [k]) := fun s => measurable_pi_iff.2 fun k => measurable_pi_apply _
  exact (measurable_pi_iff.2 fun i => ((measurable_totL _).comp (m0 _)).ennreal_toReal).prodMk ((measurable_totL _).comp (m0 _)).ennreal_toReal

theorem aT_eq (h : TreeOK x) : ((fun i => (len 2 (ofSide7 i) x.1).toReal, (trunkLen .left x).toReal) : (S07.Side → ℝ) × ℝ) = aT fun j => lo j x := by
  refine Prod.ext (funext fun i => ?_) ?_
  · show _ = (totL (ofSide7 i) fun k => lo (ofSide7 i, true, [k]) x).toReal
    rw [lo_cons (s := ofSide7 i) (σ := []) (v := (0, x)) rfl]
    exact congrArg ENNReal.toReal ((h.root (ofSide7 i)).tot.1 (ofSide7 i)).symm
  · show (trunkLen .left x).toReal = _
    rw [trunk_tot h]; rfl

theorem aT_DD {n : ℕ} (hn : n ≠ 0) : aT (DD n x) = aT fun j => lo j x := by
  have e : ∀ s k, DD n x (s, true, [k]) = lo (s, true, [k]) x := fun s k =>
    ite_eq_left (by simp only [Vis, ite_true, List.length_singleton]; exact Nat.one_le_iff_ne_zero.2 hn)
  simp only [aT, e]

/-! ## The first level -/

variable {Q B : ℝ × ℝ → Measure (Chain (ℝ × ℝ))}

theorem tl_row (h : TreeOK x) (s : Side) : tl (Chain.mk ((nestLens s x).row [])) = ((len 2 s x.1).toReal, (trunkLen s x).toReal) := by
  rw [tl_mk, S42.lens, rows_eq h (v := (0, x)) rfl, outer_chn, trunk_chn, trunk_tot h, lo_cons (s := s) (σ := []) (v := (0, x)) rfl]
  exact Prod.ext (congrArg ENNReal.toReal ((h.root s).tot.1 s)) rfl

theorem mk_root (h : TreeOK x) (s : Side) : Chain.mk ((nestLens s x).row []) = phi s (Cut.side 2 s (x.1, S44.line x.2)) := by
  have := YY_phi (h.root s)
  rw [node_zero, ite_eq_left rfl] at this
  exact (mk_row h (v := (0, x)) rfl).trans this

theorem fam_root (c1 : CriticalFK.S41.C1) (c2 : CriticalFK.S41.C2) (hQ : S42.IsChainKernel n1 n3 Q) :
    ∃ c : ℝ≥0∞, 0 < c ∧ c < ⊤ ∧ ∀ (G : (S07.Side → ℝ) × ℝ → ℝ≥0∞) (F : S07.Side → Chain (ℝ × ℝ) → ℝ≥0∞), Measurable G → (∀ i, Measurable (F i)) →
    ∫⁻ x, G (fun i => (len 2 (ofSide7 i) x.1).toReal, (trunkLen .left x).toReal) * ∏ i, F i (Chain.mk ((nestLens (ofSide7 i) x).row [])) ∂duoLaw =
      c * ∫⁻ x in univ.pi fun _ : S07.Side => Ioi (0 : ℝ), ∫⁻ t in Ioi 0, G (x, t) * ∏ i, (n1 (x i) t * ∫⁻ y, F i y ∂Q (x i, t)) := by
  have hF : Force (-1) := Or.inr rfl
  obtain ⟨mL, e, -⟩ := line_cond hF hF
  have e0 : (lineData (-1) (-1)).law = gffLaw hWin (fun _ => 0) := by rw [← const_law]; unfold lineData; norm_num
  have h2 := c1.1
  unfold Q6_law at h2
  rw [trunkLaw_two, ← e, e0] at h2
  have mL' : Measurable S44.line := mL
  obtain ⟨hm, c, c0, c1', hc⟩ := h2
  refine ⟨c, c0, c1', fun G F mG mF => ?_⟩
  let J : (ℝ × ℝ) × (ℝ × ℝ) → ℝ≥0∞ := fun q => G (P459.both (q.2.1, q.1.1), q.1.2)
  have mJ : Measurable J := mG.comp ((P459.measurable_both.comp (measurable_snd.fst.prodMk measurable_fst.fst)).prodMk measurable_fst.snd)
  let Ω : Chain (Bead 2) × Chain (Bead 2) → ℝ≥0∞ := fun q => J (tl (phi .left q.1), tl (phi .right q.2)) * (F .right (phi .left q.1) * F .left (phi .right q.2))
  have p1 : Measurable fun q : Chain (Bead 2) × Chain (Bead 2) => phi .left q.1 := (measurable_phi _).comp measurable_fst
  have p2 : Measurable fun q : Chain (Bead 2) × Chain (Bead 2) => phi .right q.2 := (measurable_phi _).comp measurable_snd
  have mΩ : Measurable Ω := (mJ.comp ((measurable_tl.comp p1).prodMk (measurable_tl.comp p2))).mul (((mF _).comp p1).mul ((mF _).comp p2))
  have e1 : ∫⁻ x, G (fun i => (len 2 (ofSide7 i) x.1).toReal, (trunkLen .left x).toReal) * ∏ i, F i (Chain.mk ((nestLens (ofSide7 i) x).row [])) ∂duoLaw =
      ∫⁻ x, Ω (Cut.sides 2 (x.1, S44.line x.2)) ∂duoLaw := by
    have ok : ∀ᵐ x ∂duoLaw, TreeOK x := tree_ok c1 c2
    refine lintegral_congr_ae (ok.mono fun x hx => ?_)
    have a1 : Ω (Cut.sides 2 (x.1, S44.line x.2)) = J (tl (Chain.mk ((nestLens .left x).row [])), tl (Chain.mk ((nestLens .right x).row []))) *
        (F .right (Chain.mk ((nestLens .left x).row [])) * F .left (Chain.mk ((nestLens .right x).row []))) := by
      rw [mk_root hx, mk_root hx]; rfl
    have a2 : (fun i => (len 2 (ofSide7 i) x.1).toReal) = P459.both ((len 2 .right x.1).toReal, (len 2 .left x.1).toReal) := by funext i; cases i <;> rfl
    simp only
    rw [a1, tl_row hx, tl_row hx, P459.prod_side, a2, mul_comm (F .right _)]; rfl
  have e2 : ∫⁻ x, Ω (Cut.sides 2 (x.1, S44.line x.2)) ∂duoLaw = ∫⁻ q, Ω (Cut.sides 2 q) ∂D2.prod ((gffLaw hWin fun _ => 0).map (graphPath 4 (Word.adjacent (-1) (-1)))) := by
    have e : duoLaw.map (Prod.map id S44.line) = D2.prod ((gffLaw hWin fun _ => 0).map (graphPath 4 (Word.adjacent (-1) (-1)))) := by
      unfold duoLaw; rw [← Measure.map_prod_map _ _ measurable_id mL', Measure.map_id]; rfl
    have hm' := mΩ.comp_aemeasurable hm
    rw [← e] at hm' ⊢
    exact (lintegral_map' hm' (measurable_id.prodMap mL').aemeasurable).symm
  rw [e1, e2, hc Ω mΩ]
  congr 1
  refine (root_two hQ mJ (mF .right) (mF .left)).trans ?_
  let W : (S07.Side → ℝ) × ℝ → ℝ≥0∞ := fun z => G z * ∏ i, (n1 (z.1 i) z.2 * ∫⁻ y, F i y ∂Q (z.1 i, z.2))
  have mi : ∀ i, Measurable fun z : (S07.Side → ℝ) × ℝ => Pf Q (F i) (z.1 i, z.2) := fun i =>
    (measurable_Pf hQ (mF i)).comp (((measurable_pi_apply i).comp measurable_fst).prodMk measurable_snd)
  have mW : Measurable W := mG.mul (Finset.measurable_fun_prod _ fun i _ => mi i)
  refine Eq.trans ?_ (P459.lintegral_side (f := fun x => ∫⁻ t in Ioi 0, W (x, t)) mW.lintegral_prod_right').symm
  have mW2 : Measurable fun z : (ℝ × ℝ) × ℝ => W (P459.both z.1, z.2) := mW.comp ((P459.measurable_both.comp measurable_fst).prodMk measurable_snd)
  refine Eq.trans ?_ (lintegral_lintegral_swap (f := fun (p : ℝ × ℝ) (t : ℝ) => W (P459.both p, t)) mW2.aemeasurable).symm
  refine lintegral_congr fun t => ?_
  refine Eq.trans ?_ (lintegral_prod (fun p : ℝ × ℝ => W (P459.both p, t)) (mW2.comp measurable_prodMk_right).aemeasurable).symm
  refine lintegral_congr fun b => lintegral_congr fun a => ?_
  show G (P459.both (b, a), t) * (Pf Q (F .right) (a, t) * Pf Q (F .left) (b, t)) = G (P459.both (b, a), t) * ∏ i, _
  rw [P459.prod_side, mul_comm (Pf Q (F .right) (a, t))]; rfl

/-! ## The next levels -/

theorem side7_of (i : S07.Side) : side7 (ofSide7 i) = i := by cases i <;> rfl
theorem RR_bead (s : Side) (σ : List ℕ) (x : Duo) : RR (s, true, σ) x = (mb s σ x).map Prod.snd := by simp [RR, mv0]

theorem fam_step (c1 : CriticalFK.S41.C1) (c2 : CriticalFK.S41.C2) {c : ℝ} (M : S42.Masses n1 n3 c) (hQ : S42.IsChainKernel n1 n3 Q) (hB : S42.IsBeadKernel n3 B)
    (n : ℕ) (S : Finset (S07.Side × List ℕ)) (hS : ∀ j ∈ S, j.2.length = n + 1) (f : S07.Side × List ℕ → Chain (ℝ × ℝ) → ℝ≥0∞)
    (G : ((S07.Side → ℝ) × ℝ) × (S07.Side → S42.Nest) → ℝ≥0∞) (mf : ∀ j, Measurable (f j)) (mG : Measurable G) :
    ∫⁻ x, G ((fun i => (len 2 (ofSide7 i) x.1).toReal, (trunkLen .left x).toReal), fun i => (nestLens (ofSide7 i) x).upToLevel (n + 1)) *
        ∏ j ∈ S, (nestLens (ofSide7 j.1) x j.2).elim 1 (fun _ => f j (Chain.mk ((nestLens (ofSide7 j.1) x).row j.2))) ∂duoLaw =
      ∫⁻ x, G ((fun i => (len 2 (ofSide7 i) x.1).toReal, (trunkLen .left x).toReal), fun i => (nestLens (ofSide7 i) x).upToLevel (n + 1)) *
        ∏ j ∈ S, (nestLens (ofSide7 j.1) x j.2).elim 1 (fun p => ∫⁻ y, f j y ∂B p.2) ∂duoLaw := by
  let ι : S07.Side × List ℕ → Side × List ℕ := fun j => (ofSide7 j.1, j.2)
  have iι : Function.Injective ι := fun a b h => by
    have h1 : ofSide7 a.1 = ofSide7 b.1 := congrArg Prod.fst h
    exact Prod.ext (by rw [← side7_of a.1, h1, side7_of]) (Prod.ext_iff.1 h).2
  have hA : ∀ j ∈ S, Act (n + 1) (ofSide7 j.1, true, j.2) := fun j hj => by simp only [Act, ite_true]; exact hS j hj
  obtain ⟨T, hT⟩ := prod_split (n := n + 1) (S := S.image ι) (S' := ∅)
    (fun j hj => by obtain ⟨a, ha, rfl⟩ := Finset.mem_image.1 hj; exact hA a ha) fun j hj => absurd hj (Finset.notMem_empty j)
  have hT' : ∀ C : Ix → ℝ≥0∞, ∏ i ∈ T, C i.1 = ∏ j ∈ S, C (ofSide7 j.1, true, j.2) := fun C => by
    rw [hT C, Finset.prod_empty, mul_one, Finset.prod_image fun a _ b _ h => iι h]
  let F1 : Ix → Option Duo → ℝ≥0∞ := fun i o => o.elim 1 fun y => f (side7 i.1, i.2.2) (YY i.1 (n + 1) y)
  have mF1 : ∀ i, Measurable (F1 i) := fun i => meas_elim (o := fun o : Option Duo => o) (c := fun _ => (1 : ℝ≥0∞)) (f := fun q => f (side7 i.1, i.2.2) (YY i.1 (n + 1) q.1))
    measurable_id measurable_const ((mf _).comp ((measurable_YY _ _).comp measurable_fst))
  let g : (Ix → LP) → ℝ≥0∞ := fun l => G (aT l, fun i => (ns l (ofSide7 i)).upToLevel (n + 1))
  have mg : Measurable g := mG.comp (measurable_aT.prodMk (measurable_pi_iff.2 fun i => (measurable_up _).comp (measurable_ns _)))
  have L := levs c1 c2 n.succ_ne_zero
  have h := L.ci T (fun i => F1 i.1) g mg fun i => mF1 i.1
  unfold Test at h
  have t1 : ∀ x, ∏ i ∈ T, F1 i.1 (RR i.1 x) = _ := fun x => hT' fun i => F1 i (RR i x)
  have t2 : ∀ x, ∏ i ∈ T, ∫⁻ y, F1 i.1 y ∂ks i.1 (DD (n + 1) x) = _ := fun x => hT' fun i => ∫⁻ y, F1 i y ∂ks i (DD (n + 1) x)
  simp only [t1, t2] at h
  have hk : ∀ᵐ x ∂duoLaw, ∀ j ∈ S, ∫⁻ y, F1 (ofSide7 j.1, true, j.2) y ∂ks (ofSide7 j.1, true, j.2) (DD (n + 1) x) =
      (RR (ofSide7 j.1, true, j.2) x).elim 1 fun y => ∫⁻ z, f j z ∂B (pr (ofSide7 j.1) (sideLens 2 y.1)) := by
    refine (ae_ball_iff (Finset.countable_toSet S)).2 fun j hj => ?_
    have hker : ∀ᵐ p ∂rho (Wt (ofSide7 j.1, true, j.2)), ∫⁻ y, F1 (ofSide7 j.1, true, j.2) (some y) ∂kd (Wt (ofSide7 j.1, true, j.2)) (St (ofSide7 j.1, true, j.2)) p =
        ∫⁻ z, f j z ∂B (pr (ofSide7 j.1) p) := by
      have a1 : Wt (ofSide7 j.1, true, j.2) = 3 := by simp [Wt]
      have a2 : St (ofSide7 j.1, true, j.2) = beadData (ofSide7 j.1) (n + 1) := by simp [St, hS j hj]
      have a3 : ∀ y, F1 (ofSide7 j.1, true, j.2) (some y) = f j (YY (ofSide7 j.1) (n + 1) y) := fun y => by
        show f (side7 (ofSide7 j.1), j.2) _ = _; rw [side7_of]
      rw [a1, a2]; simp only [a3]
      exact chain_ker c2 M hQ hB (ofSide7 j.1) n.succ_ne_zero (mf j)
    filter_upwards [L.av' (hA j hj) hker] with x hx
    rw [ks_act (hA j hj)]
    rcases lo_RR (ofSide7 j.1, true, j.2) x with ⟨e1, e2⟩ | ⟨u, y, e1, e2⟩
    · rw [e2, ko_none _ _ (mF1 _), e1]; rfl
    · rw [e2, ko_some _ _ (mF1 _), e1, hx y e1]; rfl
  have ok : ∀ᵐ x ∂duoLaw, TreeOK x := tree_ok c1 c2
  have eG : ∀ x, TreeOK x → G ((fun i => (len 2 (ofSide7 i) x.1).toReal, (trunkLen .left x).toReal), fun i => (nestLens (ofSide7 i) x).upToLevel (n + 1)) = g (DD (n + 1) x) := fun x hx => by
    simp only [g]
    rw [aT_eq hx, aT_DD n.succ_ne_zero]
    congr 2
    funext i
    rw [ns_DD x _ le_rfl n.succ_ne_zero, nest_ns hx]
  have hne : ∀ j ∈ S, j.2 ≠ [] := fun j hj e => by have := hS j hj; rw [e] at this; simp at this
  refine Eq.trans (lintegral_congr_ae (ok.mono fun x hx => ?_)) (h.trans (lintegral_congr_ae ((ok.and hk).mono fun x hx => ?_)))
  · simp only
    rw [eG x hx]
    congr 1
    refine Finset.prod_congr rfl fun j hj => ?_
    rw [nest_mb hx _ (hne j hj), RR_bead]
    cases hv : mb (ofSide7 j.1) j.2 x with
    | none => rfl
    | some v =>
      show f j _ = f (side7 (ofSide7 j.1), j.2) (YY (ofSide7 j.1) (n + 1) v.2)
      rw [mk_row hx hv, side7_of, hS j hj]
  · simp only
    rw [eG x hx.1]
    congr 1
    refine Finset.prod_congr rfl fun j hj => ?_
    rw [hx.2 j hj, nest_mb hx.1 _ (hne j hj), RR_bead]
    cases mb (ofSide7 j.1) j.2 x <;> rfl

/-- **The nested lengths are a recursive family.** -/
theorem Q14_family_of (c2 : CriticalFK.S41.C2) : CriticalFK.S44.Q14_family := by
  have c1 := c1_holds
  obtain ⟨c, M⟩ := S42.masses_of P280.Q3_density_of (P280.Q3_exponent_of P434.q3_chain)
    (P435.C2_masses_of c2 P434.q3_lengths P280.Q3_density_of (P281.Q3_disk_of P149.local_chaos) P434.q3_chain P291.Cut_totals_of)
  obtain ⟨Q, B, hQ, hB⟩ := P452.Q10_exist_of _ _ c M
  have ok : ∀ᵐ x ∂duoLaw, TreeOK x := tree_ok c1 c2
  refine ⟨c, Q, B, M, hQ, hB, ⟨?_, ?_, ?_, fam_root c1 c2 hQ, fam_step c1 c2 M hQ hB⟩, ok.mono fun x h => ⟨trunk_eq h, canonical h⟩⟩
  · have mlo : Measurable fun x : Duo => fun j => lo j x := measurable_pi_iff.2 measurable_lo
    refine ⟨fun x => (aT fun j => lo j x, fun i => ns (fun j => lo j x) (ofSide7 i)), (measurable_aT.comp mlo).prodMk
      (measurable_pi_iff.2 fun i => (measurable_ns _).comp mlo), ok.mono fun x h => ?_⟩
    exact Prod.ext (aT_eq h) (funext fun i => nest_ns h _)
  · refine ok.mono fun x h i => ?_
    have e : trunkLen (ofSide7 i) x = trunkLen .left x := by cases i; exacts [trunk_eq h, rfl]
    show nestLens (ofSide7 i) x [] = _
    unfold nestLens
    rw [ite_eq_left rfl, e]
  · refine ok.mono fun x h i σ k hσ => ?_
    have hn : σ ≠ [] := fun e => by rw [e] at hσ; unfold nestLens at hσ; rw [ite_eq_left rfl] at hσ; exact absurd hσ (by simp)
    rw [nest_mb h _ hn, Option.map_eq_none_iff] at hσ
    rw [nest_mb h _ (List.cons_ne_nil k σ)]
    have : mb (ofSide7 i) (k :: σ) x = none := by show (mb (ofSide7 i) σ x).bind _ = none; rw [hσ]; rfl
    rw [this]; rfl

end CriticalFK.P467
