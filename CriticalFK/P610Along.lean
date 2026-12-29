import CriticalFK.P610Branch

/-! P610: conditioning successively along a branch, retaining every sibling. -/
set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint MoT
open scoped ENNReal Classical
namespace CriticalFK.P610
open P467 S41 S44

structure Along (μ : Measure Duo) (s : Side) (σ : List ℕ) where
  D : Type
  space : MeasurableSpace D
  data : Duo → D
  mdata : Measurable data
  lp : D → LP
  mlp : Measurable lp
  elp : ∀ x, lp (data x) = lo (s, true, σ) x
  ci : CI μ data (fun _ : Unit => RR (s, true, σ))
    (fun _ d => ko 3 (beadData s σ.length) (lp d))
  root : D → (Ix → LP)
  mroot : Measurable root
  eroot : ∀ x, root (data x) = DD 1 x
  read : (ℕ × Side × ℕ) → D → Option (ℝ × Option Duo)
  mread : ∀ i, Measurable (read i)
  eread : ∀ x i, i.1 < σ.length → read i (data x) = off s σ i x

attribute [instance] Along.space

def rootIx (q : Side × ℕ) : {j : Ix // Act 1 j} := ⟨(q.1, true, [q.2]), by simp [Act]⟩

theorem rootIx_inj : Function.Injective rootIx := by
  intro a b h
  have e := congrArg Subtype.val h
  simpa [rootIx, Prod.ext_iff] using e

theorem rootRR (q : Side × ℕ) (x : Duo) :
    RR (rootIx q).val x = (row q.1 q.1.opp (x, line x.2) q.2).map Prod.snd := by
  change (mb q.1 [q.2] x).map Prod.snd = _
  rw [mb_one]

theorem rootLP (q : Side × ℕ) (x : Duo) :
    DD 1 x (rootIx q).val = (row q.1 q.1.opp (x, line x.2) q.2).map
      (fun p => (p.1, sideLens 2 p.2.1)) := by
  rw [DD_act (rootIx q).property]
  change (mb q.1 [q.2] x).map _ = _
  rw [mb_one]

theorem rootRecord (s : Side) (k : ℕ) (x : Duo) (i : ℕ × Side × ℕ) (hn : i.1 = 0) :
    record (rootIx (s, k)) (rootIx i.2)
      ((fun j => DD 1 x j.val), fun j => RR j.val.val x) = off s [k] i x := by
  have e : ∀ j : {j : Ix // Act 1 j},
      DD 1 x j.val = (mv0 j.val x).map (fun p => (p.1, sideLens 2 p.2.1)) := fun j => DD_act j.property x
  simp only [e, RR]
  rw [record_eq]
  have ei : rootIx i.2 = rootIx (s, k) ↔ i.2 = (s, k) := rootIx_inj.eq_iff
  have er : mv0 (rootIx i.2).val x = row i.2.1 i.2.1.opp (x, line x.2) i.2.2 := mb_one _ _ _
  rw [er]
  simp only [off, hn, List.length_singleton, Nat.not_lt_zero, ite_false, Nat.sub_zero,
    List.drop_length, mb, Option.bind_some, ite_true, node_zero]
  simp [ei, S49.OnPath, Prod.ext_iff, eq_comm, mb]

theorem along_one {μ : Measure Duo} [IsFiniteMeasure μ]
    (h : CI μ (DD 1) (fun j : {j // Act 1 j} => RR j.1) fun j => ks j.1)
    (s : Side) (k : ℕ) : Nonempty (Along μ s [k]) := by
  let a := rootIx (s, k)
  let D := (Ix → LP) × ({j : {j : Ix // Act 1 j} // j ≠ a} → Option Duo)
  let data : Duo → D := fun x => (DD 1 x, fun j => RR j.val.val x)
  let rd : (ℕ × Side × ℕ) → D → Option (ℝ × Option Duo) := fun i d =>
    record a (rootIx i.2) ((fun j => d.1 j.val), d.2)
  have mr : ∀ i, Measurable (rd i) := fun i => (measurable_record a _).comp
    ((measurable_pi_iff.2 fun j => (measurable_pi_apply j.val).comp measurable_fst).prodMk measurable_snd)
  have hc := freeze (measurable_DD 1) (fun j : {j // Act 1 j} => measurable_RR j.val)
    (fun j => measurable_ks j.val) (fun j l => by unfold ks; exact measure_univ.le) h a
  refine ⟨⟨D, inferInstance, data, (measurable_DD 1).prodMk
    (measurable_pi_iff.2 fun j => measurable_RR j.val.val),
    (fun d => d.1 a.val), (measurable_pi_apply _).comp measurable_fst,
    (fun x => DD_act a.property x), hc, Prod.fst, measurable_fst, (fun _ => rfl), rd, mr, ?_⟩⟩
  intro x i hi
  exact rootRecord s k x i (by simpa using hi)

theorem along_split {μ : Measure Duo} [IsFiniteMeasure μ]
    (c1 : S41.C1) (c2 : S41.C2) (hμ : μ ≪ duoLaw)
    {s : Side} {σ : List ℕ} (hσ : σ ≠ []) (a : Along μ s σ) :
    CI μ (fun x => (a.data x, lam' (s, true, σ) (RR (s, true, σ) x)))
      (fun q x => re (s, true, σ) q (RR (s, true, σ) x))
      (fun q d => kq (s, true, σ) q d.2) := by
  have hn : σ.length ≠ 0 := fun e => hσ (List.length_eq_zero_iff.1 e)
  have ha : Act σ.length (s, true, σ) := by simp [Act]
  refine refine_one a.mdata (measurable_RR _) ((measurable_ko _ _).comp a.mlp)
    a.ci (measurable_lam' _) (measurable_re _) (measurable_kq _)
    (fun q l => measure_univ.le) ?_
  intro S F g mg mF
  filter_upwards [hμ.ae_le (test_at (levs c1 c2 hn) c2 hn ha S F g mg mF)] with x hx
  simpa only [Function.comp_def, ks_act ha, a.elp, Wt, St, ite_true] using hx

theorem along_cons {μ : Measure Duo} [IsFiniteMeasure μ]
    (c1 : S41.C1) (c2 : S41.C2) (hμ : μ ≪ duoLaw)
    {s : Side} {σ : List ℕ} (hσ : σ ≠ []) (a : Along μ s σ) (k : ℕ) :
    Nonempty (Along μ s (k :: σ)) := by
  let b : Ix := (s, true, σ)
  let q : Side × ℕ := (s.opp, k)
  let D := (a.D × (Side → Lns)) × ({j : Side × ℕ // j ≠ q} → Option Duo)
  let data : Duo → D := fun x => ((a.data x, lam' b (RR b x)), fun j => re b j.val (RR b x))
  have md : Measurable data := (a.mdata.prodMk ((measurable_lam' b).comp (measurable_RR b))).prodMk
    (measurable_pi_iff.2 fun j => (measurable_re b j.val).comp (measurable_RR b))
  let lp : D → LP := fun d => d.1.2 q.1 q.2
  have ml : Measurable lp := (measurable_pi_apply q.2).comp ((measurable_pi_apply q.1).comp measurable_fst.snd)
  have el : ∀ x, lp (data x) = lo (s, true, k :: σ) x := lam_cons s hσ k
  have hc := freeze (a.mdata.prodMk ((measurable_lam' b).comp (measurable_RR b)))
    (fun j => (measurable_re b j).comp (measurable_RR b))
    (fun j => (measurable_kq b j).comp measurable_snd)
    (fun j l => (measure_univ (μ := kq b j l.2)).le) (along_split c1 c2 hμ hσ a) q
  have key : s.opp ≠ s := by cases s <;> decide
  have ec : CI μ data (fun _ : Unit => RR (s, true, k :: σ))
      (fun _ d => ko 3 (beadData s (k :: σ).length) (lp d)) := by
    simpa only [Function.comp_def, b, q, re_cons s hσ k, kq, Wq, Sq, childData, ite_true, key, ite_false,
      List.length_cons] using hc
  let rd : (ℕ × Side × ℕ) → D → Option (ℝ × Option Duo) := fun i d =>
    if i.1 < σ.length then a.read i d.1.1 else
      record q i.2 ((fun j => d.1.2 j.1 j.2), d.2)
  have mr : ∀ i, Measurable (rd i) := by
    intro i
    unfold rd
    split
    · exact (a.mread i).comp measurable_fst.fst
    · exact (measurable_record q i.2).comp
        ((measurable_pi_iff.2 fun j => (measurable_pi_apply j.2).comp
          ((measurable_pi_apply j.1).comp measurable_fst.snd)).prodMk measurable_snd)
  refine ⟨⟨D, inferInstance, data, md, lp, ml, el, ec,
    (fun d => a.root d.1.1), a.mroot.comp measurable_fst.fst, a.eroot,
    rd, mr, ?_⟩⟩
  intro x i hi
  by_cases hl : i.1 < σ.length
  · change (if _ then _ else _) = _
    rw [if_pos hl, a.eread x i hl, off_cons_lt s k σ i hl]
  · have he : i.1 = σ.length := by simp only [List.length_cons] at hi; omega
    change (if _ then _ else _) = _
    rw [if_neg hl]
    have ee : ((fun j : Side × ℕ => (lam' b (RR b x)) j.1 j.2),
        fun j : {j : Side × ℕ // j ≠ q} => re b j.val (RR b x)) =
        ((fun j => (splitRow s σ j x).map (fun p => (p.1, sideLens 2 p.2.1))),
        fun j => (splitRow s σ j.val x).map Prod.snd) := by
      congr 1 <;> funext j <;> simp only [lam', lnsD, RawChain.map, re, b, rr_splitRow]
    change record q i.2 _ = _
    rw [ee, record_eq]
    have ei : i = (σ.length, i.2) := Prod.ext he rfl
    conv_rhs => rw [ei, off_cons_last s hσ k]
    congr 1
    funext p
    simp only [q]
    split_ifs <;> rfl

end CriticalFK.P610
