import CriticalFK.P610Along

/-! P610: conditional independence of the terminal cell from the retained path. -/
set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint MoT
open scoped ENNReal Classical
namespace CriticalFK.P610
open P467 S41 S44

structure End (μ : Measure Duo) (s : Side) (σ : List ℕ) where
  D : Type
  space : MeasurableSpace D
  data : Duo → D
  mdata : Measurable data
  lp : D → LP
  mlp : Measurable lp
  elp : ∀ x, lp (data x) = (mc s σ x).map (fun p => (p.1, sideLens 2 p.2.1))
  ci : CI μ data (fun _ : Unit => fun x => (mc s σ x).map Prod.snd)
    (fun _ d => ko 2 (heights (cellValue s σ.length) (cellValue s σ.length)) (lp d))
  root : D → (Ix → LP)
  mroot : Measurable root
  eroot : ∀ x, root (data x) = DD 1 x
  read : (ℕ × Side × ℕ) → D → Option (ℝ × Option Duo)
  mread : ∀ i, Measurable (read i)
  eread : ∀ x i, read i (data x) = off s σ i x

attribute [instance] End.space

def terminalRecord (s : Side) (i : Side × ℕ)
    (d : ((Side × ℕ) → LP) × ({j : Side × ℕ // j ≠ (s, 0)} → Option Duo)) :
    Option (ℝ × Option Duo) :=
  if i.1 = s then (d.1 i).map (fun p => (p.1, none)) else record (s, 0) i d

theorem measurable_terminalRecord (s : Side) (i : Side × ℕ) : Measurable (terminalRecord s i) := by
  unfold terminalRecord
  split
  · exact (measurable_omap (measurable_fst.prodMk measurable_const)).comp
      ((measurable_pi_apply i).comp measurable_fst)
  · exact measurable_record _ _

theorem terminalRecord_eq (s : Side) (i : Side × ℕ) (r : Side × ℕ → Option (ℝ × Duo)) :
    terminalRecord s i ((fun j => (r j).map (fun p => (p.1, sideLens 2 p.2.1))),
      fun j => (r j.val).map Prod.snd) = (r i).map (fun p => (p.1, if i.1 = s then none else some p.2)) := by
  unfold terminalRecord
  split
  · simp only [ite_true]
    cases r i <;> rfl
  · rename_i hi
    rw [record_eq]
    have hn : i ≠ (s, 0) := fun e => hi (congrArg Prod.fst e)
    simp only [hi, hn, ite_false]

theorem off_last (s : Side) {σ : List ℕ} (hσ : σ ≠ []) (q : Side × ℕ) (x : Duo) :
    off s σ (σ.length, q) x = (splitRow s σ q x).map (fun p => (p.1, if q.1 = s then none else some p.2)) := by
  have hn : σ.length ≠ 0 := fun e => hσ (List.length_eq_zero_iff.1 e)
  simp only [off, lt_self_iff_false, ite_false, Nat.sub_self, List.drop_zero, hn,
    S49.OnPath, splitRow]
  cases mb s σ x <;> rfl

theorem end_along {μ : Measure Duo} [IsFiniteMeasure μ]
    (c1 : S41.C1) (c2 : S41.C2) (hμ : μ ≪ duoLaw)
    {s : Side} {σ : List ℕ} (hσ : σ ≠ []) (a : Along μ s σ) : Nonempty (End μ s σ) := by
  let b : Ix := (s, true, σ)
  let q : Side × ℕ := (s, 0)
  let D := (a.D × (Side → Lns)) × ({j : Side × ℕ // j ≠ q} → Option Duo)
  let data : Duo → D := fun x => ((a.data x, lam' b (RR b x)), fun j => re b j.val (RR b x))
  have md : Measurable data := (a.mdata.prodMk ((measurable_lam' b).comp (measurable_RR b))).prodMk
    (measurable_pi_iff.2 fun j => (measurable_re b j.val).comp (measurable_RR b))
  let lp : D → LP := fun d => d.1.2 s 0
  have ml : Measurable lp := (measurable_pi_apply 0).comp ((measurable_pi_apply s).comp measurable_fst.snd)
  have er : ∀ x, re b q (RR b x) = (mc s σ x).map Prod.snd := by
    intro x
    rw [re, rr_splitRow s σ q x]
    rfl
  have el : ∀ x, lp (data x) = (mc s σ x).map (fun p => (p.1, sideLens 2 p.2.1)) := by
    intro x
    change (rr b (RR b x) s 0).map _ = _
    rw [rr_splitRow s σ q x]
    rfl
  have hc := freeze (a.mdata.prodMk ((measurable_lam' b).comp (measurable_RR b)))
    (fun j => (measurable_re b j).comp (measurable_RR b))
    (fun j => (measurable_kq b j).comp measurable_snd)
    (fun j l => (measure_univ (μ := kq b j l.2)).le) (along_split c1 c2 hμ hσ a) q
  have ec : CI μ data (fun _ : Unit => fun x => (mc s σ x).map Prod.snd)
      (fun _ d => ko 2 (heights (cellValue s σ.length) (cellValue s σ.length)) (lp d)) := by
    simpa only [Function.comp_def, er, kq, Wq, Sq, childData, b, q, ite_true] using hc
  let rd : (ℕ × Side × ℕ) → D → Option (ℝ × Option Duo) := fun i d =>
    if i.1 < σ.length then a.read i d.1.1 else if i.1 = σ.length then
      terminalRecord s i.2 ((fun j => d.1.2 j.1 j.2), d.2) else none
  have mr : ∀ i, Measurable (rd i) := by
    intro i
    unfold rd
    split
    · exact (a.mread i).comp measurable_fst.fst
    · split
      · exact (measurable_terminalRecord s i.2).comp
          ((measurable_pi_iff.2 fun j => (measurable_pi_apply j.2).comp
            ((measurable_pi_apply j.1).comp measurable_fst.snd)).prodMk measurable_snd)
      · exact measurable_const
  refine ⟨⟨D, inferInstance, data, md, lp, ml, el, ec,
    (fun d => a.root d.1.1), a.mroot.comp measurable_fst.fst, a.eroot, rd, mr, ?_⟩⟩
  intro x i
  by_cases hi : i.1 < σ.length
  · exact (ite_eq_left hi).trans (a.eread x i hi)
  · change (if _ then _ else _) = _
    rw [ite_eq_right hi]
    by_cases he : i.1 = σ.length
    · rw [ite_eq_left he]
      have ee : ((fun j : Side × ℕ => lam' b (RR b x) j.1 j.2),
          fun j : {j : Side × ℕ // j ≠ q} => re b j.val (RR b x)) =
          ((fun j => (splitRow s σ j x).map (fun p => (p.1, sideLens 2 p.2.1))),
          fun j => (splitRow s σ j.val x).map Prod.snd) := by
        congr 1 <;> funext j <;> simp only [lam', lnsD, RawChain.map, re, b, rr_splitRow]
      change terminalRecord s i.2 _ = _
      rw [ee, terminalRecord_eq]
      have ei : i = (σ.length, i.2) := Prod.ext he rfl
      conv_rhs => rw [ei, off_last s hσ]
    · rw [ite_eq_right he]
      exact (ite_eq_left (show σ.length < i.1 by omega)).symm

theorem along_exists {μ : Measure Duo} [IsFiniteMeasure μ]
    (c1 : S41.C1) (c2 : S41.C2) (hμ : μ ≪ duoLaw)
    (hc : CI μ (DD 1) (fun j : {j // Act 1 j} => RR j.1) fun j => ks j.1)
    (s : Side) {σ : List ℕ} (hσ : σ ≠ []) : Nonempty (Along μ s σ) := by
  induction σ with
  | nil => exact False.elim (hσ rfl)
  | cons k σ ih =>
    by_cases he : σ = []
    · subst σ
      exact along_one hc s k
    · exact (ih he).elim (along_cons c1 c2 hμ he · k)

theorem end_exists (c1 : S41.C1) (c2 : S41.C2) (s : Side) {σ : List ℕ} (hσ : σ ≠ []) :
    Nonempty (End duoLaw s σ) := by
  obtain ⟨w, mw, hw, hf⟩ := exists_w
  let f : Duo → ℝ≥0∞ := fun x => w (sideLens 2 x.1)
  have mf : Measurable f := mw.comp (measurable_sl.comp measurable_fst)
  let μ := duoLaw.withDensity f
  have : IsFiniteMeasure μ := isFiniteMeasure_withDensity hf.ne
  have hμ : μ ≪ duoLaw := withDensity_absolutelyContinuous _ _
  have hc := CI.weight (measurable_wl mw) (measurable_DD 1)
    (fun j : {j // Act 1 j} => measurable_RR j.val) (fun j => measurable_ks j.val) (root_ci c1)
  have hc' : CI μ (DD 1) (fun j : {j // Act 1 j} => RR j.val) (fun j => ks j.val) := by
    simpa only [wl_DD] using hc
  obtain ⟨a⟩ := along_exists c1 c2 hμ hc' s hσ
  obtain ⟨b⟩ := end_along c1 c2 hμ hσ a
  have hc2 := CI.weight (w := fun d => (wl w (b.root d))⁻¹)
    ((measurable_wl mw).comp b.mroot).inv b.mdata
    (fun _ : Unit => (measurable_omap measurable_snd).comp (measurable_mc s σ))
    (fun _ => (measurable_ko _ _).comp b.mlp) b.ci
  simp only [b.eroot, wl_DD] at hc2
  have em : μ.withDensity (fun x => (w (sideLens 2 x.1))⁻¹) = duoLaw :=
    withDensity_inv_same mf (Eventually.of_forall fun x => (hw _).1) (Eventually.of_forall fun x => (hw _).2)
  rw [em] at hc2
  exact ⟨⟨b.D, b.space, b.data, b.mdata, b.lp, b.mlp, b.elp, hc2,
    b.root, b.mroot, b.eroot, b.read, b.mread, b.eread⟩⟩

end CriticalFK.P610

#print axioms CriticalFK.P610.end_exists
