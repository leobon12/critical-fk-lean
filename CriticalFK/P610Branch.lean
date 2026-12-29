import CriticalFK.P610Freeze
import CriticalFK.P610Off

/-! P610: splitting one selected branch while retaining the other branches. -/
set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint MoT
open scoped ENNReal Classical
namespace CriticalFK.P610
open P467 S41 S44

theorem refine_one {Ω L L' Y Y' J : Type} [MeasurableSpace Ω] [MeasurableSpace L]
    [MeasurableSpace L'] [MeasurableSpace Y] [MeasurableSpace Y']
    {μ : Measure Ω} [IsFiniteMeasure μ] {Λ : Ω → L} {R : Ω → Y} {κ : L → Measure Y}
    (mΛ : Measurable Λ) (mR : Measurable R) (mκ : Measurable κ)
    (h : CI μ Λ (fun _ : Unit => R) (fun _ => κ))
    {lam : Y → L'} {r : J → Y → Y'} {κ' : J → L' → Measure Y'}
    (ml : Measurable lam) (mr : ∀ j, Measurable (r j)) (mk : ∀ j, Measurable (κ' j))
    (hp : ∀ j l, κ' j l univ ≤ 1)
    (ht : ∀ S F g, Measurable g → (∀ j, Measurable (F j)) →
      ∀ᵐ ω ∂μ, Test (κ (Λ ω)) lam r κ' S F g) :
    CI μ (fun ω => (Λ ω, lam (R ω))) (fun j ω => r j (R ω)) (fun j l => κ' j l.2) := by
  have H := CI.comp mΛ (fun _ : Unit => mR) (fun _ => mκ) h
    (lam := fun _ => lam) (r := fun _ => r) (κ' := fun _ => κ')
    (fun _ => ml) (fun _ => mr) (fun _ => mk) (fun _ => hp) (fun _ => ht)
  exact H.sub (φ := fun j => ((), j)) (fun _ _ h => (Prod.mk.inj h).2)
    (p := fun l => (l.1, l.2 ())) (measurable_fst.prodMk ((measurable_pi_apply ()).comp measurable_snd))
    (fun _ => Eventually.of_forall fun _ => rfl)

def record {I : Type} (a i : I) (d : (I → LP) × ({j : I // j ≠ a} → Option Duo)) :
    Option (ℝ × Option Duo) := (d.1 i).map fun p =>
      (p.1, if h : i = a then none else d.2 ⟨i, h⟩)

theorem measurable_record {I : Type} (a i : I) : Measurable (record a i) := by
  unfold record
  by_cases h : i = a
  · simp only [h, dite_true]
    exact (measurable_omap (measurable_fst.prodMk measurable_const)).comp
      ((measurable_pi_apply _).comp measurable_fst)
  · simp only [h, dite_false]
    have H := meas_elim (o := fun d : (I → LP) × ({j : I // j ≠ a} → Option Duo) => d.1 i)
      (c := fun _ => none) (f := fun q => some (q.1.1, q.2.2 ⟨i, h⟩))
      ((measurable_pi_apply i).comp measurable_fst) measurable_const
      (measurable_some.comp (measurable_fst.fst.prodMk ((measurable_pi_apply _).comp measurable_snd.snd)))
    convert H using 1
    funext d
    cases d.1 i <;> rfl

theorem record_eq {I : Type} (a i : I) (r : I → Option (ℝ × Duo)) :
    record a i ((fun j => (r j).map fun p => (p.1, sideLens 2 p.2.1)),
      fun j => (r j.1).map Prod.snd) = (r i).map (fun p => (p.1, if i = a then none else some p.2)) := by
  unfold record
  by_cases hi : i = a
  · subst i
    simp only [dite_true, ite_true]
    cases r a <;> rfl
  · simp only [hi, dite_false, ite_false]
    cases r i <;> rfl

theorem off_cons_lt (s : Side) (k : ℕ) (σ : List ℕ) (i : ℕ × Side × ℕ) (hi : i.1 < σ.length) (x : Duo) :
    off s (k :: σ) i x = off s σ i x := by
  have h1 : ¬ σ.length < i.1 := by omega
  have h2 : ¬ (k :: σ).length < i.1 := by simp only [List.length_cons]; omega
  have hd : (k :: σ).drop ((k :: σ).length - i.1) = σ.drop (σ.length - i.1) := by
    have hn : (k :: σ).length - i.1 = (σ.length - i.1) + 1 := by simp only [List.length_cons]; omega
    rw [hn, List.drop_succ_cons]
  have ho : S49.OnPath s (k :: σ) i.1 i.2.1 i.2.2 ↔ S49.OnPath s σ i.1 i.2.1 i.2.2 := by
    have hn : (k :: σ).length - 1 - i.1 = (σ.length - 1 - i.1) + 1 := by simp only [List.length_cons]; omega
    have hlt : i.1 < (k :: σ).length := by simp only [List.length_cons]; omega
    simp only [S49.OnPath, hi, hlt, ite_true, hn, List.getElem?_cons_succ]
  simp only [off, h1, h2, ite_false, hd, ho]

def splitRow (s : Side) (σ : List ℕ) (q : Side × ℕ) (x : Duo) : Option (ℝ × Duo) :=
  (mb s σ x).bind fun v => row q.1 s.opp (v.2, nodeLine s σ.length v.2.2) q.2

theorem rr_splitRow (s : Side) (σ : List ℕ) (q : Side × ℕ) (x : Duo) :
    rr (s, true, σ) (RR (s, true, σ) x) q.1 q.2 = splitRow s σ q x := by
  simp only [RR, mv0, ite_true, rr, splitRow]
  cases mb s σ x <;> rfl

theorem re_cons (s : Side) {σ : List ℕ} (hσ : σ ≠ []) (k : ℕ) (x : Duo) :
    re (s, true, σ) (s.opp, k) (RR (s, true, σ) x) = RR (s, true, k :: σ) x := by
  rw [re, rr_splitRow]
  simp only [RR, mv0, ite_true, mb, hσ, ite_false, splitRow]

theorem lam_cons (s : Side) {σ : List ℕ} (hσ : σ ≠ []) (k : ℕ) (x : Duo) :
    lam' (s, true, σ) (RR (s, true, σ) x) s.opp k = lo (s, true, k :: σ) x := by
  change (rr (s, true, σ) (RR (s, true, σ) x) s.opp k).map _ = _
  rw [rr_splitRow s σ (s.opp, k) x]
  simp only [lo, mv0, ite_true, mb, hσ, ite_false, splitRow]

theorem off_cons_last (s : Side) {σ : List ℕ} (hσ : σ ≠ []) (k : ℕ) (q : Side × ℕ) (x : Duo) :
    off s (k :: σ) (σ.length, q) x = (splitRow s σ q x).map
      (fun p => (p.1, if q = (s.opp, k) then none else some p.2)) := by
  have hn : σ.length ≠ 0 := (fun e => hσ (List.length_eq_zero_iff.1 e))
  have hp : S49.OnPath s (k :: σ) σ.length q.1 q.2 ↔ q = (s.opp, k) := by
    simp [S49.OnPath, hn, Prod.ext_iff, eq_comm]
  have hlt : ¬ σ.length + 1 < σ.length := by omega
  have hd : σ.length + 1 - σ.length = 1 := by omega
  simp only [off, List.length_cons, hlt, hd,
    List.drop_succ_cons, List.drop_zero, hn, ite_false, hp]
  unfold splitRow
  cases mb s σ x <;> rfl

end CriticalFK.P610
