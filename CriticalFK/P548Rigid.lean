import CriticalFK.P548DetRead
import CriticalFK.P366Lower

/-! P548: rigidity at one sample is a statement about the profiles of the tests inside the chart. -/
noncomputable section
open Set MeasureTheory Filter Topology IGBlueprint
open scoped ENNReal NNReal Classical
namespace CriticalFK.P548
open I01

/-- Both comparisons with the factor C, read from the profiles. -/
def Reads (O : Window) (C : ℝ≥0) (d : P02.Distance O) (v : Prof) : Prop := UpperRead O d C v ∧ LowerRead O d C v

theorem reads_of_rigid {s : Stages} {T : ℕ → ℝ} (hT : ∀ j, 0 < T j) (hs : FineWalks s) {Q : WalkChart}
    {d' : P02.Distance Q.1} (hd' : P02.IsLocalLengthMetric d') {c : ℝ≥0} (hc : 0 < c)
    (hU : S17.UpperAt (det s T Q) d' c ()) (hL : S17.LowerAt (det s T Q) d' c ())
    {O : Window} (hO : (O : Set ℂ) ⊆ Q.1) (hOc : IsCompact (closure (O : Set ℂ))) {d : P02.Distance O}
    (hd : ∀ x y : O, P02.internalDistance d' {z | z.1 ∈ (O : Set ℂ)} ⟨x, hO x.2⟩ ⟨y, hO y.2⟩ = d (x, y)) :
    Reads O c d (prof s T) := by
  refine ⟨fun n _ hpl γ hn hf hγ => ?_, lower_read hT hs hd' hc hL hO hOc hd⟩
  let γ' : C(unitInterval, Q.1) := ⟨fun t => ⟨γ t, hO (γ t).2⟩, by fun_prop⟩
  have hle : P02.curveLength d' γ' ≤ P02.curveLength d γ := by
    refine iSup_mono fun m => iSup_mono fun t => iSup_mono fun _ => iSup_mono fun _ => iSup_mono fun _ =>
      Finset.sum_le_sum fun i _ => ?_
    rw [← hd]
    exact P366.dist_le_internal d' _ _ _
  have h := upper_read hU (n := n) hpl (γ := γ') (by
    obtain ⟨a, b, hab⟩ := hn
    exact ⟨a, b, fun h => hab (Subtype.ext (show (γ a : ℂ) = γ b from congrArg (fun z : Q.1 => (z : ℂ)) h))⟩) (hle.trans_lt hf) hγ
  exact h.trans (mul_le_mul_right hle _)

theorem rigid_of_reads {s : Stages} {T : ℕ → ℝ} (hT : ∀ j, 0 < T j) (hs : FineWalks s) {q : WalkChart}
    {d : P02.Distance q.1} {C : ℝ≥0} (h : Reads q.1 C d (prof s T)) :
    S17.UpperAt (det s T q) d C () ∧ S17.LowerAt (det s T q) d C () :=
  ⟨upperAt_of_read hT hs h.1, lowerAt_of_read h.2⟩

/-- A constant added to the field changes the factor. -/
theorem Reads.scale {O : Window} {C : ℝ≥0} {d e : P02.Distance O} {v : Prof} {a : ℝ≥0} (ha : 0 < a)
    (h : ∀ x y, e (x, y) = (a : ℝ≥0∞) * d (x, y)) (hr : Reads O (C * a) d v) : Reads O C e v := by
  have ha0 : (a : ℝ≥0∞) ≠ 0 := by exact_mod_cast ha.ne'
  have hlen : ∀ γ : C(unitInterval, O), P02.curveLength e γ = a * P02.curveLength d γ := fun γ => by
    unfold P02.curveLength
    simp only [ENNReal.mul_iSup]
    refine iSup_congr fun m => iSup_congr fun t => iSup_congr fun _ => iSup_congr fun _ => iSup_congr fun _ => ?_
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => h _ _
  refine ⟨fun n hn hpl γ hγ hf hac => ?_, fun n hn hl k => ?_⟩
  · rw [hlen] at hf ⊢
    have hf' : P02.curveLength d γ < ∞ := lt_top_iff_ne_top.2 fun hh => by
      rw [hh, ENNReal.mul_top ha0] at hf; exact lt_irrefl _ hf
    have := hr.1 n hn hpl γ hγ hf' hac
    rwa [ENNReal.coe_mul, mul_assoc] at this
  · have := hr.2 n hn hl k
    refine le_trans (le_of_eq ?_) this
    have hp : portDistance O e n k hl = a * portDistance O d n k hl := by
      unfold portDistance
      simp only [ENNReal.mul_iInf_of_ne ha0 ENNReal.coe_ne_top]
      exact iInf_congr fun x => iInf_congr fun _ => iInf_congr fun y => iInf_congr fun _ => h x y
    rw [hp, ENNReal.coe_mul, mul_assoc]

end CriticalFK.P548
