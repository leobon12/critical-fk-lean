import CriticalFK.P1050Outline

set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory IGBlueprint MoT
open scoped ENNReal Classical
namespace CriticalFK.P1050
open S49 ST3 P719 P890

/-- A single null envelope transfers an arbitrary a.e. perimeter predicate. -/
theorem cell_ae {R : Reader} (law : RoundLaw R) {Q : ℝ → Prop}
    (hQ : ∀ᵐ l ∂volume.restrict (Ioi (0 : ℝ)), Q l) :
    ∀ᵐ x ∂S44.duoLaw, ∀ s σ v, S44.cell s x σ = some v → Q (total v.duo.1) := by
  have hN : volume {l : ℝ | 0 < l ∧ ¬ Q l} = 0 := by
    have h := (ae_restrict_iff' measurableSet_Ioi).1 hQ
    simpa only [ae_iff, mem_Ioi, not_forall, not_imp, exists_prop] using h
  obtain ⟨N, hsub, hmeas, hzero⟩ := exists_measurable_superset_of_null hN
  filter_upwards [law.null_lengths N hmeas hzero, law.lengths] with x hx hl
  intro s σ v hv
  by_contra h
  exact hx s σ v hv (hsub ⟨(hl.2.2 s σ v hv).2, h⟩)

theorem at_nil (s : Side) : At s [] = ∅ := by
  ext p
  simp [At, S44.cell]

theorem root_split (reach : E2_reach) (F : MDuo → ℝ≥0∞) :
    (∫⁻ p, F p ∂markedLaw) ≤ ∑' j : Side × List ℕ, ∫⁻ p in At j.1 j.2, F p ∂markedLaw := by
  have hfull : (⋃ j : Side × List ℕ, At j.1 j.2) =ᵐ[markedLaw] univ := by
    filter_upwards [reach] with p hp
    obtain ⟨j, hj, _⟩ := hp.2
    apply propext
    simp only [mem_iUnion, mem_univ, iff_true]
    exact ⟨j, hj⟩
  simpa only [Measure.restrict_congr_set hfull, Measure.restrict_univ] using
    (lintegral_iUnion_le (μ := markedLaw) (fun j : Side × List ℕ => At j.1 j.2) F)

/-- Propagation preserves the window and lowers the depth on an even cell. -/
theorem failure_descends {R : Reader} {P : PField → Loop → Prop}
    (prop : Propagates R P) (n : ℕ) (a b : ℝ) :
    ∀ᵐ p ∂markedLaw, ∀ s σ, p ∈ At s σ → view R p ∈ failure P n a b →
      view R (content s σ p) ∈ failure P n a b ∧
      (Even σ.length → ∃ m, n = m + 1 ∧
        view R (content s σ p) ∈ failure P m a b) := by
  filter_upwards [prop] with p hp
  intro s σ hAt hbad
  obtain ⟨hb, i, hi, hn, ha, hP⟩ := hbad
  obtain ⟨hmass, hloops⟩ := hp s σ hAt
  obtain hgood | ⟨j, hj, hdep, hstrict, harea, himp⟩ := hloops i hi
  · exact (hP hgood).elim
  have hmass' := hmass.trans hb
  have harea' := ha.trans_eq harea.symm
  have hnot := fun h => hP (himp h)
  refine ⟨⟨hmass', j, hj, hdep.trans hn, harea', hnot⟩, ?_⟩
  intro heven
  have hlt := (hstrict heven).trans_le hn
  cases n with
  | zero => exact (not_lt_of_ge bot_le hlt).elim
  | succ m =>
    refine ⟨m, rfl, hmass', j, hj, ?_, harea', hnot⟩
    exact ENat.lt_natCast_add_one_iff.mp (by simpa only [Nat.cast_add, Nat.cast_one] using hlt)

/-- The cell identity can use the a.e. square bound even without cell measurability. -/
theorem cell_failure_bound {R : Reader} {P : PField → Loop → Prop}
    (law : RoundLaw R) (ext : FailureLaws R P)
    (n : ℕ) {a b : ℝ} (ha : 0 < a) (hab : a < b)
    (C : ℝ≥0∞) (hB : Bound P n a b C)
    (s : Side) (σ : List ℕ) (hσ : σ ≠ []) (f : ℝ → ℝ≥0∞) (hf : Measurable f) :
    (∫⁻ p in At s σ, f (total p.1.1) *
      (failure P n a b).indicator (fun _ => 1) (view R (content s σ p)) ∂markedLaw) ≤
    ∫⁻ x, C * (f (total x.1) *
      (S44.cell s x σ).elim 0 (fun v => wholeLen v.duo ^ 2)) ∂S44.duoLaw := by
  rw [ext.cells n a b ha hab s σ hσ f hf]
  apply lintegral_mono_ae
  filter_upwards [cell_ae law hB, law.lengths] with x hx hl
  cases hc : S44.cell s x σ with
  | none => simp
  | some v =>
    simp only [Option.elim_some]
    have hv := hx s σ v hc
    have he := (hl.2.2 s σ v hc).1
    rw [he, ← ENNReal.ofReal_pow (le_of_lt (hl.2.2 s σ v hc).2)]
    calc f (total x.1) * badMass P n a b (total v.duo.1) ≤
        f (total x.1) * (C * ENNReal.ofReal (total v.duo.1 ^ 2)) := mul_le_mul' le_rfl hv
      _ = _ := by ac_rfl

end CriticalFK.P1050
#print axioms CriticalFK.P1050.cell_failure_bound
