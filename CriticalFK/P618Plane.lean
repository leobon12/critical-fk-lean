import CriticalFK.P618Walk
import CriticalFK.P618Readout
import CriticalFK.P606Within
import CriticalFK.P38MeshBound
import CriticalFK.S49Statements1

/-! P618: bounds for the loops around 0 in disks, and their transfer to the whole plane by `S49.E1_loops`. -/
set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology Metric TopologicalSpace IGBlueprint
open scoped ENNReal Classical

namespace CriticalFK.P618
open S10 P38
open ST3 (LoopCollection Loop Occurrence occurrenceLoop loopInterior)

/-- Weight of a loop. -/
def lw (L : Loop) : ℝ≥0∞ := ENNReal.ofReal (wt (S08.logRadius L))
/-- Restriction to loops which leave the disk of radius `ρ`. -/
def out (ρ : ℝ) (g : Loop → ℝ≥0∞) : Loop → ℝ≥0∞ := {L : Loop | L.trace ⊆ S43.disk ρ}ᶜ.indicator g
/-- Restriction to loops in the disk of radius `ρ`. -/
def ins (ρ : ℝ) (g : Loop → ℝ≥0∞) : Loop → ℝ≥0∞ := {L : Loop | L.trace ⊆ S43.disk ρ}.indicator g
/-- Crossing function of a loop. -/
def lp (L : Loop) : ℝ≥0∞ := psi tau (S08.logRadius L)

theorem measurable_lw : Measurable lw := (measurable_wt.comp P170.measurable_logRadius).ennreal_ofReal
theorem measurable_lp : Measurable lp := (measurable_psi tau).comp P170.measurable_logRadius
theorem measurableSet_in (ρ : ℝ) : MeasurableSet {L : Loop | L.trace ⊆ S43.disk ρ} := P606.measurableSet_trace_subset (P606.disk_isOpen ρ)

theorem Rel.inside {L : Loop} {W : Window} (h : Rel L W) {ρ ρ' : ℝ} (hρ : ρ < ρ') (hf : ¬ Far ρ W) : L.trace ⊆ S43.disk ρ' := by
  have h1 : points W ⊆ closedBall (0 : ℂ) ρ := fun z hz => mem_closedBall_zero_iff.2 (not_lt.1 fun h' => hf ⟨z, hz, h'⟩)
  have h2 : OnePoint.infty ∉ L.trace := infty_notMem h.bdd h.trace
  intro x hx
  induction x using OnePoint.rec with
  | infty => exact absurd hx h2
  | coe z =>
    have h3 : z ∈ frontier (points W) := by rw [← planeTrace_eq h.bdd h.trace]; exact hx
    refine ⟨z, ?_, rfl⟩
    exact closedBall_subset_ball hρ (closure_minimal h1 isClosed_closedBall (frontier_subset_closure h3))

/-- **Loops around 0 in round disks.** -/
theorem disk_bounds (h : S43.U6_1a) : ∃ C : ℝ≥0∞, C ≠ ⊤ ∧ ∀ R : ℝ, 0 < R → ∀ ν : ProbabilityMeasure LoopCollection,
    S43.IsNestedCLE4In (S43.disk R) ν → ∫⁻ Γ, Sm lw Γ ∂(ν : Measure LoopCollection) ≤ C ∧
      ∫⁻ Γ, Sm lw Γ ^ 2 ∂(ν : Measure LoopCollection) ≤ C ∧
      (∀ ρ : ℝ, 0 < ρ → ∫⁻ Γ, Sm (out ρ lw) Γ ∂(ν : Measure LoopCollection) ≤ C * ENNReal.ofReal ((ρ / 2) ^ (-bb))) ∧
      (1 ≤ R → ∫⁻ Γ, Sm lp Γ ∂(ν : Measure LoopCollection) ≤ 1 ∧
        1 ≤ psi tau (Real.log R) + ∫⁻ Γ, Sm lp Γ ∂(ν : Measure LoopCollection)) := by
  obtain ⟨C, hC, h1, h2, h3⟩ := walk_bounds h
  refine ⟨C, hC, fun R hR ν hν => ⟨?_, ?_, fun ρ hρ => ?_, fun hR1 => ⟨?_, ?_⟩⟩⟩
  · have := loops_le h hR hν measurable_lw measurable_G0 (fun L W hL => by unfold lw G0; rw [hL.log]) 1 (C := C)
      fun N => by simpa only [pow_one] using h1 N _ (good_round hR) 0
    simpa only [pow_one] using this
  · exact loops_le h hR hν measurable_lw measurable_G0 (fun L W hL => by unfold lw G0; rw [hL.log]) 2
      fun N => h2 N _ (good_round hR) 0
  · have := loops_le h hR hν (g := out ρ lw) (measurable_lw.indicator (measurableSet_in ρ).compl) (measurable_GF (ρ / 2)) (fun L W hL => by
      by_cases hf : Far (ρ / 2) W
      · rw [GF, if_pos hf, G0, ← hL.log]; exact indicator_le_self _ _ _
      · rw [show out ρ lw L = 0 from indicator_of_notMem (notMem_compl_iff.2 (show L.trace ⊆ S43.disk ρ from hL.inside (by linarith) hf)) _]; exact bot_le) 1
      fun N => by simpa only [pow_one] using h3 (ρ / 2) (by linarith) N R hR
    simpa only [pow_one] using this
  · have := loops_le h hR hν measurable_lp measurable_Psi (fun L W hL => by unfold lp Psi; rw [hL.log]) 1 (C := 1)
      fun N => by simpa only [pow_one] using (walk_cross h hR1).1 N
    simpa only [pow_one] using this
  · refine ENNReal.le_of_forall_pos_le_add fun ε hε _ => ?_
    obtain ⟨N, hN⟩ := (walk_cross h hR1).2 ε (ENNReal.coe_pos.2 hε)
    refine hN.trans ?_
    gcongr
    exact le_loops h hR hν measurable_lp (fun L W hL => by unfold lp Psi; rw [hL.log]) N

/-- The loops of the restricted collection. -/
theorem Sm_within (ρ : ℝ) {g : Loop → ℝ≥0∞} (hg : Measurable g) (Γ : LoopCollection) : Sm g (S49.within (S43.disk ρ) Γ) = Sm (ins ρ g) Γ := by
  have hA := measurableSet_in ρ
  have hg' := hg.indicator P170.measurableSet_surrounds
  have hi := (hg.indicator hA).indicator P170.measurableSet_surrounds
  have e : S08.loopCounting (S49.within (S43.disk ρ) Γ) = (S08.loopCounting Γ).restrict {L : Loop | L.trace ⊆ S43.disk ρ} := by
    ext B hB
    have h1 := P606.counting_within_apply (A := S43.disk ρ) Γ hB
    have h2 := P13.counting_apply Γ (hB.inter hA)
    rw [Measure.restrict_apply hB]
    refine h1.trans (Eq.trans ?_ h2.symm)
    congr 1
    funext L
    by_cases h3 : L.trace ⊆ S43.disk ρ <;> by_cases h4 : L ∈ B <;> simp [indicator, h3, h4]
  change ∑' i, ({L : Loop | S08.surroundsZero L}.indicator g) (occurrenceLoop i) =
    ∑' i, ({L : Loop | S08.surroundsZero L}.indicator ({L : Loop | L.trace ⊆ S43.disk ρ}.indicator g)) (occurrenceLoop i)
  rw [← P170.count_sum hg', ← P170.count_sum hi, e, ← lintegral_indicator hA]
  refine lintegral_congr fun L => ?_
  rw [indicator_indicator, indicator_indicator, inter_comm]

theorem Sm_mono {g g' : Loop → ℝ≥0∞} (h : ∀ L, g L ≤ g' L) (Γ : LoopCollection) : Sm g Γ ≤ Sm g' Γ :=
  ENNReal.tsum_le_tsum fun _ => indicator_le_indicator (h _)

theorem Sm_add (f g : Loop → ℝ≥0∞) (Γ : LoopCollection) : Sm (fun L => f L + g L) Γ = Sm f Γ + Sm g Γ := by
  unfold Sm
  rw [← ENNReal.tsum_add]
  refine tsum_congr fun i => ?_
  by_cases hi : occurrenceLoop i ∈ {L : Loop | S08.surroundsZero L}
  · simp only [indicator_of_mem hi]
  · simp only [indicator_of_notMem hi, add_zero]

theorem Sm_split (ρ : ℝ) (g : Loop → ℝ≥0∞) (Γ : LoopCollection) : Sm g Γ = Sm (ins ρ g) Γ + Sm (out ρ g) Γ := by
  rw [← Sm_add]
  congr 1
  funext L
  exact (congrFun (indicator_self_add_compl {L : Loop | L.trace ⊆ S43.disk ρ} g) L).symm

theorem Sm_smul (a : ℝ≥0∞) (g : Loop → ℝ≥0∞) (Γ : LoopCollection) : Sm (fun L => a * g L) Γ = a * Sm g Γ := by
  unfold Sm
  rw [← ENNReal.tsum_mul_left]
  refine tsum_congr fun i => ?_
  by_cases hi : occurrenceLoop i ∈ {L : Loop | S08.surroundsZero L}
  · rw [indicator_of_mem hi, indicator_of_mem hi]
  · rw [indicator_of_notMem hi, indicator_of_notMem hi, mul_zero]

/-- Existence of the disk laws. -/
theorem disk_exists (h : S43.U6_1a) {R : ℝ} (hR : 0 < R) : ∃ ν : ProbabilityMeasure LoopCollection, S43.IsNestedCLE4In (S43.disk R) ν :=
  ((NestedDisk_of h).1 (roundWindow R) (roundWindow_boundedDisk hR)).exists

/-- Truncated sums in a window have nearly the same mean in the plane and in a large disk. -/
theorem near_trunc (h : S43.U6_1a) (hE : S49.E1_loops) {g : Loop → ℝ≥0∞} (hg : Measurable g) (K : ℝ) (hK : 0 < K) (M : ℕ) (hM : 0 < M)
    {ε : ℝ} (hε : 0 < ε) (R₁ : ℝ) : ∃ R ≥ R₁, 1 ≤ R ∧ ∃ ν : ProbabilityMeasure LoopCollection, S43.IsNestedCLE4In (S43.disk R) ν ∧
      S41.Within (∫⁻ Γ, min (Sm (ins (Real.exp K) g) Γ) M ∂(ν : Measure LoopCollection))
        (∫⁻ Γ, min (Sm (ins (Real.exp K) g) Γ) M ∂S49.whole) ε := by
  have hM' : (0 : ℝ) < M := Nat.cast_pos.2 hM
  obtain ⟨R₀, -, hR₀⟩ := hE K (ε / M) hK (div_pos hε hM')
  set R := max (max R₀ R₁) 1 with hR
  have hR1 : 1 ≤ R := le_max_right _ _
  obtain ⟨ν, hν⟩ := disk_exists h (show 0 < R by linarith)
  have hmin : Measurable fun Γ => min (Sm g Γ) (M : ℝ≥0∞) := (measurable_Sm hg).min measurable_const
  have hM0 : (M : ℝ≥0∞) ≠ 0 := by exact_mod_cast hM.ne'
  have key := hR₀ R ((le_max_left _ _).trans (le_max_left _ _)) ν hν (fun Γ => (M : ℝ≥0∞)⁻¹ * min (Sm g Γ) M) (hmin.const_mul _) (fun Γ => by
    calc _ ≤ (M : ℝ≥0∞)⁻¹ * M := mul_le_mul_right (min_le_right _ _) _
      _ = 1 := ENNReal.inv_mul_cancel hM0 (ENNReal.natCast_ne_top M))
  simp only [Sm_within _ hg] at key
  have hmin' : Measurable fun Γ => min (Sm (ins (Real.exp K) g) Γ) (M : ℝ≥0∞) :=
    (measurable_Sm (hg.indicator (measurableSet_in _))).min measurable_const
  rw [lintegral_const_mul _ hmin', lintegral_const_mul _ hmin'] at key
  have scale : ∀ x y : ℝ≥0∞, (M : ℝ≥0∞)⁻¹ * x ≤ (M : ℝ≥0∞)⁻¹ * y + ENNReal.ofReal (ε / M) → x ≤ y + ENNReal.ofReal ε := fun x y hxy => by
    have h1 := mul_le_mul_right hxy (M : ℝ≥0∞)
    rw [mul_add, ← mul_assoc, ← mul_assoc, ENNReal.mul_inv_cancel hM0 (ENNReal.natCast_ne_top M), one_mul, one_mul] at h1
    refine h1.trans_eq ?_
    rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul hM'.le, mul_div_cancel₀ _ hM'.ne']
  exact ⟨R, (le_max_right _ _).trans (le_max_left _ _), hR1, ν, hν, scale _ _ key.1, scale _ _ key.2⟩

/-- No loop passes through `∞`. -/
def NoPole (Γ : LoopCollection) : Prop := ∀ i : Occurrence Γ, OnePoint.infty ∉ (occurrenceLoop i).trace

theorem in_disk {L : Loop} (hL : OnePoint.infty ∉ L.trace) : ∃ n : ℕ, L.trace ⊆ S43.disk (Real.exp ((n : ℝ) + 1)) := by
  have hc : IsCompact L.trace := (P170.trace_isClosed L).isCompact
  obtain ⟨n, hn⟩ := hc.elim_directed_cover (fun n : ℕ => S43.disk (Real.exp ((n : ℝ) + 1))) (fun n => P606.disk_isOpen _) (fun x hx => by
    induction x using OnePoint.rec with
    | infty => exact absurd hx hL
    | coe z =>
      obtain ⟨n, hn⟩ := exists_nat_ge ‖z‖
      refine mem_iUnion.2 ⟨n, z, mem_ball_zero_iff.2 ?_, rfl⟩
      have := Real.add_one_le_exp ((n : ℝ) + 1)
      linarith) (by
    refine Monotone.directed_le fun a b hab => image_mono (ball_subset_ball (Real.exp_le_exp.2 ?_))
    have : (a : ℝ) ≤ b := Nat.cast_le.2 hab
    linarith)
  exact ⟨n, hn⟩

/-- The sums in the windows exhaust the sum. -/
theorem Sm_sup {Γ : LoopCollection} (hΓ : NoPole Γ) (g : Loop → ℝ≥0∞) :
    Sm g Γ ≤ liminf (fun n : ℕ => min (Sm (ins (Real.exp ((n : ℝ) + 1)) g) Γ) n) atTop := by
  have h1 : Tendsto (fun n : ℕ => Sm (ins (Real.exp ((n : ℝ) + 1)) g) Γ) atTop (𝓝 (Sm g Γ)) := by
    have hmono : Monotone fun n : ℕ => Sm (ins (Real.exp ((n : ℝ) + 1)) g) Γ := fun a b hab => Sm_mono (fun L => by
      refine indicator_le_indicator_of_subset (fun L hL => hL.trans (image_mono (ball_subset_ball (Real.exp_le_exp.2 ?_)))) (fun _ => bot_le) L
      have : (a : ℝ) ≤ b := Nat.cast_le.2 hab
      linarith) Γ
    have e : Sm g Γ = ⨆ n : ℕ, Sm (ins (Real.exp ((n : ℝ) + 1)) g) Γ := by
      refine le_antisymm ?_ (iSup_le fun n => Sm_mono (fun L => indicator_le_self _ _ _) Γ)
      unfold Sm
      rw [ENNReal.tsum_eq_iSup_sum]
      refine iSup_le fun s => ?_
      choose N hN using fun i : Occurrence Γ => in_disk (hΓ i)
      refine le_trans (Finset.sum_le_sum fun i hi => ?_) ((ENNReal.sum_le_tsum s).trans
        (le_iSup (fun n : ℕ => ∑' i : Occurrence Γ, {L : Loop | S08.surroundsZero L}.indicator (ins (Real.exp ((n : ℝ) + 1)) g) (occurrenceLoop i)) (s.sup N)))
      have h2 : occurrenceLoop i ∈ {L : Loop | L.trace ⊆ S43.disk (Real.exp (((s.sup N : ℕ) : ℝ) + 1))} :=
        (hN i).trans (image_mono (ball_subset_ball (Real.exp_le_exp.2 (by
          have : (N i : ℝ) ≤ (s.sup N : ℕ) := Nat.cast_le.2 (Finset.le_sup hi)
          linarith))))
      by_cases h3 : occurrenceLoop i ∈ {L : Loop | S08.surroundsZero L}
      · rw [indicator_of_mem h3, indicator_of_mem h3]
        exact (indicator_of_mem h2 g).ge
      · rw [indicator_of_notMem h3]; exact bot_le
    rw [e]
    exact tendsto_atTop_iSup hmono
  have h2 : Tendsto (fun n : ℕ => min (Sm (ins (Real.exp ((n : ℝ) + 1)) g) Γ) (n : ℝ≥0∞)) atTop (𝓝 (min (Sm g Γ) ⊤)) :=
    h1.min ENNReal.tendsto_nat_nhds_top
  rw [min_eq_left le_top] at h2
  exact h2.liminf_eq.ge

/-- **Upper bounds pass to the plane.** -/
theorem plane_le (h : S43.U6_1a) (hE : S49.E1_loops) (hp : ∀ᵐ Γ ∂S49.whole, NoPole Γ) {g : Loop → ℝ≥0∞} (hg : Measurable g) {B : ℝ≥0∞}
    (hB : ∀ R : ℝ, 1 ≤ R → ∀ ν : ProbabilityMeasure LoopCollection, S43.IsNestedCLE4In (S43.disk R) ν →
      ∫⁻ Γ, Sm g Γ ∂(ν : Measure LoopCollection) ≤ B) : ∫⁻ Γ, Sm g Γ ∂S49.whole ≤ B := by
  have hm : ∀ n : ℕ, Measurable fun Γ => min (Sm (ins (Real.exp ((n : ℝ) + 1)) g) Γ) (n : ℝ≥0∞) := fun n =>
    (measurable_Sm (hg.indicator (measurableSet_in _))).min measurable_const
  have key : ∀ n : ℕ, ∫⁻ Γ, min (Sm (ins (Real.exp ((n : ℝ) + 1)) g) Γ) (n : ℝ≥0∞) ∂S49.whole ≤ B := fun n => by
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp
    refine ENNReal.le_of_forall_pos_le_add fun ε hε _ => ?_
    obtain ⟨R, -, hR1, ν, hν, hW⟩ := near_trunc h hE hg ((n : ℝ) + 1) (by positivity) n hn (NNReal.coe_pos.2 hε) 1
    refine hW.2.trans ?_
    rw [ENNReal.ofReal_coe_nnreal]
    gcongr
    refine le_trans (lintegral_mono fun Γ => ?_) (hB R hR1 ν hν)
    exact (min_le_left _ _).trans (Sm_mono (fun L => indicator_le_self _ _ _) Γ)
  calc _ ≤ ∫⁻ Γ, liminf (fun n : ℕ => min (Sm (ins (Real.exp ((n : ℝ) + 1)) g) Γ) (n : ℝ≥0∞)) atTop ∂S49.whole :=
        lintegral_mono_ae (hp.mono fun Γ hΓ => Sm_sup hΓ g)
    _ ≤ _ := lintegral_liminf_le hm
    _ ≤ B := liminf_le_of_le (by isBoundedDefault) fun b hb => by
        obtain ⟨n, hn⟩ := hb.exists
        exact hn.trans (key n)

#print axioms disk_bounds
#print axioms plane_le
end CriticalFK.P618
