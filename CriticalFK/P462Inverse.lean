import CriticalFK.P462Capacity
import CriticalFK.P462Lem

/-! P462, 10: the change to capacity time and the driver are Borel functions of the path. A pair (inverse time change, driver) gives a
path; this map is Borel and injective on a Borel subset of a Polish space (`Cap.unique`), so its inverse is Borel (Lusin, Souslin). -/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped ENNReal NNReal Classical
namespace CriticalFK.P462
open S44 MoT.S29N0

abbrev Pol : Type := C(ℝ≥0, ℝ≥0) × C(ℝ≥0, ℝ)

abbrev dt (n : ℕ) : ℝ≥0 := TopologicalSpace.denseSeq ℝ≥0 n

theorem eq_of_dt {f g : ℝ≥0 → ℂ} (hf : Continuous f) (hg : Continuous g) (h : ∀ n, f (dt n) = g (dt n)) : f = g :=
  hf.ext_on (TopologicalSpace.denseRange_denseSeq ℝ≥0) hg (by rintro _ ⟨n, rfl⟩; exact h n)

/-- The path of a pair, at a dense set of times. -/
def pathOf (x : Pol) (n : ℕ) : ℂ := (ofW x.2).η (x.1 (dt n))

/-- The pairs: a time change and the driver of a chord. -/
def Pairs : Set Pol := {x | Tc x.1 ∧ x.2 ∈ Dr}

theorem eta_cont (w : C(ℝ≥0, ℝ)) : Continuous (ofW w).η := Lib.StageLaw.continuous_creg _

theorem coe_meas (t : ℝ≥0) : Measurable fun x : Pol => x.1 t :=
  (show Continuous fun f : C(ℝ≥0, ℝ≥0) => f t from continuous_eval_const t).measurable.comp measurable_fst

theorem measurable_pathOf : Measurable pathOf := by
  refine measurable_pi_iff.2 fun n => ?_
  refine meas_at (Ω := Pol) (X := fun x t => (ofW x.2).η t) (fun x => eta_cont x.2) (fun t => ?_) (coe_meas (dt n))
  exact (measurable_pi_apply t).comp (measurable_ofW_eta.comp measurable_snd)

theorem measurableSet_pairs : MeasurableSet Pairs := by
  have h1 : MeasurableSet {x : Pol | Tc x.1} := by
    have e : {x : Pol | Tc x.1} = (⋂ i : ℕ, ⋂ j : ℕ, {x | dt i < dt j → x.1 (dt i) < x.1 (dt j)}) ∩
        ({x | x.1 0 = 0} ∩ ⋂ N : ℕ, ⋃ i : ℕ, {x | (N : ℝ≥0) ≤ x.1 (dt i)}) := by
      ext x
      simp only [mem_ofPred_eq, mem_inter_iff, mem_iInter, mem_iUnion]
      constructor
      · intro T
        refine ⟨fun i j hij => T.mono hij, T.zero, fun N => ?_⟩
        obtain ⟨M, hM⟩ := (T.top.eventually_gt_atTop (N : ℝ≥0)).exists
        obtain ⟨t, ht, i, rfl⟩ := (TopologicalSpace.denseRange_denseSeq ℝ≥0).inter_open_nonempty _
          (isOpen_lt continuous_const T.cont : IsOpen {t | (N : ℝ≥0) < x.1 t}) ⟨M, hM⟩
        exact ⟨i, le_of_lt ht⟩
      · rintro ⟨h1, h2, h3⟩
        have hc : Continuous x.1 := x.1.continuous
        have hmono : Monotone x.1 := by
          intro s t hst
          rcases eq_or_lt_of_le hst with rfl | hlt
          · rfl
          by_contra hc'
          rw [not_le] at hc'
          obtain ⟨m, hm1, hm2⟩ := exists_between hc'
          have hO1 : IsOpen {a | m < x.1 a ∧ a < t} := (isOpen_lt continuous_const hc).inter (isOpen_Iio)
          obtain ⟨p, hp, i, rfl⟩ := (TopologicalSpace.denseRange_denseSeq ℝ≥0).inter_open_nonempty _ hO1 ⟨s, hm2, hlt⟩
          have hO2 : IsOpen {a | x.1 a < m ∧ dt i < a} := (isOpen_lt hc continuous_const).inter (isOpen_Ioi)
          obtain ⟨q, hq, j, rfl⟩ := (TopologicalSpace.denseRange_denseSeq ℝ≥0).inter_open_nonempty _ hO2 ⟨t, hm1, hp.2⟩
          exact absurd (h1 i j hq.2) (not_lt.2 (hq.1.le.trans hp.1.le))
        refine ⟨hc, fun s t hst => ?_, h2, ?_⟩
        · obtain ⟨m, hm1, hm2⟩ := exists_between hst
          obtain ⟨p, hp, i, rfl⟩ := (TopologicalSpace.denseRange_denseSeq ℝ≥0).inter_open_nonempty _
            (isOpen_Ioo (a := s) (b := m)) (nonempty_Ioo.2 hm1)
          obtain ⟨q, hq, j, rfl⟩ := (TopologicalSpace.denseRange_denseSeq ℝ≥0).inter_open_nonempty _
            (isOpen_Ioo (a := m) (b := t)) (nonempty_Ioo.2 hm2)
          exact (hmono hp.1.le).trans_lt ((h1 i j (hp.2.trans hq.1)).trans_le (hmono hq.2.le))
        · refine tendsto_atTop_atTop.2 fun b => ?_
          obtain ⟨N, hN⟩ := exists_nat_ge b
          obtain ⟨i, hi⟩ := h3 N
          exact ⟨dt i, fun a ha => hN.trans (hi.trans (hmono ha))⟩
    rw [e]
    refine (MeasurableSet.iInter fun i => MeasurableSet.iInter fun j => ?_).inter
      ((measurableSet_eq_fun (coe_meas 0) measurable_const).inter
        (MeasurableSet.iInter fun N => MeasurableSet.iUnion fun i => measurableSet_le measurable_const (coe_meas _)))
    by_cases hij : dt i < dt j
    · simp only [hij, true_imp_iff]; exact measurableSet_lt (coe_meas _) (coe_meas _)
    · simp only [hij, false_imp_iff]; exact MeasurableSet.univ
  exact h1.inter (measurable_snd measurableSet_Dr)

/-- The inverse of a time change. -/
theorem Tc.inverse {σ : ℝ≥0 → ℝ≥0} (T : Tc σ) : ∃ θ, Tc θ ∧ (∀ t, σ (θ t) = t) ∧ ∀ t, θ (σ t) = t := by
  let e := T.mono.orderIsoOfSurjective σ T.surj
  refine ⟨e.symm, ⟨e.symm.continuous, e.symm.strictMono, ?_, e.symm.tendsto_atTop⟩, e.apply_symm_apply, e.symm_apply_apply⟩
  rw [e.symm_apply_eq]; exact T.zero.symm

/-- The path of a pair has the pair as its capacity data. -/
theorem pair_cap {x : Pol} (hx : x ∈ Pairs) {θ : ℝ≥0 → ℝ≥0} (hθ : Tc θ) (h1 : ∀ t, x.1 (θ t) = t) :
    Cap ((ofW x.2).η ∘ x.1) θ x.2 := by
  have D := drives_crv hx.2
  refine ⟨hθ, x.2.continuous, D.zero, ?_⟩
  have e : ((ofW x.2).η ∘ x.1) ∘ θ = (ofW x.2).η := by funext t; simp only [Function.comp_apply, h1]
  rw [e]
  exact D.gen.1

theorem injOn_pathOf : InjOn pathOf Pairs := by
  intro x hx y hy e
  have ep : (ofW x.2).η ∘ x.1 = (ofW y.2).η ∘ y.1 :=
    eq_of_dt ((eta_cont _).comp x.1.continuous) ((eta_cont _).comp y.1.continuous) fun n => congrFun e n
  obtain ⟨θ, T, a1, a2⟩ := hx.1.inverse
  obtain ⟨θ', T', b1, b2⟩ := hy.1.inverse
  have C := pair_cap hx T a1
  have C' := pair_cap hy T' b1
  rw [← ep] at C'
  have D := drives_crv hx.2
  obtain ⟨rfl, hW⟩ := C.unique ((eta_cont _).comp x.1.continuous) (fun r => D.gen.2.1 _ le_top)
    ((D.gen.2.2.2 rfl).comp hx.1.top) C'
  refine Prod.ext (DFunLike.coe_injective (funext fun t => ?_)) (DFunLike.coe_injective hW)
  rw [← b1 (x.1 t), a2]

variable {Ω : Type} [MeasurableSpace Ω] {p : Ω → ℝ≥0 → ℂ} {θ : Ω → ℝ≥0 → ℝ≥0} {W : Ω → ℝ≥0 → ℝ}

/-- **Time change and driver are measurable.** -/
theorem measurable_cap (hp : ∀ t, Measurable fun ω => p ω t) (him : ∀ ω r, 0 ≤ (p ω r).im)
    (hfar : ∀ ω, Tendsto (fun r => pt (p ω r)) atTop (𝓝 pole)) (C : ∀ ω, Cap (p ω) (θ ω) (W ω)) :
    (∀ t, Measurable fun ω => θ ω t) ∧ ∀ t, Measurable fun ω => W ω t := by
  choose σ Tσ s1 s2 using fun ω => (C ω).tc.inverse
  let X : Ω → Pol := fun ω => (⟨σ ω, (Tσ ω).cont⟩, ⟨W ω, (C ω).cont⟩)
  have hdr : ∀ ω, (X ω).2 ∈ Dr ∧ (ofW (X ω).2).η = p ω ∘ θ ω := by
    intro ω
    have D := (C ω).drives (him ω) (hfar ω)
    refine ⟨(drW_mem D).1, ?_⟩
    exact (drives_ctrace D fun _ _ _ => 0).2
  have hX : ∀ ω, X ω ∈ Pairs := fun ω => ⟨Tσ ω, (hdr ω).1⟩
  have hpath : ∀ ω, pathOf (X ω) = fun n => p ω (dt n) := by
    intro ω
    funext n
    show (ofW (X ω).2).η (σ ω (dt n)) = _
    rw [(hdr ω).2]
    show p ω (θ ω (σ ω (dt n))) = _
    rw [s1]
  have hXm : Measurable X := by
    intro B hB
    have e : X ⁻¹' B = (fun ω n => p ω (dt n)) ⁻¹' (pathOf '' (B ∩ Pairs)) := by
      ext ω
      constructor
      · intro k; exact ⟨X ω, ⟨k, hX ω⟩, hpath ω⟩
      · rintro ⟨y, ⟨h1, h2⟩, h3⟩
        have : y = X ω := injOn_pathOf h2 (hX ω) (h3.trans (hpath ω).symm)
        exact (this ▸ h1 : X ω ∈ B)
    rw [e]
    exact (measurable_pi_iff.2 fun n => hp (dt n))
      ((hB.inter measurableSet_pairs).image_of_measurable_injOn measurable_pathOf (injOn_pathOf.mono inter_subset_right))
  refine ⟨fun t => measurable_of_Iic fun r => ?_, fun t => ?_⟩
  · have e : (fun ω => θ ω t) ⁻¹' Iic r = {ω | t ≤ (X ω).1 r} := by
      ext ω
      show θ ω t ≤ r ↔ t ≤ σ ω r
      constructor
      · intro k; rw [← s2 ω t]; exact (Tσ ω).mono.monotone k
      · intro k; rw [← s1 ω r]; exact (C ω).tc.mono.monotone k
    rw [e]
    exact measurableSet_le measurable_const ((coe_meas r).comp hXm)
  · exact ((measurable_pi_apply t).comp measurable_coe).comp (measurable_snd.comp hXm)

end CriticalFK.P462
