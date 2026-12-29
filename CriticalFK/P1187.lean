import CriticalFK.P1187Pairs
import CriticalFK.P1187Mean
import CriticalFK.P1187Value
import CriticalFK.P1187Flags
import CriticalFK.P1019Plan
import CriticalFK.P1128Transfer

/-! P1187: the mean bounds `P1019.Gap2`. -/
noncomputable section
set_option autoImplicit false
open Set Filter Topology MeasureTheory ProbabilityTheory
open IGBlueprint hiding H
open scoped Classical ENNReal
open QuantumZipper (H)
namespace CriticalFK.P1187
open S10 P801 P1074

/-- The bounds, for a record which knows the integer shift. -/
theorem bounds_of_record (hF : S43.U6_1a) {Ω : Type} {flags : MeasurableSpace Ω}
    [mΩ : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {U V O : Window}
    (hU : S43.BoundedDisk U) (hV : S43.BoundedDisk V) (hOU : O ≤ U) (hOV : O ≤ V) {c d : ℝ}
    {h : Ω → Fld U} {k : Ω → Fld V} {T R : Ω → Hierarchy} {G : Set Ω}
    (hpT : HasFullGibbsLaw P U c h T) (hpR : HasFullGibbsLaw P V d k R) {s t : Address}
    {g : Ω → Fld U} {v : Ω → ℂ → ℝ}
    (hr : IntersectionRecord flags P U V O h k T R G s t g v) {N : Ω → ℤ}
    (hN : Measurable[jointCellRecord flags U V h k T R s t] N)
    (hNa : ∀ᵐ ω ∂P, ω ∈ G → ∃ a : AlignedRealLift U V O (h ω) (k ω), N ω = a.shift)
    {σ : ℝ} (hσ : |σ| = 1) {b : Ω → ℝ}
    (hb1 : ∀ ω, σ * nodeHeight (T ω) s ≤ b ω)
    (hb2 : ∀ ω, σ * (nodeHeight (R ω) t - (N ω : ℝ) * commonPeriod) ≤ b ω) :
    ∀ᵐ ω ∂P, ω ∈ cellEvent O G T R s t →
      ∀ z ∈ points (nodeWindow (T ω) s ⊓ nodeWindow (R ω) t), σ * v ω z ≤ b ω := by
  have hk : CellScalars := P1128.Gap1_of hF
  have hJ := hr.1.le
  obtain ⟨a, ha'⟩ := exists_lifts (U := U ⊔ V) (hU.2.union hV.2)
  have ha : Lifts a U := ha'.mono le_sup_left
  have haV : Lifts a V := ha'.mono le_sup_right
  have hgm : Measurable g := hr.1.gm.mono hJ le_rfl
  have hval := (measurable_value hgm).comp
    (measurable_fst.prodMk (measurable_snd.sub_const a) : Measurable fun p : Ω × ℂ => (p.1, p.2 - a))
  have hTm : Measurable fun ω => nodeHeight (T ω) s :=
    (P1131.measurable_height T s).mono (left_state_le.trans hJ) le_rfl
  have hRm : Measurable fun ω => nodeHeight (R ω) t :=
    (P1131.measurable_height R t).mono (right_state_le.trans hJ) le_rfl
  have hNm : Measurable fun ω => (N ω : ℝ) * commonPeriod :=
    ((measurable_from_top (f := fun n : ℤ => (n : ℝ))).comp (hN.mono hJ le_rfl)).mul_const _
  set w₁ : Ω × ℂ → ℝ := fun p => value (g p.1) (p.2 - a) + -nodeHeight (T p.1) s with hw₁
  set w₂ : Ω × ℂ → ℝ := fun p => value (g p.1) (p.2 - a) +
    ((N p.1 : ℝ) * commonPeriod - nodeHeight (R p.1) t) with hw₂
  have mw₁ : Measurable w₁ := hval.add (hTm.comp measurable_fst).neg
  have mw₂ : Measurable w₂ := hval.add ((hNm.sub hRm).comp measurable_fst)
  have hWC : ∀ ω, capW O G T R s t ω ≤ U := fun ω => (capW_le ω).trans hOU
  have hharm : ∀ᵐ ω ∂P, Harmonic (points (capW O G T R s t ω)) (v ω) ∧
      ∀ y ∈ points (capW O G T R s t ω), value (g ω) y = v ω y := by
    filter_upwards [hr.2] with ω hω
    by_cases hE : ω ∈ cellEvent O G T R s t
    · have e : capW O G T R s t ω = nodeWindow (T ω) s ⊓ nodeWindow (R ω) t := ite_eq_left hE
      have hle := hWC ω
      rw [e] at hle ⊢
      exact ⟨(hω hE).1, fun y hy => value_eq hle (hω hE).1 (hω hE).2 hy⟩
    · have e : capW O G T R s t ω = ⊥ := ite_eq_right hE
      rw [e]
      exact ⟨fun z hz => hz.elim, fun z hz => hz.elim⟩
  have N1 : Nested (stateRecord T s) (jointCellRecord flags U V h k T R s t) P
      (fun ω => up a (cellW T s ω)) (fun ω => up a (capW O G T R s t ω)) w₁ :=
    nested_of_pair (left_state_le.trans hJ) hJ hU.2 ha hWC (hharm.mono fun ω hω => hω.1)
      (hharm.mono fun ω hω y hy => by rw [hw₁]; simp only; rw [hω.2 _ hy])
      (pair_left hk hU hOU hpT hr)
  have N2 : Nested (stateRecord R t) (jointCellRecord flags U V h k T R s t) P
      (fun ω => up a (cellW R t ω)) (fun ω => up a (capW O G T R s t ω)) w₂ :=
    nested_of_pair (right_state_le.trans hJ) hJ hU.2 ha hWC (hharm.mono fun ω hω => hω.1)
      (hharm.mono fun ω hω y hy => by rw [hw₂]; simp only; rw [hω.2 _ hy])
      (pair_right hk hU hV hOU hOV hpR hr hN hNa)
  have mC : Measurable[jointCellRecord flags U V h k T R s t] (capW O G T R s t) :=
    Measurable.ite hr.1.success hr.1.om measurable_const
  have simp_cell : ∀ {W : Window} {h' : Ω → Fld W} {S : Ω → Hierarchy} {c' : ℝ} (r : Address),
      S43.BoundedDisk W → Lifts a W → HasFullGibbsLaw P W c' h' S →
      ∀ᵐ ω ∂P, ∀ y ∈ H \ up a (cellW S r ω),
        IsSimplyConnected (connectedComponentIn (H \ up a (cellW S r ω)) y) := by
    intro W h' S c' r hW hl hS
    filter_upwards [ae_node_geometry hF hW hS] with ω hω
    by_cases hact : (S ω).active r
    · rw [show cellW S r ω = nodeWindow (S ω) r from ite_eq_left hact]
      exact up_simply (hl.mono (hω r hact).1) (simply_component (hω r hact).2)
    · rw [show cellW S r ω = ⊥ from ite_eq_right hact]
      exact up_simply (hl.mono bot_le) fun y hy => hy.elim
  have hE : ∀ᵐ ω ∂P, ω ∈ cellEvent O G T R s t →
      up a (capW O G T R s t ω) = up a (cellW T s ω) ∪ up a (cellW R t ω) ∧
      InnerProductSpace.HarmonicOnNhd (fun y => σ * v ω (y - a))
        (H \ up a (capW O G T R s t ω)) ∧
      (∀ y ∈ H \ up a (capW O G T R s t ω),
        IsSimplyConnected (connectedComponentIn (H \ up a (capW O G T R s t ω)) y)) ∧
      (∀ y ∈ H \ up a (capW O G T R s t ω), σ * v ω (y - a) - b ω ≤ |w₁ (ω, y)|) ∧
      ∀ y ∈ H \ up a (capW O G T R s t ω), σ * v ω (y - a) - b ω ≤ |w₂ (ω, y)| := by
    filter_upwards [hharm, ae_node_geometry hF hU hpT, ae_node_geometry hF hV hpR]
      with ω hh gT gR hω
    have e : capW O G T R s t ω = nodeWindow (T ω) s ⊓ nodeWindow (R ω) t := ite_eq_left hω
    have eT : cellW T s ω = nodeWindow (T ω) s := ite_eq_left hω.2.1
    have eR : cellW R t ω = nodeWindow (R ω) t := ite_eq_left hω.2.2.1
    have hmem : ∀ y ∈ H \ up a (capW O G T R s t ω), y - a ∈ points (capW O G T R s t ω) :=
      fun y hy => by rw [compl_up] at hy; exact hy.2
    have ab : ∀ x m : ℝ, σ * m ≤ b ω → σ * x - b ω ≤ |x + -m| := fun x m hm =>
      calc σ * x - b ω ≤ σ * (x + -m) := by linarith
        _ ≤ |σ * (x + -m)| := le_abs_self _
        _ = _ := by rw [abs_mul, hσ, one_mul]
    refine ⟨by rw [e, eT, eR, up_inf], ?_, ?_, ?_, ?_⟩
    · rw [compl_up_eq (ha.mono (hWC ω))]
      have hf : DifferentiableOn ℂ (fun y : ℂ => y - a)
          ((fun y => y - a) ⁻¹' points (capW O G T R s t ω)) := by fun_prop
      have h1 := LQGMetric.harmonicOnNhd_comp_holo (capW O G T R s t ω).isOpen
        ((capW O G T R s t ω).isOpen.preimage (continuous_sub_right a)) hh.1 hf fun y hy => hy
      intro y hy
      exact (h1 y hy).const_smul (c := σ)
    · refine up_simply (ha.mono (hWC ω)) fun y hy => ?_
      rw [e] at hy ⊢
      have hne : (points (nodeWindow (T ω) s))ᶜ.Nonempty := by
        by_contra hc
        rw [not_nonempty_iff_eq_empty, compl_empty_iff] at hc
        exact NormedSpace.unbounded_univ ℝ ℂ (hc ▸ hU.2.subset (gT s hω.2.1).1)
      exact (P1132.disky_inter (gT s hω.2.1).2 (gR t hω.2.2.1).2 hne hy).2.1
    · intro y hy
      rw [hw₁]; simp only
      rw [hh.2 _ (hmem y hy)]
      exact ab _ _ (hb1 ω)
    · intro y hy
      rw [hw₂]; simp only
      rw [hh.2 _ (hmem y hy), show (N ω : ℝ) * commonPeriod - nodeHeight (R ω) t =
        -(nodeHeight (R ω) t - (N ω : ℝ) * commonPeriod) by ring]
      exact ab _ _ (hb2 ω)
  have key := fun z => mean_le N1 N2 left_state_le right_state_le hJ
    ((measurable_up a).comp (measurable_cellW T s)) (fun ω => up_rel a _)
    ((measurable_up a).comp (measurable_cellW R t)) (fun ω => up_rel a _)
    ((measurable_up a).comp mC) (fun ω => up_rel a _) mw₁ mw₂
    (simp_cell s hU ha hpT) (simp_cell t hV haV hpR) hE z
  filter_upwards [ae_all_iff.2 fun i => key (rationalPoint i + a), hr.2] with ω hω hv hin z hz
  have e : capW O G T R s t ω = nodeWindow (T ω) s ⊓ nodeWindow (R ω) t := ite_eq_left hin
  have hrat : ∀ i, rationalPoint i ∈ points (nodeWindow (T ω) s ⊓ nodeWindow (R ω) t) →
      σ * v ω (rationalPoint i) ≤ b ω := by
    intro i hi
    have := hω i hin (by
      rw [compl_up_eq (ha.mono (hWC ω)), e]; simpa using hi)
    simpa using this
  by_contra hne
  have hc := ((hv hin).1 z hz).1.continuousAt.const_mul σ
  have hn := (hc.eventually (lt_mem_nhds (not_le.1 hne))).and
    ((nodeWindow (T ω) s ⊓ nodeWindow (R ω) t).isOpen.mem_nhds hz)
  obtain ⟨r, hrpos, hball⟩ := Metric.eventually_nhds_iff_ball.1 hn
  obtain ⟨i, hi⟩ := P202.denseRange_rationalPoint.exists_mem_open
    Metric.isOpen_ball ⟨z, Metric.mem_ball_self hrpos⟩
  exact absurd (hball _ hi).1 (not_lt.2 (hrat i (hball _ hi).2))

/-- The assigned gap. -/
theorem Gap2_of : CriticalFK.P1019.Gap2 := by
  intro hF hj Ω 𝒢 𝒦 flags mΩ P U V O hU hV c d h k T R G hp s t
  have := hp.probability
  obtain ⟨g, v, hr, -⟩ := hj.2 Ω 𝒢 𝒦 flags P U V O hU hV c d h k T R G hp s t
  refine ⟨g, v, hr, ?_⟩
  by_cases hO : O ≤ U ∧ O ≤ V ∧ (points O).Nonempty
  swap
  · refine ae_of_all _ fun ω hω a z hz => (hO ⟨a.left_le, a.right_le, z, ?_⟩).elim
    exact hω.2.2.2.1 hz.1
  obtain ⟨hOU, hOV, hne⟩ := hO
  obtain ⟨φ, -, hφ⟩ := exists_probe O.isOpen hne subset_rfl
  have hp' := admissible_add hU.2 hp hOU hOV hne hφ
  obtain ⟨g', v', hr', -⟩ := hj.2 Ω 𝒢 𝒦 _ P U V O hU hV c d h k T R G hp' s t
  set N := readN h k G φ with hNdef
  have hN : Measurable[jointCellRecord (flags ⊔ MeasurableSpace.comap N ⊤) U V h k T R s t] N :=
    (comap_measurable N).mono
      (le_sup_right.trans (le_sup_left.trans le_sup_left)) le_rfl
  have hNa : ∀ᵐ ω ∂P, ω ∈ G → ∃ a : AlignedRealLift U V O (h ω) (k ω), N ω = a.shift := by
    filter_upwards [hp.aligned] with ω ha hω
    obtain ⟨a⟩ := ha hω
    exact ⟨a, readN_eq hφ hω a⟩
  have hup := bounds_of_record hF hU hV hOU hOV hp.left hp.right hr' hN hNa (σ := 1) (by simp)
    (b := fun ω => max (nodeHeight (T ω) s) (nodeHeight (R ω) t - (N ω : ℝ) * commonPeriod))
    (fun ω => by rw [one_mul]; exact le_max_left _ _)
    (fun ω => by rw [one_mul]; exact le_max_right _ _)
  have hdn := bounds_of_record hF hU hV hOU hOV hp.left hp.right hr' hN hNa (σ := -1) (by simp)
    (b := fun ω => -min (nodeHeight (T ω) s) (nodeHeight (R ω) t - (N ω : ℝ) * commonPeriod))
    (fun ω => by rw [neg_one_mul]; exact neg_le_neg (min_le_left _ _))
    (fun ω => by rw [neg_one_mul]; exact neg_le_neg (min_le_right _ _))
  filter_upwards [hup, hdn, record_unique le_sup_left hU.2 hOU hr hr'] with ω h1 h2 h3 hω a z hz
  have e : a.alignedHeight (nodeHeight (R ω) t) =
      nodeHeight (R ω) t - (N ω : ℝ) * commonPeriod := by
    rw [AlignedRealLift.alignedHeight, hNdef, readN_eq hφ hω.1 a]
  rw [e, h3 hω z hz]
  have h4 := h1 hω z hz
  have h5 := h2 hω z hz
  simp only [one_mul, neg_one_mul] at h4 h5
  exact ⟨neg_le_neg_iff.1 h5, h4⟩

end CriticalFK.P1187
