import CriticalFK.P201Touch

/-! P201: "the cells of `z` and `w` are different and their closures meet": the probability is the same
for all random open sets with the same two values. -/
set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology Metric TopologicalSpace IGBlueprint
open scoped ENNReal Classical
namespace CriticalFK.P201
open CriticalFK.P25 S10

attribute [local instance] Lib.CurveBorel.sphMetric

/-- The cells of `z` and `w` are different and their closures meet. -/
def Ct (D : Set ℂ) (z w : ℂ) : Prop := z ∈ D ∧ w ∈ D ∧ w ∉ connectedComponentIn D z ∧
  (closure (IGBlueprint.pt '' connectedComponentIn D z) ∩
    closure (IGBlueprint.pt '' connectedComponentIn D w)).Nonempty

theorem near2_iff {s : ℕ → ℂ} (hs : Dq s) {C C' : Set ℂ} (hC : IsOpen C) (hCH : C ⊆ H) (hC' : IsOpen C')
    (hCH' : C' ⊆ H) :
    (closure (IGBlueprint.pt '' C) ∩ closure (IGBlueprint.pt '' C')).Nonempty ↔
      ∀ k : ℕ, ∃ j l, (s j ∈ C ∧ s l ∈ C') ∧
        dist (IGBlueprint.pt (s j)) (IGBlueprint.pt (s l)) < 1 / ((k : ℝ) + 1) := by
  constructor
  · rintro ⟨p, hp, hp'⟩ k
    have hε : (0 : ℝ) < 1 / ((k : ℝ) + 1) / 2 := by positivity
    have key : ∀ {O : Set ℂ}, IsOpen O → O ⊆ H → p ∈ closure (IGBlueprint.pt '' O) →
        ∃ j, s j ∈ O ∧ dist (IGBlueprint.pt (s j)) p < 1 / ((k : ℝ) + 1) / 2 := by
      intro O hO hOH hpO
      obtain ⟨_, ⟨z, hz, rfl⟩, hd⟩ := Metric.mem_closure_iff.1 hpO _ hε
      obtain ⟨j, hj⟩ := hs.dense (O ∩ IGBlueprint.pt ⁻¹' ball p (1 / ((k : ℝ) + 1) / 2))
        (hO.inter (isOpen_ball.preimage OnePoint.continuous_coe)) (inter_subset_left.trans hOH)
        ⟨z, hz, by rw [mem_preimage, mem_ball, dist_comm]; exact hd⟩
      exact ⟨j, hj⟩
    obtain ⟨j, h1, h2⟩ := key hC hCH hp
    obtain ⟨l, h3, h4⟩ := key hC' hCH' hp'
    refine ⟨j, l, ⟨h1, h3⟩, ?_⟩
    have := dist_triangle_right (IGBlueprint.pt (s j)) (IGBlueprint.pt (s l)) p
    linarith
  · intro h
    by_contra hn
    have hd : Disjoint (closure (IGBlueprint.pt '' C)) (closure (IGBlueprint.pt '' C')) :=
      disjoint_iff_inter_eq_empty.2 (not_nonempty_iff_eq_empty.1 hn)
    obtain ⟨ε, hε, hεd⟩ := (isClosed_closure.isCompact).exists_thickening_subset_open
      (isClosed_closure (s := IGBlueprint.pt '' C')).isOpen_compl (disjoint_left.1 hd)
    obtain ⟨k, hk⟩ := exists_nat_one_div_lt hε
    obtain ⟨j, l, ⟨h1, h2⟩, h3⟩ := h k
    refine hεd (Metric.mem_thickening_iff.2 ⟨_, subset_closure (mem_image_of_mem _ h1), ?_⟩)
      (subset_closure (mem_image_of_mem _ h2))
    rw [dist_comm]; exact h3.trans hk

/-- The readings of the contact. -/
def CS (s : ℕ → ℂ) : Set Reading :=
  {r | (r.1 0 0 ∧ r.1 1 1 ∧ ¬ r.1 0 1) ∧ ∀ k : ℕ, ∃ j l, (r.1 0 j ∧ r.1 1 l) ∧
    dist (IGBlueprint.pt (s j)) (IGBlueprint.pt (s l)) < 1 / ((k : ℝ) + 1)}

theorem meas_CS (s : ℕ → ℂ) : MeasurableSet (CS s) := by
  have e : CS s = ({r | r.1 0 0} ∩ ({r | r.1 1 1} ∩ {r | r.1 0 1}ᶜ)) ∩ ⋂ k : ℕ, ⋃ (j) (l),
      (({r : Reading | r.1 0 j} ∩ {r | r.1 1 l}) ∩
      {_r | dist (IGBlueprint.pt (s j)) (IGBlueprint.pt (s l)) < 1 / ((k : ℝ) + 1)}) := by
    ext r; simp only [CS, mem_ofPred_eq, mem_inter_iff, mem_iInter, mem_iUnion, mem_compl_iff]
  rw [e]
  exact ((meas_r1 0 0).inter ((meas_r1 1 1).inter (meas_r1 0 1).compl)).inter
    (MeasurableSet.iInter fun k => MeasurableSet.iUnion fun j => MeasurableSet.iUnion fun l =>
      ((meas_r1 0 j).inter (meas_r1 1 l)).inter (MeasurableSet.const _))

theorem CS_iff {s : ℕ → ℂ} (hs : Dq s) {D : Set ℂ} (hD : IsOpen D) (hDH : D ⊆ H) (m : ℂ → ℝ) (v : ℝ) :
    Cd s v D m ∈ CS s ↔ Ct D (s 0) (s 1) := by
  have hself : ∀ i, s i ∈ connectedComponentIn D (s i) ↔ s i ∈ D := fun i =>
    ⟨fun h => connectedComponentIn_subset _ _ h, fun h => mem_connectedComponentIn h⟩
  show ((s 0 ∈ connectedComponentIn D (s 0) ∧ s 1 ∈ connectedComponentIn D (s 1) ∧
    ¬ s 1 ∈ connectedComponentIn D (s 0)) ∧ ∀ k : ℕ, ∃ j l, (s j ∈ connectedComponentIn D (s 0) ∧
      s l ∈ connectedComponentIn D (s 1)) ∧ _) ↔ _
  rw [hself, hself]
  unfold Ct
  rw [and_assoc, and_assoc]
  refine and_congr_right fun h0 => and_congr_right fun h1 => and_congr_right fun _ => ?_
  exact (near2_iff hs hD.connectedComponentIn ((connectedComponentIn_subset _ _).trans hDH)
    hD.connectedComponentIn ((connectedComponentIn_subset _ _).trans hDH)
    ).symm

theorem exists_dq2 {z w : ℂ} (hz : z ∈ H) (hw : w ∈ H) : ∃ s, Dq s ∧ s 0 = z ∧ s 1 = w := by
  obtain ⟨s, hs, h0⟩ := exists_dq hw
  refine ⟨fun n => match n with
    | 0 => z
    | n + 1 => s n, ⟨fun i => ?_, fun O hO hOH hne => ?_⟩, rfl, h0⟩
  · rcases i with _ | n
    · exact hz
    · exact hs.mem n
  · obtain ⟨n, hn⟩ := hs.dense O hO hOH hne
    exact ⟨n + 1, hn⟩

variable {Ω : Type} [MeasurableSpace Ω] [StandardBorelSpace Ω] {P : Measure Ω}
  [IsProbabilityMeasure P] {a b : ℝ} {D : Ω → Set ℂ} {m : Ω → ℂ → ℝ}
  {Ω' : Type} [MeasurableSpace Ω'] [StandardBorelSpace Ω'] {P' : Measure Ω'}
  [IsProbabilityMeasure P'] {D' : Ω' → Set ℂ} {m' : Ω' → ℂ → ℝ}

/-- **The law of the contact.** -/
theorem ct_law (hR : Rgn P a b D m) (hR' : Rgn P' a b D' m') (ha : 0 < a) (hb : 0 < b)
    (hab : 2 * heightGap ≤ a + b) {z w : ℂ} (hz : z ∈ H) (hw : w ∈ H) :
    P {ω | Ct (D ω) z w} = P' {ω | Ct (D' ω) z w} := by
  obtain ⟨s, hs, rfl, rfl⟩ := exists_dq2 hz hw
  have h := read_mb hR hR' ha hb hab Mb.refl hs.mem (v := 0) (meas_CS s)
  have e1 : {ω | Ct (D ω) (s 0) (s 1)} = {ω | Cd s 0 (D ω) (m ω) ∈ CS s} := by
    ext ω; exact (CS_iff hs (hR.op ω) (hR.sub ω) (m ω) 0).symm
  have e2 : {ω | Ct (D' ω) (s 0) (s 1)} = {ω | Cd s 0 (D' ω) (m' ω) ∈ CS s} := by
    ext ω; exact (CS_iff hs (hR'.op ω) (hR'.sub ω) (m' ω) 0).symm
  rw [e1, e2, h]; rfl

/-- The contact for a tree. -/
theorem Ct_iff {T : Tr} {B : ℝ} (h : T.Ok B) {N : Set Nd} {ω : Om} {z w : ℂ} :
    Ct (T.rg N ω) z w ↔ ∃ ν ν', T.bd N ω ν ∧ T.bd N ω ν' ∧ z ∈ V (T.ch ν ω) ∧ w ∈ V (T.ch ν' ω) ∧ ν ≠ ν' ∧
      (T.ch ν ω '' closure half ∩ T.ch ν' ω '' closure half).Nonempty := by
  constructor
  · rintro ⟨h1, h2, h3, h4⟩
    obtain ⟨ν, hν, hz⟩ := h.mem_cl h1
    obtain ⟨ν', hν', hw⟩ := h.mem_cl h2
    rw [Tr.cl_eq hν] at hz
    rw [Tr.cl_eq hν'] at hw
    rw [cc_rg h hν hz] at h3
    rw [cc_rg h hν hz, cc_rg h hν' hw, closure_V (h.gd _ _), closure_V (h.gd _ _)] at h4
    exact ⟨ν, ν', hν, hν', hz, hw, fun e => h3 (e ▸ hw), h4⟩
  · rintro ⟨ν, ν', hν, hν', hz, hw, hne, h4⟩
    have hsub : ∀ {κ}, T.bd N ω κ → V (T.ch κ ω) ⊆ T.rg N ω := fun hκ z hz =>
      mem_iUnion.2 ⟨_, mem_iUnion.2 ⟨hκ, hz⟩⟩
    refine ⟨hsub hν hz, hsub hν' hw, ?_, ?_⟩
    · rw [cc_rg h hν hz]; exact fun h5 => hne (h.bd_eq hν hν' h5 hw)
    · rwa [cc_rg h hν hz, cc_rg h hν' hw, closure_V (h.gd _ _), closure_V (h.gd _ _)]

end CriticalFK.P201
