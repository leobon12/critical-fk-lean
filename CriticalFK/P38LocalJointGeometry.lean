import CriticalFK.P38ShieldEvents
import CriticalFK.P38LocalJointSimple

/-! Geometric control of any local joint system satisfying the comparison
clause. No projective limit or whole-plane loop law is assumed. -/

noncomputable section
set_option autoImplicit false
open Set Filter Topology MeasureTheory IGBlueprint
open scoped Classical ENNReal

namespace CriticalFK.P38
open ST3

theorem coupling_event_le {X Y Z : Type*} [MeasurableSpace X]
    [MeasurableSpace Y] [MeasurableSpace Z]
    {μ : Measure X} {ν : Measure Y} (Q : Measure (X × Y))
    (h₁ : Q.map Prod.fst = μ) (h₂ : Q.map Prod.snd = ν)
    {f : X → Z} {g : Y → Z} (hf : Measurable f) (hg : Measurable g)
    {B : Set Z} (hB : MeasurableSet B) :
    ν (g ⁻¹' B) ≤ μ (f ⁻¹' B) + Q {p | f p.1 ≠ g p.2} := by
  rw [← h₂, Measure.map_apply measurable_snd (hB.preimage hg)]
  calc
    _ ≤ Q ((fun p : X × Y => f p.1) ⁻¹' B ∪ {p | f p.1 ≠ g p.2}) := by
      apply measure_mono
      intro p hp
      by_cases he : f p.1 = g p.2
      · left
        change f p.1 ∈ B
        change g p.2 ∈ B at hp
        rwa [he]
      · exact Or.inr he
    _ ≤ Q ((fun p : X × Y => f p.1) ⁻¹' B) + Q {p | f p.1 ≠ g p.2} :=
      measure_union_le _ _
    _ = μ (f ⁻¹' B) + Q {p | f p.1 ≠ g p.2} := by
      change Q (Prod.fst ⁻¹' (f ⁻¹' B)) + _ = _
      rw [← Measure.map_apply measurable_fst (hB.preimage hf), h₁]

theorem local_reader_large_outside_le (h : S43.U6_1a)
    {U : Window} (hU : S43.BoundedDisk U) {r N M δ ℓ : ℝ}
    (hδ : 0 ≤ δ) (hNM : N ≤ M)
    (hr : ∀ x : Sphere, x ∉ S43.disk r → dist x OnePoint.infty < δ / 2) :
    (gffLaw U (fun _ => 0)) {k | ∃ a : NonconstantLoop,
      (localCollection (S43.disk ℓ) (nestingCollectionReader U 0 k)).multiplicity a ≠ 0 ∧
        δ < a.val.diameter ∧ ¬ a.val.trace ⊆ S43.disk M} ≤
      (gffLaw U (fun _ => 0)) {k | ¬ AnnularCell U 0 k 0 r N} := by
  apply measure_mono_ae
  filter_upwards [ae_childClosureInside h.1 hU 0, s43_ae_sibling_boundaries h hU 0,
    s43_ae_nestingCollectionReader h hU 0] with k hc hs hΓ hb ha
  obtain ⟨a, hz, hd, ho⟩ := hb
  have hz' : (nestingCollectionReader U 0 k).multiplicity a ≠ 0 := by
    intro he
    exact hz (Nat.eq_zero_of_le_zero (he ▸ localCollection_sub _ _ a))
  exact ho ((annularCell_large_trace_subset hc
    (fun s i j hi hj hij => (hs s hi.1).2 i j hi hj hij) hΓ.1 hδ hr ha hz' hd).trans
      (disk_mono hNM))

theorem local_reader_empty_le (h : S43.U6_1a)
    {U : Window} (hU : S43.BoundedDisk U) {r N M : ℝ} (hNM : N < M) :
    (gffLaw U (fun _ => 0)) {k | localCollection (S43.disk M)
      (nestingCollectionReader U 0 k) = emptyCollection} ≤
        (gffLaw U (fun _ => 0)) {k | ¬ AnnularCell U 0 k 0 r N} := by
  apply measure_mono_ae
  filter_upwards [s43_ae_nestingCollectionReader h hU 0] with k hk he ha
  exact annularCell_localCollection_ne_empty hk.1 hNM ha he

theorem localJoint_tight (h : S43.U6_1a) (hsep : UniformAnnularSeparation)
    {K : ℕ → LocalJointLaw} (hK : LocalJointSystem K) : LocalJointTight K := by
  intro δ ε hδ hε
  obtain ⟨r, hr, hfar⟩ := sphere_outside_disk_small (ε := δ / 2) (by positivity)
  obtain ⟨N, _, R₀, _, hbound⟩ := hsep r (ε / 2) hr (by positivity)
  obtain ⟨m, hm⟩ := exists_nat_ge N
  have hNM : N ≤ (m : ℝ) + 1 := by linarith
  refine ⟨m, ?_⟩
  intro n
  have ht : Tendsto (fun j : ℕ => (j : ℝ) + 1) atTop atTop :=
    tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds
  obtain ⟨j, hj, Q, h₁, h₂, hb⟩ :=
    ((ht.eventually_ge_atTop R₀).and
      (eventually_localJoint_coupling h hK n (ε := ε / 2) (by positivity))).exists
  have hU := roundWindow_boundedDisk (show 0 < (j : ℝ) + 1 by positivity)
  have hf := (measurable_localCollection (U := S43.disk ((n : ℝ) + 1))
    (OnePoint.isOpen_image_coe.2 Metric.isOpen_ball)).comp
      (measurable_nestingCollectionReader_at h.1 hU.2 0)
  have he := coupling_event_le
    (Q : Measure (Fld (roundWindow ((j : ℝ) + 1)) ×
      (WPField unsignedPeriod × LoopCollection))) h₁ h₂ hf measurable_snd
    (measurableSet_large_outside δ ((m : ℝ) + 1))
  have hd := (local_reader_large_outside_le h hU (ℓ := (n : ℝ) + 1)
    hδ.le hNM hfar).trans (hbound _ hU (Metric.ball_subset_ball hj))
  apply he.trans
  calc
    _ ≤ ENNReal.ofReal (ε / 2) + ENNReal.ofReal (ε / 2) := add_le_add hd hb
    _ = ENNReal.ofReal ε := by
      rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
      congr 1
      ring

theorem localJoint_empty_eventually_le (h : S43.U6_1a) (hsep : UniformAnnularSeparation)
    {K : ℕ → LocalJointLaw} (hK : LocalJointSystem K) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop,
      (K n : Measure (WPField unsignedPeriod × LoopCollection))
        {p | p.2 = emptyCollection} ≤ ENNReal.ofReal ε := by
  obtain ⟨N, _, R₀, _, hbound⟩ := hsep 1 (ε / 2) zero_lt_one (by positivity)
  obtain ⟨m, hm⟩ := exists_nat_ge N
  filter_upwards [eventually_ge_atTop m] with n hn
  have hNM : N < (n : ℝ) + 1 := by
    have hmn : (m : ℝ) ≤ n := by exact_mod_cast hn
    linarith
  have ht : Tendsto (fun j : ℕ => (j : ℝ) + 1) atTop atTop :=
    tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds
  obtain ⟨j, hj, Q, h₁, h₂, hb⟩ :=
    ((ht.eventually_ge_atTop R₀).and
      (eventually_localJoint_coupling h hK n (ε := ε / 2) (by positivity))).exists
  have hU := roundWindow_boundedDisk (show 0 < (j : ℝ) + 1 by positivity)
  have hf := (measurable_localCollection (U := S43.disk ((n : ℝ) + 1))
    (OnePoint.isOpen_image_coe.2 Metric.isOpen_ball)).comp
      (measurable_nestingCollectionReader_at h.1 hU.2 0)
  have he := coupling_event_le
    (Q : Measure (Fld (roundWindow ((j : ℝ) + 1)) ×
      (WPField unsignedPeriod × LoopCollection))) h₁ h₂ hf measurable_snd
    (measurableSet_singleton emptyCollection)
  have hd := (local_reader_empty_le h hU (r := 1) hNM).trans
    (hbound _ hU (Metric.ball_subset_ball hj))
  apply he.trans
  calc
    _ ≤ ENNReal.ofReal (ε / 2) + ENNReal.ofReal (ε / 2) := add_le_add hd hb
    _ = ENNReal.ofReal ε := by
      rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
      congr 1
      ring

theorem localJoint_tight_regular (h : S43.U6_1a) (hsep : UniformAnnularSeparation)
    {K : ℕ → LocalJointLaw} (hK : LocalJointSystem K) :
    LocalJointTight K ∧ LocalJointRegular K := by
  refine ⟨localJoint_tight h hsep hK, localJoint_ae_simpleDisjoint h hK, ?_⟩
  apply ENNReal.tendsto_nhds_zero.2
  intro ε hε
  obtain ⟨δ, hδ, hδε⟩ := ENNReal.lt_iff_exists_nnreal_btwn.1 hε
  have hd : 0 < (δ : ℝ) := by exact_mod_cast hδ
  filter_upwards [localJoint_empty_eventually_le h hsep hK hd] with n hn
  exact (hn.trans_lt (by simpa only [ENNReal.ofReal_coe_nnreal] using hδε)).le

#print axioms localJoint_tight_regular

end CriticalFK.P38
