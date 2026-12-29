import CriticalFK.P348Ref
import CriticalFK.P348Loc

/-! P348: the transfer from the big disk to the gauge pair. -/
noncomputable section
open Set MeasureTheory ProbabilityTheory Filter Topology IGBlueprint
open scoped ENNReal NNReal Classical BigOperators
namespace CriticalFK.P348
open MoT.S03S2 S10 S15

/-- Events of a measurable random finite set of codes. -/
theorem measurable_fin {X : Type*} [MeasurableSpace X] {f : X → Finset GridCode} (hf : Measurable f) (T : Set (Finset GridCode)) :
    MeasurableSet {x | f x ∈ T} := by
  have h1 : ∀ S0 : Finset GridCode, MeasurableSet {x | f x = S0} := fun S0 => by
    have e : {x | f x = S0} = ⋂ c : GridCode, {x | c ∈ f x ↔ c ∈ S0} := by ext x; simp [Finset.ext_iff]
    rw [e]
    refine MeasurableSet.iInter fun c => ?_
    have h2 : MeasurableSet {x | c ∈ f x} := measurableSet_setOf.2 (measurable_finset_iff.1 hf c)
    by_cases hc : c ∈ S0
    · simpa [hc] using h2
    · have e2 : {x | c ∈ f x ↔ c ∈ S0} = {x | c ∈ f x}ᶜ := by ext x; simp [hc]
      rw [e2]; exact h2.compl
  have e : {x | f x ∈ T} = ⋃ S0 ∈ T, {x | f x = S0} := by ext x; simp
  rw [e]
  exact MeasurableSet.biUnion T.to_countable fun S0 _ => h1 S0

/-- The two laws of a local pair with the seeds. -/
theorem law_gauge (W : Window) (R : ℝ) : (shellLaw R).map (fun ω => (gaugePair W ω.1, ω.2)) = (prototypePairLaw W R).prod shellSeedLaw := by
  have := P342.exterior_prob R
  have h := Measure.map_prod_map (exteriorGauge R) shellSeedLaw (P342.measurable_gaugePair W) measurable_id
  rw [Measure.map_id] at h
  exact h.symm

theorem measurable_readPair {Rw Rb : ℝ} (hR : Rw ≤ Rb) : Measurable (readPair (Dk Rw) (D := Dk Rb)) := by
  have mR : Measurable (restrictField (U := Dk Rb) (Dk Rw)) := Lib.N2_3R.measurable_restrictField (Metric.ball_subset_ball hR)
  exact (mR.comp measurable_fst).prodMk ((Lib.N21_2Fin.measurable_reduce _).comp (mR.comp measurable_snd))

theorem law_disk {Rw Rb : ℝ} (hRb : 0 < Rb) (hR : Rw ≤ Rb) : (omLaw Rb).map (fun s => (readPair (Dk Rw) s.1, s.2)) =
    (((S01.diskLaw 0 Rb).prod (S01.diskLaw 0 Rb)).map (readPair (Dk Rw))).prod shellSeedLaw := by
  have := P53.disk_probability 0 hRb
  have h := Measure.map_prod_map ((S01.diskLaw 0 Rb).prod (S01.diskLaw 0 Rb)) shellSeedLaw (measurable_readPair hR) measurable_id
  rw [Measure.map_id] at h
  exact h.symm

/-- The law of the gauge pair in a window is absolutely continuous with respect to the one of the big disk. -/
theorem gauge_ac {Rw Rb Rl : ℝ} (h0 : 0 < Rw) (h1 : Rw < Rb) (h2 : Rw < Rl) :
    (shellLaw Rl).map (fun ω => (gaugePair (Dk Rw) ω.1, ω.2)) ≪ (omLaw Rb).map (fun s => (readPair (Dk Rw) s.1, s.2)) := by
  have hRb : 0 < Rb := h0.trans h1
  have hpe := P342.exterior_prob Rl
  have hpd := P53.disk_probability 0 hRb
  have hcl : closure (points (Dk Rw)) ⊆ Metric.closedBall 0 Rw := closure_minimal Metric.ball_subset_closedBall Metric.isClosed_closedBall
  have h3 := (pair_class (V := Dk Rw) (r := Rb) (R := Rl) hRb ((isCompact_closedBall (0 : ℂ) Rw).of_isClosed_subset isClosed_closure hcl)
    (fun y hy => mem_Dk.2 ((mem_closedBall_zero_iff.1 (hcl hy)).trans_lt h1))
    (fun y hy => mem_ball_zero_iff.2 ((mem_closedBall_zero_iff.1 (hcl hy)).trans_lt h2)) ⟨0, mem_Dk.2 (by simpa using h0)⟩).1
  rw [law_gauge, law_disk hRb h1.le]
  have hq1 : IsFiniteMeasure (prototypePairLaw (Dk Rw) Rl) := by unfold prototypePairLaw; infer_instance
  exact h3.prod Measure.AbsolutelyContinuous.rfl

/-- A rate for one law gives convergence for the other. -/
theorem to_one {Ω Ω' X : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω'] [MeasurableSpace X] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {ν : Measure Ω'} [IsProbabilityMeasure ν] {Φ : Ω → X} {Ψ : Ω' → X} (mΦ : Measurable Φ) (mΨ : Measurable Ψ) (hac : μ.map Φ ≪ ν.map Ψ)
    {B : ℕ → Set X} {A : ℕ → Set Ω} {I : Set ℕ} {ε : ℕ → ℝ≥0∞} (hε : Tendsto ε atTop (𝓝 0)) {N₀ : ℕ} (mB : ∀ N ≥ N₀, MeasurableSet (B N))
    (hB : ∀ N ∈ I, N₀ ≤ N → ν (Ψ ⁻¹' B N) ≤ ε N) (hA : ∀ N ≥ N₀, A N = (Φ ⁻¹' B N)ᶜ) :
    Tendsto (fun N => μ (A N)) (atTop ⊓ Filter.principal I) (𝓝 1) := by
  have hbad : Tendsto (fun N => μ.map Φ (B N)) (atTop ⊓ Filter.principal I) (𝓝 0) := by
    rw [ENNReal.tendsto_nhds_zero]
    intro η hη
    obtain ⟨δ, hδ, H⟩ := ac_eps hac hη.ne'
    refine eventually_inf_principal.2 ?_
    filter_upwards [hε.eventually (gt_mem_nhds hδ), eventually_ge_atTop N₀] with N h1 h2 hNI
    refine (H _ (mB N h2) ?_).le
    rw [Measure.map_apply mΨ (mB N h2)]
    exact (hB N hNI h2).trans_lt h1
  have hlow : Tendsto (fun N => 1 - μ.map Φ (B N)) (atTop ⊓ Filter.principal I) (𝓝 1) := by
    have := ENNReal.Tendsto.sub (tendsto_const_nhds (x := (1 : ℝ≥0∞)) (f := atTop ⊓ Filter.principal I)) hbad (Or.inl ENNReal.one_ne_top)
    simpa using this
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlow tendsto_const_nhds ?_ (Eventually.of_forall fun N => prob_le_one)
  refine Filter.Eventually.filter_mono inf_le_left ?_
  filter_upwards [eventually_ge_atTop N₀] with N hN
  rw [hA N hN, prob_compl_eq_one_sub (mΦ (mB N hN)), Measure.map_apply mΦ (mB N hN)]

theorem tend_exp {a : ℝ} (ha : 0 < a) : Tendsto (fun N : ℕ => Real.exp (-a * N)) atTop (𝓝 0) :=
  Real.tendsto_exp_atBot.comp (tendsto_natCast_atTop_atTop.const_mul_atTop_of_neg (by linarith))

namespace Fix
variable {g : ShellGeometry} {U : Window} {V : Type*} [MeasurableSpace V] {cat : S14.AtomCatalogue (LocalPair U) ℕ}
  {draw : ℤ → ℕ → LocalPair U → ℝ → V} {R α Rl : ℝ} (F : Fix g U cat draw R α Rl)

/-- The candidates for N. -/
def cnd (N : ℕ) (G : Finset ℤ) : Finset GridCode := cand g F.k0 (JJ N) F.R' Rl (Real.exp (-(Real.log 2 / 9) * N)) G

/-- The conclusion, for given readings. -/
def Cov (K : Set ℂ) (N : ℕ) (G : Finset ℤ) (q : ℂ → ℝ → ℝ) (suc : GridCode → Prop) (S : Finset GridCode) : Prop :=
  Cover g K (α / (2 * F.q)) (Real.log 2 / 9) (F.w / 4) (mult g.enlargement g.gridMesh F.L) N G q suc S

/-- The selection from a local pair. -/
def SW {W : Window} (E : ℤ → Set V) (N : ℕ) (G : Finset ℤ) (p : LocalPair W × (GridCode → ℕ → ℝ)) : Finset GridCode :=
  sel g F.k0 F.L (F.w / 4) (F.cnd N G) (qW p) (sucW ⟨cat, draw, E⟩ g p)

/-- Where the selection does not cover. -/
def BN {W : Window} (K : Set ℂ) (E : ℤ → Set V) (N : ℕ) (G : Finset ℤ) : Set (LocalPair W × (GridCode → ℕ → ℝ)) :=
  {p | ¬ F.Cov K N G (qW p) (sucW ⟨cat, draw, E⟩ g p) (F.SW E N G p)}

theorem in_all (hU : points U = {z : ℂ | g.inner < ‖z‖ ∧ ‖z‖ < g.outer}) {Rw : ℝ} (h : Rl < Rw) :
    ∃ N₂ : ℕ, ∀ N ≥ N₂, ∀ G, ∀ c ∈ F.cnd N G, In U (Dk Rw) g c := by
  have hbase : 2 ≤ g.base := F.hg.2.2.2.2.2.2.1
  have hRo : 0 < g.outerCircle := by have := F.e.hRo; rwa [F.hRo] at this
  have hμ := F.mesh.1
  have hlog : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlim : Tendsto (fun N : ℕ => (g.gridMesh + 2 * g.outerCircle) * Real.exp (-(Real.log 2 / 9) * N)) atTop (𝓝 0) := by
    simpa using (tend_exp (a := Real.log 2 / 9) (by positivity)).const_mul (g.gridMesh + 2 * g.outerCircle)
  obtain ⟨N₂, hN₂⟩ := eventually_atTop.1 (hlim.eventually (gt_mem_nhds (show (0 : ℝ) < Rw - Rl by linarith)))
  refine ⟨N₂, fun N hN G c hc => ?_⟩
  obtain ⟨h1, h2⟩ := (Finset.mem_filter.1 hc).2
  refine in_disk F.hg hbase hU ?_
  have h3 := hN₂ N hN
  have h4 : (g.gridMesh + 2 * g.outerCircle) * (gridShell g c).radius ≤ (g.gridMesh + 2 * g.outerCircle) * Real.exp (-(Real.log 2 / 9) * N) :=
    mul_le_mul_of_nonneg_left h1 (by linarith)
  linarith

theorem meas_SW (hne : (points U).Nonempty) {W : Window} {E : ℤ → Set V} (hE : ∀ i, MeasurableSet (E i)) {N : ℕ} {G : Finset ℤ}
    (h : ∀ c ∈ F.cnd N G, In U W g c) : Measurable (F.SW (W := W) E N G) :=
  measurable_sel (t := ⟨cat, draw, E⟩) hne ⟨F.hcat, F.hdraw, hE⟩ h

theorem meas_BN (hne : (points U).Nonempty) {W : Window} {E : ℤ → Set V} (hE : ∀ i, MeasurableSet (E i)) (K : Set ℂ) {N : ℕ} {G : Finset ℤ}
    (h : ∀ c ∈ F.cnd N G, In U W g c) : MeasurableSet (F.BN (W := W) K E N G) := by
  have e : F.BN (W := W) K E N G = {p | F.SW E N G p ∈ {S0 : Finset GridCode | ¬ ∀ x ∈ K, α / (2 * F.q) * N ≤ ((S0.filter (fun c =>
      inAncestry g x (gridShell g c) ∧ x ∈ shellHole g (gridShell g c))).card : ℝ)}} := by
    ext p
    exact not_congr ⟨fun h => h.2.1, fun h => ⟨sel_basic, h, sel_overlap F.mesh.1 F.hk0 F.hM2⟩⟩
  rw [e]; exact measurable_fin (F.meas_SW hne hE h) _

/-- In the big disk. -/
theorem big (hne : (points U).Nonempty) {Rw : ℝ} (hR : Rw ≤ F.Rb) {E : ℤ → Set V} {K : Set ℂ} {N : ℕ} {G : Finset ℤ}
    (h : ∀ c ∈ F.cnd N G, In U (Dk Rw) g c) : (fun s : Om F.Rb => (readPair (Dk Rw) s.1, s.2)) ⁻¹' F.BN K E N G ⊆
      {s | ¬ F.Cov K N G (qO s) (sucO ⟨cat, draw, E⟩ g s) (F.selO (JJ N) (Real.exp (-(Real.log 2 / 9) * N)) G E s)} := by
  intro s hs hcov
  have q1 : ∀ c ∈ F.cnd N G, qW (readPair (Dk Rw) s.1, s.2) (gridShell g c).center (g.outerCircle * (gridShell g c).radius) =
      qO s (gridShell g c).center (g.outerCircle * (gridShell g c).radius) := fun c hc => qW_disk hR (h c hc) s
  have q2 : ∀ c ∈ F.cnd N G, sucW ⟨cat, draw, E⟩ g (readPair (Dk Rw) s.1, s.2) c ↔ sucO ⟨cat, draw, E⟩ g s c := fun c hc => sucW_disk hne hR _ (h c hc) s
  have e1 : F.SW E N G (readPair (Dk Rw) s.1, s.2) = F.selO (JJ N) (Real.exp (-(Real.log 2 / 9) * N)) G E s := sel_congr q1 q2
  rw [← e1] at hcov
  exact hs ((cover_congr (F := F.cnd N G) (Finset.filter_subset _ _) q1 q2).2 hcov)

/-- For the gauge sample. -/
theorem gauge (hne : (points U).Nonempty) {W : Window} {E : ℤ → Set V} {K : Set ℂ} {N : ℕ} {G : Finset ℤ}
    (h : ∀ c ∈ F.cnd N G, In U W g c) (ω : ShellSample) :
    successfulCover ⟨cat, draw, E⟩ g K (α / (2 * F.q)) (Real.log 2 / 9) (F.w / 4) (mult g.enlargement g.gridMesh F.L) N G ω
      (F.SW E N G (gaugePair W ω.1, ω.2)) ↔ (gaugePair W ω.1, ω.2) ∉ F.BN K E N G := by
  have q1 : ∀ c ∈ F.cnd N G, qW (gaugePair W ω.1, ω.2) (gridShell g c).center (g.outerCircle * (gridShell g c).radius) =
      quantumCircle (gaugeField ω.1) (gridShell g c).center (g.outerCircle * (gridShell g c).radius) := fun c hc => qW_gauge (h c hc) ω
  have q2 : ∀ c ∈ F.cnd N G, sucW ⟨cat, draw, E⟩ g (gaugePair W ω.1, ω.2) c ↔ (ShellTests.mk cat draw E).success g ω c :=
    fun c hc => sucW_gauge hne _ (h c hc) ω
  have h1 := cover_congr (F := F.cnd N G) (S := F.SW E N G (gaugePair W ω.1, ω.2)) (g := g) (K := K) (β := α / (2 * F.q)) (a := Real.log 2 / 9)
    (H := F.w / 4) (M := mult g.enlargement g.gridMesh F.L) (N := N) (G := G) (Finset.filter_subset _ _)
    (q' := fun z r => quantumCircle (gaugeField ω.1) z r) q1 q2
  rw [cover_iff, ← h1]
  exact not_not.symm

end Fix
end CriticalFK.P348
