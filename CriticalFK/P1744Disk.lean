import CriticalFK.P1744Mu
import CriticalFK.P1744Rate

/-! P1744: the cover of a small disk, for a given sample: if no cell of the disk is bad, good trials cover the disk. The rare event of the window
and its probability under the reference law. -/
noncomputable section
open Set MeasureTheory ProbabilityTheory Filter Topology IGBlueprint
open scoped ENNReal NNReal Classical BigOperators
namespace CriticalFK.P1744
open MoT.S03S2 S10 S15 P348 P348.Fix

variable {Rl : ℝ} (F : FT Rl)

/-- The largest radius of a trial. -/
def rad (N : ℕ) : ℝ := Real.exp (-(Real.log 2 / 9) * N)

/-- The small disk as a window. -/
abbrev Bw (x₁ : ℂ) (ρ₂ : ℝ) : Window := ⟨Metric.ball x₁ ρ₂, Metric.isOpen_ball⟩

/-- The disk, the window and the numbers fit for this N. -/
structure Fit (x₁ : ℂ) (ρ₁ ρ₂ : ℝ) (N : ℕ) : Prop where
  l0 : 0 ≤ ρ₁
  l2 : ρ₂ ≤ 1
  l3 : ρ₁ < ρ₂
  lR : ‖x₁‖ + ρ₁ ≤ Rl
  small : 61 * rad N < ρ₂ - ρ₁
  one : 1 ≤ N

variable {x₁ : ℂ} {ρ₁ ρ₂ : ℝ} {N : ℕ}

/-- The cells which meet the disk. -/
def cls (x₁ : ℂ) (ρ₁ : ℝ) (k : ℕ) : Finset (ℤ × ℤ) :=
  (F.cells k).filter fun n => ∃ x : ℂ, ‖x - x₁‖ ≤ ρ₁ ∧ n = (fi gT.gridMesh F.M x.re k, fi gT.gridMesh F.M x.im k)

theorem mesh_eq (x : ℝ) : gT.gridMesh * x = 1 / 100 * x := by rw [show gT.gridMesh = 1 / 100 from rfl]

theorem near_ball (H : Fit (Rl := Rl) x₁ ρ₁ ρ₂ N) {x : ℂ} (hx : ‖x - x₁‖ ≤ ρ₁) {j : ℕ} (hj : rr F.M j ≤ rad N) :
    Metric.closedBall (lat gT.gridMesh F.M j (idx F x j)) (2 * (rr F.M j * F.e.Ro)) ⊆ points (Bw x₁ ρ₂) := by
  intro y hy
  have h1 := idx_near F x j
  rw [mesh_eq] at h1
  rw [Metric.mem_closedBall, Ro30] at hy
  rw [← dist_eq_norm] at h1 hx
  have t := dist_triangle4 y (lat gT.gridMesh F.M j (idx F x j)) x x₁
  have hr := rr_pos F.hM2 j; have hs := H.small
  change dist y x₁ < ρ₂
  linarith

theorem idx_rep (x : ℂ) {j k : ℕ} (hj : j ≤ k) :
    idx F (rep gT.gridMesh F.M k (fi gT.gridMesh F.M x.re k, fi gT.gridMesh F.M x.im k)) j = idx F x j := cpt_rep F.mesh.1 F.hM2 x hj

theorem lc_cls (H : Fit (Rl := Rl) x₁ ρ₁ ρ₂ N) {k : ℕ} {n : ℤ × ℤ} (hn : n ∈ cls F x₁ ρ₁ k) :
    Lc F (Bw x₁ ρ₂) (rad N) k (rep gT.gridMesh F.M k n) := by
  obtain ⟨-, x, hx, rfl⟩ := Finset.mem_filter.1 hn
  intro j hj hr
  rw [idx_rep F x hj]; exact near_ball F H hx hr

/-- At the last generation some reading is low. -/
def lowW {W : Window} (x₁ : ℂ) (ρ₁ : ℝ) (J : ℕ) (b : ℝ) (p : LocalPair W) : Prop :=
  ∃ n ∈ box F.R' gT.gridMesh F.M J, (∃ x : ℂ, ‖x - x₁‖ ≤ ρ₁ ∧ n = idx F x J) ∧ AW F p J n < 5 / 4 * b

theorem meas_lowW {W : Window} (J : ℕ) (b : ℝ) : MeasurableSet {p : LocalPair W | lowW F x₁ ρ₁ J b p} := by
  have e : {p : LocalPair W | lowW F x₁ ρ₁ J b p} = ⋃ n ∈ box F.R' gT.gridMesh F.M J,
      {_p | ∃ x : ℂ, ‖x - x₁‖ ≤ ρ₁ ∧ n = idx F x J} ∩ {p | AW F p J n < 5 / 4 * b} := by
    ext p; simp only [lowW, mem_ofPred_eq, mem_iUnion, mem_inter_iff, exists_prop]
  rw [e]
  exact Finset.measurableSet_biUnion _ fun n _ => (MeasurableSet.const _).inter (measurableSet_lt (meas_AW F _ _) measurable_const)

theorem norm_le (H : Fit (Rl := Rl) x₁ ρ₁ ρ₂ N) {x : ℂ} (hx : ‖x - x₁‖ ≤ ρ₁) : ‖x‖ ≤ Rl := by
  have : ‖x‖ ≤ ‖x - x₁‖ + ‖x₁‖ := by simpa using norm_add_le (x - x₁) x₁
  linarith [H.lR]

theorem rrJ (hN : 1 ≤ N) : rr F.M (JJ N) ≤ rad N := by
  have h0 := rr_pos F.hM2 (JJ N)
  rw [rad, ← Real.log_le_iff_le_exp h0, log_rr]
  have h1 := F.T1
  have h2 : (N : ℝ) ≤ JJ N := by
    have : N ≤ JJ N := by unfold JJ; exact (by omega : N ≤ 16 * N).trans Nat.lt_two_pow_self.le
    exact_mod_cast this
  have h3 : (JJ N : ℝ) ≤ Real.log F.M * JJ N := le_mul_of_one_le_left (Nat.cast_nonneg _) h1
  have h4 : Real.log 2 / 9 * N ≤ N := by nlinarith [Real.log_two_lt_d9, (Nat.cast_nonneg N : (0 : ℝ) ≤ N)]
  linarith

variable {Ω : Type*} {E : Ω → PlaneField × AuxiliaryField} {T : Set (LocalPair Uw)} {bad : GridCode → Set Ω} {O : Set ℂ}

/-- **If no cell of the disk is bad, good trials cover the disk.** -/
theorem det (H : Fit (Rl := Rl) x₁ ρ₁ ρ₂ N) (hO : Metric.closedBall x₁ ρ₂ ⊆ O) {r : ℕ} {G : Finset ℤ} {b : ℝ} {ω : Ω}
    (h1 : ¬ lowW F x₁ ρ₁ (JJ N) b (loc (Bw x₁ ρ₂) (E ω)))
    (h2 : ∀ k ∈ Finset.range (JJ N + 1), ∀ n ∈ cls F x₁ ρ₁ k, ¬ (SR F (rad N) b k (rep gT.gridMesh F.M k n) (loc (Bw x₁ ρ₂) (E ω)) ∧
      ∀ c ∈ DD F T N r G (rad N) k (rep gT.gridMesh F.M k n) (loc (Bw x₁ ρ₂) (E ω)), ω ∈ bad c)) :
    P546.TrialCover O (Metric.closedBall x₁ ρ₁) G (rad N) (fun c => P546.trialPair c (E ω) ∈ T ∧ ω ∉ bad c) := by
  set p := loc (Bw x₁ ρ₂) (E ω) with hp
  have hWO : points (Bw x₁ ρ₂) ⊆ O := Metric.ball_subset_closedBall.trans hO
  refine ⟨(Finset.range (JJ N + 1)).biUnion fun k => (cls F x₁ ρ₁ k).biUnion fun n =>
    (DD F T N r G (rad N) k (rep gT.gridMesh F.M k n) p).filter fun c => ω ∉ bad c, fun c hc => ?_, fun x hx => ?_⟩
  · simp only [Finset.mem_biUnion] at hc
    obtain ⟨k, -, n, hn, hc⟩ := hc
    obtain ⟨hc, hb⟩ := Finset.mem_filter.1 hc
    obtain ⟨hc, -, hT⟩ := Finset.mem_filter.1 hc
    have hL := lc_cls F H hn
    rw [locW_loc (in_CD F hL hc)] at hT
    obtain ⟨j, hj, hr, l, hl, hG, rfl⟩ := (mem_CD F).1 hc
    refine ⟨?_, ?_, clear_of F hWO (hL j hj.le hr) _, hT, hb⟩
    · rw [act_eq, shell_cd]; exact hG
    · rw [act_eq, shell_cd]; exact hr
  · have hx' : ‖x - x₁‖ ≤ ρ₁ := by rw [← dist_eq_norm]; exact hx
    have hxR := norm_le H hx'
    have hm := F.mesh.1
    have hJ : 5 / 4 * b ≤ AW F p (JJ N) (idx F x (JJ N)) := by
      by_contra h
      exact h1 ⟨_, ci_box hm F.hM2 (by unfold Fix.R'; linarith) _, ⟨x, hx', rfl⟩, not_le.1 h⟩
    have hex : ∃ k, rr F.M k ≤ rad N ∧ 5 / 4 * b ≤ AW F p k (idx F x k) := ⟨JJ N, rrJ F H.one, hJ⟩
    set k := Nat.find hex with hk
    obtain ⟨hk1, hk2⟩ := Nat.find_spec hex
    have hkJ : k ≤ JJ N := Nat.find_min' hex ⟨rrJ F H.one, hJ⟩
    set n : ℤ × ℤ := (fi gT.gridMesh F.M x.re k, fi gT.gridMesh F.M x.im k) with hn
    have hzx : ‖rep gT.gridMesh F.M k n - x‖ ≤ 2 * gT.gridMesh := rep_near hm F.hM2 x k
    have hzR : ‖rep gT.gridMesh F.M k n‖ ≤ F.R' := by
      have : ‖rep gT.gridMesh F.M k n‖ ≤ ‖rep gT.gridMesh F.M k n - x‖ + ‖x‖ := by simpa using norm_add_le (rep gT.gridMesh F.M k n - x) x
      unfold Fix.R'; linarith
    have hnc : n ∈ cls F x₁ ρ₁ k := Finset.mem_filter.2 ⟨Finset.mem_filter.2 ⟨fi_box hm F.hM2 hxR k, hzR⟩, x, hx', rfl⟩
    have hkr : k ∈ Finset.range (JJ N + 1) := Finset.mem_range.2 (by omega)
    have h3 := h2 k hkr n hnc
    have hS : SR F (rad N) b k (rep gT.gridMesh F.M k n) p := by
      refine ⟨hk1, by rw [idx_rep F x le_rfl]; exact hk2, fun j hj hr => ?_⟩
      rw [idx_rep F x hj.le]
      by_contra h
      exact Nat.find_min hex hj ⟨hr, not_lt.1 h⟩
    push Not at h3
    obtain ⟨c, hc, hb⟩ := h3 hS
    refine ⟨c, Finset.mem_biUnion.2 ⟨k, hkr, Finset.mem_biUnion.2 ⟨n, hnc, Finset.mem_filter.2 ⟨hc, hb⟩⟩⟩, ?_⟩
    obtain ⟨j, hj, -, l, -, -, rfl⟩ := (mem_CD F).1 (Finset.mem_filter.1 hc).1
    rw [act_eq, shell_cd, idx_rep F x hj.le, dist_comm, dist_eq_norm]
    have h4 := idx_near F x j
    rw [mesh_eq] at h4
    have := rr_pos F.hM2 j
    simp only; linarith

/-- The sum of the products over the cells of the disk. -/
def Psi {W : Window} (x₁ : ℂ) (ρ₁ : ℝ) (Φ : ℤ → LocalPair Uw → ℝ≥0∞) (T : Set (LocalPair Uw)) (N r : ℕ) (G : Finset ℤ) (b : ℝ)
    (p : LocalPair W) : ℝ≥0∞ :=
  ∑ k ∈ Finset.range (JJ N + 1), ∑ n ∈ cls F x₁ ρ₁ k, psi F Φ T N r G (rad N) b k (rep gT.gridMesh F.M k n) p

variable {Φ : ℤ → LocalPair Uw → ℝ≥0∞}

theorem meas_Psi (H : Fit (Rl := Rl) x₁ ρ₁ ρ₂ N) (hΦ : ∀ i, Measurable (Φ i)) (hT : MeasurableSet T) (r : ℕ) (G : Finset ℤ) (b : ℝ) :
    Measurable (Psi F (W := Bw x₁ ρ₂) x₁ ρ₁ Φ T N r G b) := by
  unfold Psi
  exact Finset.measurable_sum _ fun k _ => Finset.measurable_sum _ fun n hn => meas_psi F hΦ hT (lc_cls F H hn)

theorem int_Psi (H : Fit (Rl := Rl) x₁ ρ₁ ρ₂ N) (hΦ : ∀ i, Measurable (Φ i)) (hT : MeasurableSet T) (r : ℕ) (G : Finset ℤ) (b : ℝ)
    {X : Type*} [MeasurableSpace X] (m : Measure X) {f : X → LocalPair (Bw x₁ ρ₂)} (hf : Measurable f) :
    ∫⁻ x, Psi F x₁ ρ₁ Φ T N r G b (f x) ∂m = ∑ k ∈ Finset.range (JJ N + 1), ∑ n ∈ cls F x₁ ρ₁ k,
      ∫⁻ x, psi F Φ T N r G (rad N) b k (rep gT.gridMesh F.M k n) (f x) ∂m := by
  have h1 : ∀ k, ∀ n ∈ cls F x₁ ρ₁ k, Measurable fun x => psi F Φ T N r G (rad N) b k (rep gT.gridMesh F.M k n) (f x) :=
    fun k n hn => (meas_psi F hΦ hT (lc_cls F H hn)).comp hf
  unfold Psi
  rw [lintegral_finsetSum _ fun k _ => Finset.measurable_sum _ (h1 k)]
  exact Finset.sum_congr rfl fun k _ => lintegral_finsetSum _ (h1 k)

/-- The rare event of the window. -/
def Rare {W : Window} (x₁ : ℂ) (ρ₁ : ℝ) (Φ : ℤ → LocalPair Uw → ℝ≥0∞) (T : Set (LocalPair Uw)) (N r : ℕ) (G : Finset ℤ) (b : ℝ) (η : ℝ≥0∞) :
    Set (LocalPair W) := {p | lowW F x₁ ρ₁ (JJ N) b p} ∪ {p | η ≤ Psi F x₁ ρ₁ Φ T N r G b p}

theorem meas_Rare (H : Fit (Rl := Rl) x₁ ρ₁ ρ₂ N) (hΦ : ∀ i, Measurable (Φ i)) (hT : MeasurableSet T) (r : ℕ) (G : Finset ℤ) (b : ℝ) (η : ℝ≥0∞) :
    MeasurableSet (Rare F (W := Bw x₁ ρ₂) x₁ ρ₁ Φ T N r G b η) :=
  (meas_lowW F _ _).union (measurableSet_le measurable_const (meas_Psi F H hΦ hT r G b))

theorem mu_disk [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ] (hE : Measurable E) (hP : Prods μ E Φ bad O)
    (H : Fit (Rl := Rl) x₁ ρ₁ ρ₂ N) (hO : Metric.closedBall x₁ ρ₂ ⊆ O) (hΦ : ∀ i, Measurable (Φ i)) (hT : MeasurableSet T)
    (r : ℕ) (G : Finset ℤ) (b : ℝ) (η : ℝ≥0∞) :
    μ {ω | ¬ P546.TrialCover O (Metric.closedBall x₁ ρ₁) G (rad N) (fun c => P546.trialPair c (E ω) ∈ T ∧ ω ∉ bad c)} ≤
      μ.map (fun ω => loc (Bw x₁ ρ₂) (E ω)) (Rare F x₁ ρ₁ Φ T N r G b η) + η := by
  have hWO : points (Bw x₁ ρ₂) ⊆ O := Metric.ball_subset_closedBall.trans hO
  have mR := meas_Rare F H hΦ hT r G b η
  have mp : Measurable fun ω => loc (Bw x₁ ρ₂) (E ω) := (meas_loc _).comp hE
  let B : Set (PlaneField × AuxiliaryField) := loc (Bw x₁ ρ₂) ⁻¹' (Rare F x₁ ρ₁ Φ T N r G b η)ᶜ
  have mB : MeasurableSet B := meas_loc _ mR.compl
  let A : ℕ → ℤ × ℤ → Set Ω := fun k n => E ⁻¹' B ∩ {ω | SR F (rad N) b k (rep gT.gridMesh F.M k n) (loc (Bw x₁ ρ₂) (E ω)) ∧
      ∀ c ∈ DD F T N r G (rad N) k (rep gT.gridMesh F.M k n) (loc (Bw x₁ ρ₂) (E ω)), ω ∈ bad c}
  have hsub : {ω | ¬ P546.TrialCover O (Metric.closedBall x₁ ρ₁) G (rad N) (fun c => P546.trialPair c (E ω) ∈ T ∧ ω ∉ bad c)} ⊆
      (fun ω => loc (Bw x₁ ρ₂) (E ω)) ⁻¹' (Rare F x₁ ρ₁ Φ T N r G b η) ∪ ⋃ k ∈ Finset.range (JJ N + 1), ⋃ n ∈ cls F x₁ ρ₁ k, A k n := by
    intro ω hω
    by_contra hno
    rw [mem_union, not_or] at hno
    refine hω (det F H hO (r := r) (b := b) (fun h => hno.1 (Or.inl h)) fun k hk n hn h => hno.2 ?_)
    exact mem_iUnion₂.2 ⟨k, hk, mem_iUnion₂.2 ⟨n, hn, hno.1, h⟩⟩
  refine (measure_mono hsub).trans ((measure_union_le _ _).trans (add_le_add (Measure.map_apply mp mR).ge ?_))
  calc _ ≤ ∑ k ∈ Finset.range (JJ N + 1), ∑ n ∈ cls F x₁ ρ₁ k, μ (A k n) :=
        (measure_biUnion_finset_le _ _).trans (Finset.sum_le_sum fun k _ => measure_biUnion_finset_le _ _)
    _ ≤ ∑ k ∈ Finset.range (JJ N + 1), ∑ n ∈ cls F x₁ ρ₁ k,
        ∫⁻ ω in E ⁻¹' B, psi F Φ T N r G (rad N) b k (rep gT.gridMesh F.M k n) (loc (Bw x₁ ρ₂) (E ω)) ∂μ :=
        Finset.sum_le_sum fun k _ => Finset.sum_le_sum fun n hn => mu_cell F hE hP hT hWO (lc_cls F H hn) mB
    _ = ∫⁻ ω in E ⁻¹' B, Psi F x₁ ρ₁ Φ T N r G b (loc (Bw x₁ ρ₂) (E ω)) ∂μ := by
        exact (int_Psi F H hΦ hT r G b _ mp).symm
    _ ≤ ∫⁻ _ω in E ⁻¹' B, η ∂μ := setLIntegral_mono measurable_const fun ω hω => (not_le.1 fun h => hω (Or.inr h)).le
    _ ≤ η := by
        rw [setLIntegral_const]
        exact (mul_le_mul' le_rfl prob_le_one).trans (mul_one η).le

/-- The window lies well inside the big disk. -/
theorem win (H : Fit (Rl := Rl) x₁ ρ₁ ρ₂ N) {y : ℂ} (hy : y ∈ Metric.closedBall x₁ ρ₂) : ‖y‖ < F.Rb := by
  rw [Metric.mem_closedBall, dist_eq_norm] at hy
  have h1 : ‖y‖ ≤ ‖y - x₁‖ + ‖x₁‖ := by simpa using norm_add_le (y - x₁) x₁
  have := F.hRb; have := F.hRl; have := F.mesh.1; have := F.e.hϱ; have := H.lR; have := H.l0; have := H.l2
  linarith

/-- **The rare event under the reference law.** -/
theorem ref_disk (H : Fit (Rl := Rl) x₁ ρ₁ ρ₂ N) (hΦ : ∀ i, Measurable (Φ i)) (hΦ1 : ∀ i f, Φ i f ≤ 1) (hT : MeasurableSet T)
    {r : ℕ} {G : Finset ℤ} {b ζ : ℝ} {η d : ℝ≥0∞} (hη : η ≠ 0) (hη' : η ≠ ⊤)
    (hG : ∀ i ∈ G, (ShellTests.mk cat1 draw1 (EV Φ T)).prototypeFailure 6 i ≤ ENNReal.ofReal F.q₀)
    (hyb : labelHeight gT.displacement N - F.w / 4 ≤ 5 / 4 * b)
    (hb0 : 0 ≤ b) (hb : (F.P N r).u (F.P N r).n - (F.P N r).w ≤ b) (hu : (F.P N r).u0 ≤ b) (hζ : 0 ≤ ζ)
    (hcard : 2 * ζ ≤ (((Finset.range (F.P N r).n).filter fun l => ((N + r + F.q * l : ℕ) : ℤ) ∈ G).card : ℝ))
    (d1 : omLaw F.Rb (F.low (JJ N) b) ≤ d) (d2 : omLaw F.Rb (F.high (rad N) (labelHeight gT.displacement N - F.w / 4)) ≤ d)
    (d3 : ∑ k ∈ Finset.range (JJ N + 1), ∑ n ∈ F.cells k, omLaw F.Rb (F.badn N r G (EV Φ T) b ζ k n) ≤ d) :
    ((S01.diskLaw 0 F.Rb).prod (S01.diskLaw 0 F.Rb)).map (readPair (Bw x₁ ρ₂)) (Rare F x₁ ρ₁ Φ T N r G b η) ≤ d + d + d / η := by
  have hpd := P53.disk_probability 0 F.hRb0
  have hW : Bw x₁ ρ₂ ≤ Dk F.Rb := fun y hy => mem_Dk.2 (win F H (Metric.ball_subset_closedBall hy))
  have mr := meas_read F hW
  have mPsi := (meas_Psi F H hΦ hT r G b).comp mr
  set y := labelHeight gT.displacement N - F.w / 4 with hy
  set ν := (S01.diskLaw 0 F.Rb).prod (S01.diskLaw 0 F.Rb) with hν
  have up : ∀ {A : Set (Fld (Dk F.Rb) × Fld (Dk F.Rb))}, MeasurableSet A → ν A = omLaw F.Rb (Prod.fst ⁻¹' A) := fun mA =>
    (measurePreserving_fst.measure_preimage mA.nullMeasurableSet).symm
  rw [Measure.map_apply mr (meas_Rare F H hΦ hT r G b η)]
  have hsub : readPair (Bw x₁ ρ₂) ⁻¹' (Rare F x₁ ρ₁ Φ T N r G b η) ⊆
      ({f | lowW F x₁ ρ₁ (JJ N) b (readPair (Bw x₁ ρ₂) f)} ∪ hi F (rad N) y) ∪
        ({f | η ≤ Psi F x₁ ρ₁ Φ T N r G b (readPair (Bw x₁ ρ₂) f)} ∩ (hi F (rad N) y)ᶜ) := by
    rintro f (h | h)
    · exact Or.inl (Or.inl h)
    · by_cases h1 : f ∈ hi F (rad N) y
      · exact Or.inl (Or.inr h1)
      · exact Or.inr ⟨h, h1⟩
  refine (measure_mono hsub).trans ((measure_union_le _ _).trans (add_le_add ((measure_union_le _ _).trans (add_le_add ?_ ?_)) ?_))
  · refine (up (mr (meas_lowW F _ _))).le.trans ((measure_mono ?_).trans d1)
    rintro s ⟨n, hn, ⟨x, hx, rfl⟩, h⟩
    exact ⟨_, hn, by rw [← AW_AA F hW s (near_ball F H hx (rrJ F H.one))]; exact h⟩
  · rw [up (meas_hi F _ _)]; exact d2
  · refine (Measure.restrict_apply (μ := ν) (measurableSet_le measurable_const mPsi)).symm.le.trans ?_
    refine (meas_ge_le_lintegral_div mPsi.aemeasurable hη hη').trans (ENNReal.div_le_div_right (le_trans (b := ∑ k ∈ Finset.range (JJ N + 1),
      ∑ n ∈ cls F x₁ ρ₁ k, omLaw F.Rb (Qv F Φ T N r G (rad N) y b k (rep gT.gridMesh F.M k n) (Bw x₁ ρ₂))) (le_of_eq ?_) (le_trans ?_ d3)) _)
    · refine (int_Psi F H hΦ hT r G b _ mr).trans ?_
      exact Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun n hn => mean_eq F hΦ hΦ1 hT hW (lc_cls F H hn)
    · refine Finset.sum_le_sum fun k _ => (Finset.sum_le_sum fun n hn => measure_mono (sub_bad F hΦ hT hW (ζ := ζ) hG hy hyb hb0 hb hu hζ hcard
        (Finset.mem_filter.1 hn).1 (lc_cls F H hn))).trans (Finset.sum_le_sum_of_subset (Finset.filter_subset _ _))

end CriticalFK.P1744
