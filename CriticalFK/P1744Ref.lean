import CriticalFK.P1744Cell

/-! P1744: under the reference law the mean of the product of the bounds of a stopped cell is at most the probability of the bad events of the chain. -/
noncomputable section
open Set MeasureTheory ProbabilityTheory Filter Topology IGBlueprint
open scoped ENNReal NNReal Classical BigOperators
namespace CriticalFK.P1744
open MoT.S03S2 S10 S15 P348

variable {Rl : ℝ} (F : FT Rl)

/-- At a generation with radius above ρ some reading is high; read from the first field. -/
def hi (ρ y : ℝ) : Set (Fld (Dk F.Rb) × Fld (Dk F.Rb)) :=
  {f | ∃ j, ρ < rr F.M j ∧ ∃ n ∈ box F.R' gT.gridMesh F.M j,
    y ≤ -(quantumCircle f.1 (lat gT.gridMesh F.M j n) (rr F.M j * F.e.Ro) + 2 * Real.log (rr F.M j))}

theorem hi_high (ρ y : ℝ) (s : Om F.Rb) : s.1 ∈ hi F ρ y ↔ s ∈ F.high ρ y := Iff.rfl

theorem meas_hi (ρ y : ℝ) : MeasurableSet (hi F ρ y) := by
  have e : hi F ρ y = ⋃ j : ℕ, {_f | ρ < rr F.M j} ∩ ⋃ n ∈ box F.R' gT.gridMesh F.M j,
      {f | y ≤ -(quantumCircle f.1 (lat gT.gridMesh F.M j n) (rr F.M j * F.e.Ro) + 2 * Real.log (rr F.M j))} := by ext f; simp [hi]
  rw [e]
  exact MeasurableSet.iUnion fun j => (MeasurableSet.const _).inter (Finset.measurableSet_biUnion _ fun n _ =>
    measurableSet_le measurable_const (((P40.measurable_circle _ _ _).comp measurable_fst).add_const _).neg)

variable {W : Window} {Φ : ℤ → LocalPair Uw → ℝ≥0∞} {T : Set (LocalPair Uw)}

/-- The seed of the code c lies below the bound. -/
def under (Φ : ℤ → LocalPair Uw → ℝ≥0∞) (p : LocalPair W) (c : GridCode) (u : GridCode → ℕ → ℝ) : Prop :=
  ENNReal.ofReal (u c 0) < Φ (gridShell gT c).label (locW Uw gT p c)

/-- The seeds are independent. -/
theorem seeds (hΦ1 : ∀ i f, Φ i f ≤ 1) (p : LocalPair W) (C : Finset GridCode) :
    shellSeedLaw {u | ∀ c ∈ C, under Φ p c u} = ∏ c ∈ C, Φ (gridShell gT c).label (locW Uw gT p c) := by
  let t : GridCode → Set (ℕ → ℝ) := fun c => {v | ENNReal.ofReal (v 0) < Φ (gridShell gT c).label (locW Uw gT p c)}
  have m0 : ∀ c, MeasurableSet {u : ℝ | ENNReal.ofReal u < Φ (gridShell gT c).label (locW Uw gT p c)} := fun c =>
    measurableSet_lt ENNReal.measurable_ofReal measurable_const
  have mt : ∀ c ∈ C, MeasurableSet (t c) := fun c _ => (measurable_pi_apply (0 : ℕ) : Measurable fun v : ℕ → ℝ => v 0) (m0 c)
  have e : {u : GridCode → ℕ → ℝ | ∀ c ∈ C, under Φ p c u} = Set.pi C t := rfl
  rw [e, shellSeedLaw, Measure.infinitePi_pi _ mt]
  refine Finset.prod_congr rfl fun c _ => ?_
  have h := (measurePreserving_eval_infinitePi (fun _ : ℕ => phaseLaw) 0).measure_preimage (m0 c).nullMeasurableSet
  exact h.trans (phase_lt (hΦ1 _ _))

/-- The event of the reference space. -/
def Qv (Φ : ℤ → LocalPair Uw → ℝ≥0∞) (T : Set (LocalPair Uw)) (N r : ℕ) (G : Finset ℤ) (ρ y b : ℝ) (k : ℕ) (z : ℂ) (W : Window) : Set (Om F.Rb) :=
  {s | s.1 ∉ hi F ρ y ∧ SR F ρ b k z (readPair W s.1) ∧ ∀ c ∈ DD F T N r G ρ k z (readPair W s.1), under Φ (readPair W s.1) c s.2}

theorem meas_read (hW : W ≤ Dk F.Rb) : Measurable (readPair W (D := Dk F.Rb)) := by
  have mR : Measurable (restrictField (U := Dk F.Rb) W) := Lib.N2_3R.measurable_restrictField hW
  exact (mR.comp measurable_fst).prodMk ((Lib.N21_2Fin.measurable_reduce _).comp (mR.comp measurable_snd))

theorem meas_Qv (hΦ : ∀ i, Measurable (Φ i)) (hT : MeasurableSet T) (hW : W ≤ Dk F.Rb) {N r : ℕ} {G : Finset ℤ} {ρ y b : ℝ} {k : ℕ} {z : ℂ}
    (h : Lc F W ρ k z) : MeasurableSet (Qv F Φ T N r G ρ y b k z W) := by
  have mr : Measurable fun s : Om F.Rb => readPair W s.1 := (meas_read F hW).comp measurable_fst
  have e : Qv F Φ T N r G ρ y b k z W = (Prod.fst ⁻¹' (hi F ρ y)ᶜ) ∩ ((fun s : Om F.Rb => readPair W s.1) ⁻¹' {p | SR F ρ b k z p} ∩
      ⋂ c ∈ CD F N r G ρ k z, ((fun s : Om F.Rb => readPair W s.1) ⁻¹' {p | Al F p c ∧ locW Uw gT p c ∈ T})ᶜ ∪ {s | under Φ (readPair W s.1) c s.2}) := by
    ext s; simp only [Qv, DD, Finset.mem_filter, mem_ofPred_eq, mem_inter_iff, mem_preimage, mem_compl_iff, mem_iInter, mem_union, and_imp]
    refine and_congr Iff.rfl (and_congr Iff.rfl (forall₂_congr fun c _ => ?_))
    tauto
  rw [e]
  refine ((meas_hi F ρ y).compl.preimage measurable_fst).inter ((mr (meas_SR F ρ b k z)).inter (Finset.measurableSet_biInter _ fun c hc => ?_))
  refine (mr (meas_in F hT (in_CD F h hc))).compl.union ?_
  exact measurableSet_lt ((measurable_pi_apply 0).comp ((measurable_pi_apply c).comp measurable_snd)).ennreal_ofReal
    ((hΦ _).comp ((measurable_locW Uw_ne (in_CD F h hc)).comp mr))

/-- The mean of the product is a probability of the reference space. -/
theorem mean_eq (hΦ : ∀ i, Measurable (Φ i)) (hΦ1 : ∀ i f, Φ i f ≤ 1) (hT : MeasurableSet T) (hW : W ≤ Dk F.Rb) {N r : ℕ} {G : Finset ℤ} {ρ y b : ℝ}
    {k : ℕ} {z : ℂ} (h : Lc F W ρ k z) :
    ∫⁻ f in (hi F ρ y)ᶜ, psi F Φ T N r G ρ b k z (readPair W f) ∂(S01.diskLaw 0 F.Rb).prod (S01.diskLaw 0 F.Rb) =
      omLaw F.Rb (Qv F Φ T N r G ρ y b k z W) := by
  have hP := P53.disk_probability 0 F.hRb0
  rw [omLaw, Measure.prod_apply (meas_Qv F hΦ hT hW h), ← lintegral_indicator (meas_hi F ρ y).compl]
  refine lintegral_congr fun f => ?_
  by_cases h1 : f ∈ hi F ρ y
  · have e : Prod.mk f ⁻¹' Qv F Φ T N r G ρ y b k z W = ∅ := by ext u; simp [Qv, h1]
    rw [indicator_of_notMem (by simpa using h1), e, measure_empty]
  rw [indicator_of_mem h1]
  by_cases h2 : SR F ρ b k z (readPair W f)
  · have e : Prod.mk f ⁻¹' Qv F Φ T N r G ρ y b k z W = {u | ∀ c ∈ DD F T N r G ρ k z (readPair W f), under Φ (readPair W f) c u} := by
      ext u; simp [Qv, h1, h2]
    rw [e, seeds hΦ1, psi, ite_eq_left h2]
  · have e : Prod.mk f ⁻¹' Qv F Φ T N r G ρ y b k z W = ∅ := by ext u; simp [Qv, h2]
    rw [e, measure_empty, psi, ite_eq_right h2]

theorem AW_AA (hW : W ≤ Dk F.Rb) (s : Om F.Rb) {j : ℕ} {n : ℤ × ℤ}
    (h : Metric.closedBall (lat gT.gridMesh F.M j n) (2 * (rr F.M j * F.e.Ro)) ⊆ points W) :
    AW F (readPair W s.1) j n = AA gT.gridMesh F.M F.e.Ro s j n := by
  have hr := rr_pos F.hM2 j
  have e : quantumCircle (readPair W s.1).1 (lat gT.gridMesh F.M j n) (rr F.M j * F.e.Ro) =
      quantumCircle s.1.1 (lat gT.gridMesh F.M j n) (rr F.M j * F.e.Ro) :=
    MoT.S03A2.qc_window hW s.1.1 (mul_pos hr F.e.hRo) h
  unfold AW AA; rw [e]

theorem locW_locO (hW : W ≤ Dk F.Rb) {c : GridCode} (h : In Uw W gT c) (s : Om F.Rb) : locW Uw gT (readPair W s.1) c = locO Uw gT s c := by
  refine Prod.ext ?_ ?_
  · change shift (MoT.S03F1.comp Uw _ (restrictField W s.1.1)) _ = shift (MoT.S03F1.comp Uw _ s.1.1) _
    rw [comp_rest h.conf hW]
  · change scalarPullback W Uw _ (reduceField commonPeriod (restrictField W s.1.2)) = reduceField commonPeriod _
    rw [pull_red Uw_ne h.conf, comp_rest h.conf hW]

theorem arith {A x e u0 u L w y : ℝ} (a3 : -e ≤ A - x) (a2 : e ≤ w / 8) (a4 : -(w / 8) ≤ x - u) (a5 : u0 ≤ u) (a6 : L ≤ u0)
    (hy : y = L - w / 4) : y ≤ A := by linarith

/-- **If all aligned codes of a stopped cell fail, the cell is bad.** -/
theorem sub_bad (hΦ : ∀ i, Measurable (Φ i)) (hT : MeasurableSet T) (hW : W ≤ Dk F.Rb) {N r : ℕ} {G : Finset ℤ} {ρ y b ζ : ℝ} {k : ℕ} {n : ℤ × ℤ}
    (hG : ∀ i ∈ G, (ShellTests.mk cat1 draw1 (EV Φ T)).prototypeFailure 6 i ≤ ENNReal.ofReal F.q₀)
    (hy : y = labelHeight gT.displacement N - F.w / 4) (hyb : y ≤ 5 / 4 * b)
    (hb0 : 0 ≤ b) (hb : (F.P N r).u (F.P N r).n - (F.P N r).w ≤ b) (hu : (F.P N r).u0 ≤ b) (hζ : 0 ≤ ζ)
    (hcard : 2 * ζ ≤ (((Finset.range (F.P N r).n).filter fun l => ((N + r + F.q * l : ℕ) : ℤ) ∈ G).card : ℝ))
    (hn : n ∈ F.cells k) (h : Lc F W ρ k (rep gT.gridMesh F.M k n)) :
    Qv F Φ T N r G ρ y b k (rep gT.gridMesh F.M k n) W ⊆ F.badn N r G (EV Φ T) b ζ k n := by
  rintro s ⟨hhi, ⟨hS1, hS2, hS3⟩, hfail⟩
  set z := rep gT.gridMesh F.M k n with hzdef
  have hzR : ‖z‖ ≤ F.R' := (Finset.mem_filter.1 hn).2
  have hz : ‖z‖ + F.e.ϱ ≤ F.Rb := by
    have := F.hRb; have := F.hRl; have := F.mesh.1; unfold Fix.R' at hzR; linarith
  refine ⟨hz, ?_⟩
  by_contra hc'
  have hE := EV_meas hΦ hT
  have hFine : (F.cl z hz).Fine (F.ch N r G (EV Φ T) z) s := by
    by_contra h; exact hc' (Or.inl (Or.inl (Or.inl (Or.inl h))))
  have K := F.link N r G (EV Φ T) z hz
  have O := F.ok N r hE hG z
  have hbox : ∀ j, (F.cl z hz).kk j ∈ box F.R' gT.gridMesh (F.cl z hz).M j := fun j => ci_box F.mesh.1 F.hM2 hzR j
  have hA : ∀ j ≤ k, rr F.M j ≤ ρ → AA gT.gridMesh (F.cl z hz).M F.e.Ro s j ((F.cl z hz).kk j) = AW F (readPair W s.1) j (idx F z j) :=
    fun j hj hr => (AW_AA F hW s (h j hj hr)).symm
  have h4 := K.stop O hFine hb0 hb hu (k := k) (hS2.trans_eq (hA k le_rfl hS1).symm) (fun j hj => by
    by_cases hr : rr F.M j ≤ ρ
    · exact (hA j hj.le hr).trans_lt (hS3 j hj hr)
    · refine lt_of_lt_of_le ?_ hyb
      by_contra hno
      exact hhi ⟨j, not_le.1 hr, _, hbox j, not_lt.1 hno⟩)
  rcases h4 with h4 | h4 | h4 | ⟨p1, p2, p3⟩
  · exact hc' (Or.inl (Or.inl (Or.inl (Or.inr h4))))
  · exact hc' (Or.inl (Or.inl (Or.inr h4)))
  · exact hc' (Or.inl (Or.inr h4))
  have hz4 := fun h => hc' (Or.inr ⟨p1, p2, p3, h⟩)
  obtain ⟨l, hl1, hl2, hl3⟩ : ∃ l < (F.P N r).n, lb F N r l ∈ G ∧ (F.P N r).Hit ((F.cl z hz).q0 s.1).1 (fun j => Ch.ξ ((F.cl z hz).zn s j))
      ((F.ch N r G (EV Φ T) z).Ys ((F.cl z hz).zn s))
      (fun j => (F.ch N r G (EV Φ T) z).φ j ((F.cl z hz).q (F.ch N r G (EV Φ T) z) s j) ((F.cl z hz).zn s j)) k l := by
    by_contra hno
    push Not at hno
    refine hz4 (le_trans (by linarith) (hcard.trans (Nat.cast_le.2 (Finset.card_le_card fun l hl => ?_))))
    obtain ⟨a1, a2⟩ := Finset.mem_filter.1 hl
    exact Finset.mem_filter.2 ⟨a1, hno l (Finset.mem_range.1 a1) a2⟩
  obtain ⟨j, hj, hsel⟩ := K.hit_sel O hFine (k := k) (l := l) (J := k) (R := F.R') (Rc := F.R') (ρ := ρ) hl2 le_rfl hbox (fun j _ => by
      have h2 : ‖lat gT.gridMesh F.M j (idx F z j) - z‖ ≤ gT.gridMesh * rr F.M j := idx_near F z j
      have h3 : ‖lat gT.gridMesh F.M j (idx F z j)‖ ≤ ‖lat gT.gridMesh F.M j (idx F z j) - z‖ + ‖z‖ := by
        simpa using norm_add_le (lat gT.gridMesh F.M j (idx F z j) - z) z
      change ‖lat gT.gridMesh F.M j (idx F z j)‖ ≤ F.R' + gT.gridMesh * rr F.M j
      linarith) (fun j hj a1 a2 => by
      by_contra hr
      refine hhi ⟨j, not_le.1 hr, _, hbox j, ?_⟩
      have e1 : (F.P N r).path ((F.cl z hz).q0 s.1).1 (fun j => Ch.ξ ((F.cl z hz).zn s j)) ((F.ch N r G (EV Φ T) z).Ys ((F.cl z hz).zn s)) j =
        ((F.cl z hz).q (F.ch N r G (EV Φ T) z) s j).1 := (Ch.orb_fst (F.ch N r G (EV Φ T) z) _ _ j).symm
      change |((F.P N r).path _ _ _ j).x - (F.P N r).u l| ≤ F.w / 8 at a1
      change (F.P N r).e ((F.P N r).path _ _ _ j) _ ≤ F.w / 8 at a2
      rw [e1] at a1 a2
      have a3 := (abs_le.1 (K.circ0 O hFine j)).1; have a4 := abs_le.1 a1
      have a5 : (F.P N r).u0 ≤ (F.P N r).u l := by
        have : 0 ≤ F.w * (l : ℝ) := mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (Real.log_pos (by norm_num)).le) (Nat.cast_nonneg _)
        change _ ≤ (F.P N r).u0 + F.w * l; linarith
      have a6 : labelHeight gT.displacement N ≤ (F.P N r).u0 := by
        change labelHeight _ _ ≤ labelHeight _ ((N + r : ℕ) : ℤ)
        unfold labelHeight
        have : (0 : ℝ) ≤ r * Real.log 2 := mul_nonneg (Nat.cast_nonneg _) (Real.log_pos (by norm_num)).le
        push_cast; linarith
      change -((F.P N r).e ((F.cl z hz).q (F.ch N r G (EV Φ T) z) s j).1 _) ≤ _ at a3
      exact arith a3 a2 a4.1 a5 a6 hy) hl3
  obtain ⟨hcand, hal, hsuc, -⟩ := Finset.mem_filter.1 hsel
  have hrj : rr F.M j ≤ ρ := by
    have h5 := (Finset.mem_filter.1 hcand).2.1
    have e : gridShell gT (cd (F.cl z hz).k0 j ((F.cl z hz).kk j) (lb F N r l)) = _ := shell_cd F j (idx F z j) (lb F N r l)
    change (gridShell gT (cd (F.cl z hz).k0 j ((F.cl z hz).kk j) (lb F N r l))).radius ≤ ρ at h5
    rw [e] at h5; exact h5
  set c := cd F.k0 j (idx F z j) (lb F N r l) with hc
  have hcD : c ∈ CD F N r G ρ k z := (mem_CD F).2 ⟨j, hj, hrj, l, hl1, hl2, rfl⟩
  have hin := in_CD F h hcD
  have hs2 : locO Uw gT s c ∈ T ∧ Φ (gridShell gT c).label (locO Uw gT s c) ≤ ENNReal.ofReal (s.2 c 0) := hsuc 0 Nat.one_pos
  rw [← locW_locO F hW hin] at hs2
  have hal2 : Al F (readPair W s.1) c := (aligned_congr (MoT.S03A2.qc_window hW s.1.1 hin.circ.1 hin.circ.2)).2 hal
  exact absurd (hfail c (Finset.mem_filter.2 ⟨hcD, hal2, hs2.1⟩)) (not_lt.2 hs2.2)

end CriticalFK.P1744
