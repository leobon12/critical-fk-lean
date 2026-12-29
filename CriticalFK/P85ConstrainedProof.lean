import CriticalFK.P85Constrained

/-! The four clauses of U3.constrained, from U3.scaling alone. -/
noncomputable section
open Real MeasureTheory Filter Set
open scoped Topology ENNReal Classical
namespace CriticalFK.P85
open CriticalFK.S03

theorem constraint_unit {n k l : ℕ} (hn : 1 ≤ n) {D : Disk k × Disk l}
    (hD : D ∈ volumeConstraint n k l) : (diskVolume D.1 : ℝ)/(2*n) ∈ Icc (0:ℝ) 1 := by
  have hn0 : (0:ℝ) < n := by exact_mod_cast hn
  refine ⟨by positivity, ?_⟩
  rw [div_le_one (by positivity)]
  have h' : (diskVolume D.1 : ℤ) + diskVolume D.2 = 2*(n:ℤ)-k-l := hD
  exact_mod_cast (show diskVolume D.1 ≤ 2*n by omega)

theorem setMeas {k l : ℕ} (s : Set (Disk k × Disk l)) : MeasurableSet s :=
  s.to_countable.measurableSet

theorem constrainedArea_compl {n : ℕ} (hn : 1 ≤ n) (k l : ℕ) :
    constrainedArea n k l (Icc 0 1)ᶜ = 0 := by
  rw [constrainedArea, Measure.smul_apply, Measure.map_apply (measurable_of_countable _)
    measurableSet_Icc.compl, constrainedPair, Measure.restrict_apply (setMeas _)]
  have : (fun D : Disk k × Disk l => (diskVolume D.1 : ℝ)/(2*n)) ⁻¹' (Icc 0 1)ᶜ ∩
      volumeConstraint n k l = ∅ := by
    refine eq_empty_of_forall_notMem fun D hD => hD.1 (constraint_unit hn hD.2)
  rw [this]; simp

theorem constrainedArea_integral {n : ℕ} (hn : 1 ≤ n) (k l : ℕ) {g : ℝ → ℝ}
    (hg : ContinuousOn g (Icc 0 1)) :
    ∫ u, g u ∂constrainedArea n k l = core n k l (fun j => g (clip (j/(2*n)))) := by
  have hm : AEStronglyMeasurable g ((constrainedPair n k l).map
      (fun D => (diskVolume D.1 : ℝ)/(2*n))) := by
    have e : ((constrainedPair n k l).map (fun D => (diskVolume D.1 : ℝ)/(2*n))).restrict
        (Icc 0 1) = (constrainedPair n k l).map (fun D => (diskVolume D.1 : ℝ)/(2*n)) := by
      refine Measure.restrict_eq_self_of_ae_mem ?_
      refine (ae_map_iff (p := fun x => x ∈ Icc (0:ℝ) 1)
        (measurable_of_countable _).aemeasurable measurableSet_Icc).mpr ?_
      rw [constrainedPair, ae_restrict_iff' (setMeas _)]
      exact ae_of_all _ fun D hD => constraint_unit hn hD
    rw [← e]
    exact hg.aestronglyMeasurable measurableSet_Icc
  rw [constrainedArea, integral_smul_measure, integral_map
    (measurable_of_countable _).aemeasurable hm, constrainedPair, core,
    ← integral_indicator (setMeas _)]
  simp only [ENNReal.toReal_natCast, smul_eq_mul]
  congr 1
  refine integral_congr_ae (ae_of_all _ fun D => ?_)
  by_cases hD : D ∈ volumeConstraint n k l
  · simp only [indicator_of_mem hD, ite_eq_left hD, clip_eq (constraint_unit hn hD)]
  · simp only [indicator_of_notMem hD, ite_eq_right hD]

instance constrainedArea_finite (n k l : ℕ) : IsFiniteMeasure (constrainedArea n k l) := by
  unfold constrainedArea
  exact Measure.smul_finite _ (ENNReal.natCast_ne_top n)

theorem constrainedArea_mass {n : ℕ} (hn : 1 ≤ n) (k l : ℕ) :
    (constrainedArea n k l univ).toReal = core n k l (fun _ => 1) := by
  have h := constrainedArea_integral hn k l (g := fun _ => 1) continuousOn_const
  simpa [Measure.real] using h

theorem one_continuousOn : ContinuousOn (fun _ : ℝ × ℝ => (1:ℝ)) (Ioi 0 ×ˢ Icc 0 1) :=
  continuousOn_const

/-- The limiting masses are bounded on compact perimeter intervals. -/
theorem limit_bound {ψ : ℝ × ℝ → ℝ} (hψ : ContinuousOn ψ (Ioi 0 ×ˢ Icc 0 1)) {a : ℝ}
    (ha : 0 < a) (b : ℝ) : ∃ C : ℝ, 0 < C ∧ ∀ s ∈ Icc a b, |∫ v in (0:ℝ)..1, dens ψ s v| ≤ C := by
  obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn
    ((mass_continuousOn hψ).mono (show Icc a b ⊆ Ioi 0 from fun s hs => lt_of_lt_of_le ha hs.1))
  exact ⟨max C 1, by positivity, fun s hs => (hC s hs).trans (le_max_left _ _)⟩

theorem core_one_bound (h : U3_scaling) {a b : ℝ} (ha : 0 < a) (hab : a < b) :
    ∃ C : ℝ, ∃ N : ℕ, 0 < C ∧ 2 ≤ N ∧ ∀ n k l : ℕ, N ≤ n → scaleWindow a b n k →
      centralWindow k l → core n k l (fun _ => 1) ≤ C := by
  obtain ⟨C, hC, h1⟩ := limit_bound one_continuousOn ha b
  obtain ⟨N, hN2, hN⟩ := core_uniform h ha hab one_continuousOn one_pos
  refine ⟨C+1, N, by positivity, hN2, fun n k l hn hw hc => ?_⟩
  have h2 := (abs_le.mp (hN n k l hn hw hc)).2
  have h3 := (abs_le.mp (h1 _ hw)).2
  linarith

theorem density_continuous {s : ℝ} (hs : 0 < s) : Continuous fun y => d s y * d s (1-y) := by
  have e : (fun y => d s y * d s (1-y)) = dens (fun _ => 1) s := by
    funext y; simp [dens]
  rw [e]; exact dens_continuous one_continuousOn hs

instance limit_finite {s : ℝ} [hs : Fact (0 < s)] : IsFiniteMeasure (constrainedLimit s) := by
  unfold constrainedLimit
  refine isFiniteMeasure_withDensity_ofReal ?_
  have hc := density_continuous hs.out
  exact (hc.continuousOn.integrableOn_compact isCompact_Icc).2

theorem limit_integral {s : ℝ} (hs : 0 < s) (g : ℝ → ℝ) :
    ∫ u, g u ∂constrainedLimit s = ∫ v in (0:ℝ)..1, dens (fun p => g p.2) s v := by
  have hc := density_continuous hs
  rw [← dens_integral, constrainedLimit, integral_withDensity_eq_integral_toReal_smul
    hc.measurable.ennreal_ofReal (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
  refine integral_congr_ae (ae_of_all _ fun v => ?_)
  simp only [smul_eq_mul]
  rw [ENNReal.toReal_ofReal (mul_nonneg (d_nonneg _ _) (d_nonneg _ _))]
  ring

theorem weak_clause (h : U3_scaling) (k l : ℕ → ℕ) (s : ℝ) (hs : 0 < s)
    (hk : Tendsto (fun n => k n/B n) atTop (𝓝 s))
    (hc : ∀ᶠ n in atTop, centralWindow (k n) (l n)) :
    WeakLimit (fun n => constrainedArea n (k n) (l n)) (constrainedLimit s) := by
  have : Fact (0 < s) := ⟨hs⟩
  refine ⟨fun n => inferInstance, inferInstance, fun g => ?_⟩
  have hψ : ContinuousOn (fun p : ℝ × ℝ => g p.2) (Ioi 0 ×ˢ Icc 0 1) :=
    (g.continuous.comp continuous_snd).continuousOn
  have h1 := ((mass_continuousOn hψ).continuousAt (Ioi_mem_nhds hs)).tendsto.comp hk
  rw [limit_integral hs]
  rw [Metric.tendsto_atTop]
  intro e he
  obtain ⟨N₁, h₁⟩ := Metric.tendsto_atTop.mp h1 (e/2) (half_pos he)
  obtain ⟨N₂, hN2, h₂⟩ := core_uniform h (half_pos hs) (by linarith : s/2 < 2*s) hψ
    (show 0 < e/4 by positivity)
  obtain ⟨N₃, h₃⟩ := eventually_atTop.mp ((hk.eventually (Icc_mem_nhds
    (by linarith : s/2 < s) (by linarith : s < 2*s))).and hc)
  refine ⟨max N₁ (max N₂ N₃), fun n hn => ?_⟩
  have n1 := (le_max_left _ _).trans hn
  have n2 := ((le_max_left _ _).trans (le_max_right _ _)).trans hn
  have n3 := ((le_max_right _ _).trans (le_max_right _ _)).trans hn
  have a1 := h₁ n n1
  have a2 := h₂ n (k n) (l n) n2 (h₃ n n3).1 (h₃ n n3).2
  rw [constrainedArea_integral (by omega) _ _ g.continuous.continuousOn]
  rw [Real.dist_eq] at a1 ⊢
  have := abs_sub_le (core n (k n) (l n) (fun j => g (clip (j/(2*n)))))
    (∫ v in (0:ℝ)..1, dens (fun p => g p.2) (k n/B n) v)
    (∫ v in (0:ℝ)..1, dens (fun p => g p.2) s v)
  simp only [Function.comp_apply] at a1
  linarith

theorem ringWordLaw_univ (k l : ℕ) : (ringWordLaw k l).real univ = 1 := by
  have hne : Nonempty (RingWord k l) := by
    refine ⟨⟨fun i => decide (i.val < k), ?_⟩⟩
    simp only [decide_eq_true_eq]
    have : (Finset.univ.filter fun i : Fin (k+l) => i.val < k) =
        Finset.univ.map (Fin.castAddEmb l) := by
      ext i
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map]
      constructor
      · intro h; exact ⟨⟨i.val, h⟩, by ext; simp⟩
      · rintro ⟨j, rfl⟩; simp
    rw [this]; simp
  have : ringWordLaw k l univ = 1 := by
    simp only [ringWordLaw, Measure.smul_apply, Measure.finsetSum_apply, measure_univ,
      Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one, smul_eq_mul]
    exact ENNReal.inv_mul_cancel (by simp) (ENNReal.natCast_ne_top _)
  rw [Measure.real, this]; rfl

instance (k l : ℕ) : IsFiniteMeasure (ringWordLaw k l) := by
  unfold ringWordLaw
  have : IsFiniteMeasure (∑ w : RingWord k l, Measure.dirac w) := inferInstance
  by_cases h : Fintype.card (RingWord k l) = 0
  · have := Fintype.card_eq_zero_iff.mp h
    exact ⟨by simp [Set.eq_empty_of_isEmpty]⟩
  · exact Measure.smul_finite _ (ENNReal.inv_ne_top.mpr (by exact_mod_cast h))

instance (k l : ℕ) : IsFiniteMeasure (ringFillings k l) := by
  unfold ringFillings; infer_instance

theorem ring_core (n k l : ℕ) (G : ℕ → ℝ) :
    (n:ℝ) * ∫ q, (if q.2 ∈ volumeConstraint n k l then G (diskVolume q.2.1) else 0)
      ∂ringFillings k l = core n k l G := by
  have := integral_fun_snd (μ := ringWordLaw k l) (ν := independentDisks k l)
    (fun D => if D ∈ volumeConstraint n k l then G (diskVolume D.1) else 0)
  rw [ringFillings, this, ringWordLaw_univ, one_smul]; rfl

theorem ring_integrable {k l : ℕ} {g : RingWord k l × (Disk k × Disk l) → ℝ} {C : ℝ}
    (hg : ∀ q, |g q| ≤ C) : Integrable g (ringFillings k l) :=
  Integrable.of_bound (measurable_of_countable g).aestronglyMeasurable C (ae_of_all _ hg)

theorem side_clause (h : U3_scaling) (a b : ℝ) (ha : 0 < a) (hab : a < b) (ψ : ℝ × ℝ → ℝ)
    (hψ : ContinuousOn ψ (Ioi 0 ×ˢ Icc 0 1)) (eps : ℝ) (heps : 0 < eps) : ∃ N : ℕ,
    ∀ n k l : ℕ, N ≤ n → scaleWindow a b n k → centralWindow k l →
    ∀ u : RingWord k l × (Disk k × Disk l) → ℝ,
    (∀ q, q.2 ∈ volumeConstraint n k l →
      0 ≤ u q ∧ u q ≤ 1 ∧
      |u q-diskVolume q.2.1/(2*(n:ℝ))| ≤ (k+l:ℕ)/(2*(n:ℝ))) →
    |(n:ℝ)*(∫ q, if q.2 ∈ volumeConstraint n k l then ψ (k/B n,u q) else 0
        ∂ringFillings k l) -
      ∫ v in Icc (0:ℝ) 1, ψ (k/B n,v)*d (k/B n) v*d (k/B n) (1-v)| ≤ eps := by
  obtain ⟨C, N₁, hC, -, h₁⟩ := core_one_bound h ha hab
  obtain ⟨N₂, hN2, h₂⟩ := core_uniform h ha hab hψ (half_pos heps)
  obtain ⟨A, -, hA⟩ := test_bound hψ ha b
  have hF : ContinuousOn (fun p : ℝ × ℝ => ψ (p.1, clip p.2)) (Ioi 0 ×ˢ univ) :=
    hψ.comp (f := fun p : ℝ × ℝ => (p.1, clip p.2))
      (by have := clip_continuous; fun_prop) fun p hp => ⟨hp.1, clip_mem _⟩
  obtain ⟨δ, hδ, hmod⟩ := uniform_modulus hF ha b 1 (eps/(2*C)) (by positivity)
  obtain ⟨N₃, -, h₃⟩ := window_geometry ha hab (half_pos hδ)
  refine ⟨max N₁ (max N₂ N₃), fun n k l hn hw hc u hu => ?_⟩
  have n1 := (le_max_left _ _).trans hn
  have n2 := ((le_max_left _ _).trans (le_max_right _ _)).trans hn
  have n3 := ((le_max_right _ _).trans (le_max_right _ _)).trans hn
  have hn1 : 1 ≤ n := by omega
  have a1 := h₁ n k l n1 hw hc
  have a2 := h₂ n k l n2 hw hc
  have a3 := (h₃ n k l n3 hw hc).2.2.2.2.1
  rw [dens_integral]
  set G : ℕ → ℝ := fun j => ψ (k/B n, clip (j/(2*n))) with hG
  have i1 : Integrable (fun q : RingWord k l × (Disk k × Disk l) =>
      if q.2 ∈ volumeConstraint n k l then ψ (k/B n,u q) else 0) (ringFillings k l) := by
    refine ring_integrable (C := A) fun q => ?_
    split_ifs with hq
    · have := hA _ hw (u q)
      rwa [clip_eq ⟨(hu q hq).1, (hu q hq).2.1⟩] at this
    · rw [abs_zero]; exact (abs_nonneg _).trans (hA _ hw 0)
  have i2 : Integrable (fun q : RingWord k l × (Disk k × Disk l) =>
      if q.2 ∈ volumeConstraint n k l then G (diskVolume q.2.1) else 0) (ringFillings k l) := by
    refine ring_integrable (C := A) fun q => ?_
    split_ifs with hq
    · exact hA _ hw _
    · rw [abs_zero]; exact (abs_nonneg _).trans (hA _ hw 0)
  have i3 : Integrable (fun q : RingWord k l × (Disk k × Disk l) =>
      if q.2 ∈ volumeConstraint n k l then (1:ℝ) else 0) (ringFillings k l) :=
    ring_integrable (C := 1) fun q => by split_ifs <;> simp
  have hdiff : |(n:ℝ)*(∫ q, if q.2 ∈ volumeConstraint n k l then ψ (k/B n,u q) else 0
        ∂ringFillings k l) - core n k l G| ≤ eps/2 := by
    rw [← ring_core, ← mul_sub, ← integral_sub i1 i2, abs_mul, abs_of_nonneg (Nat.cast_nonneg n)]
    have hle : |∫ q, ((if q.2 ∈ volumeConstraint n k l then ψ (k/B n,u q) else 0) -
        (if q.2 ∈ volumeConstraint n k l then G (diskVolume q.2.1) else 0)) ∂ringFillings k l| ≤
        ∫ q, (eps/(2*C)) * (if q.2 ∈ volumeConstraint n k l then (1:ℝ) else 0)
          ∂ringFillings k l := by
      rw [← Real.norm_eq_abs]
      refine norm_integral_le_of_norm_le (i3.const_mul (eps/(2*C))) (ae_of_all _ fun q => ?_)
      rw [Real.norm_eq_abs]
      by_cases hq : q.2 ∈ volumeConstraint n k l
      · obtain ⟨u0, u1, u2⟩ := hu q hq
        have hv := constraint_unit hn1 hq
        simp only [ite_eq_left hq, hG, mul_one]
        have := hmod (k/B n) (k/B n) (u q) (diskVolume q.2.1/(2*n)) hw hw
          ⟨by linarith, u1⟩ ⟨by linarith [hv.1], hv.2⟩ (by simpa) (by linarith)
        simpa only [clip_eq (show u q ∈ Icc (0:ℝ) 1 from ⟨u0, u1⟩)] using this
      · simp [hq]
    rw [integral_const_mul] at hle
    calc _ ≤ (n:ℝ) * ((eps/(2*C)) * ∫ q, (if q.2 ∈ volumeConstraint n k l then (1:ℝ) else 0)
            ∂ringFillings k l) := by gcongr
      _ = (eps/(2*C)) * core n k l (fun _ => 1) := by rw [← ring_core n k l (fun _ => 1)]; ring
      _ ≤ (eps/(2*C)) * C := by gcongr
      _ = eps/2 := by field_simp
  have := abs_sub_le ((n:ℝ)*(∫ q, if q.2 ∈ volumeConstraint n k l then ψ (k/B n,u q) else 0
        ∂ringFillings k l)) (core n k l G) (∫ v in (0:ℝ)..1, dens ψ (k/B n) v)
  linarith

theorem U3_constrained_of (h : CriticalFK.S03.U3_scaling) : CriticalFK.S03.U3_constrained := by
  refine ⟨weak_clause h, fun a b ha hab => ?_, fun a b ha hab ψ hψ eps heps => ?_, side_clause h⟩
  · obtain ⟨C, N, hC, hN2, hN⟩ := core_one_bound h ha hab
    refine ⟨C, N, hC, fun n k l hn hw hc => ⟨constrainedArea_compl (by omega) k l, ?_⟩⟩
    rw [constrainedArea_mass (by omega)]
    exact hN n k l hn hw hc
  · obtain ⟨N, hN2, hN⟩ := core_uniform h ha hab hψ heps
    refine ⟨N, fun n k l hn hw hc => ?_⟩
    have hs : 0 < k/B n := ha.trans_le hw.1
    rw [dens_integral, constrainedArea_integral (by omega) k l (g := fun u => ψ (k/B n, u))
      (hψ.comp (f := fun u : ℝ => ((k:ℝ)/B n, u)) (by fun_prop) fun u hu => ⟨hs, hu⟩)]
    exact hN n k l hn hw hc

#print axioms U3_constrained_of
end CriticalFK.P85
