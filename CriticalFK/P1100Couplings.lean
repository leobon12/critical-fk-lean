import CriticalFK.P1100Outline
import CriticalFK.P38CollectionAction

noncomputable section
set_option autoImplicit false
open Set Filter Topology MeasureTheory IGBlueprint
open scoped Classical ENNReal
namespace CriticalFK.P1100
open ST3 P38

theorem map_multiplicity (f : Sphere ≃ₜ Sphere) (Γ : LoopCollection)
    (a : NonconstantLoop) :
    (mapCollection f Γ).multiplicity (P12.loopEquiv f a) = Γ.multiplicity a := by
  obtain ⟨e, he⟩ := mapCollection_spec f Γ
  exact (P12.multiplicity_eq_of_occ_equiv (P12.loopEquiv f) e
    (fun i => Subtype.ext (he i)) a).symm

theorem dilation_preimage_disk {a r : ℝ} (ha : 0 < a) (ha1 : 1 ≤ a)
    {x : Sphere} (hx : dilationSphere a ha x ∈ S43.disk r) : x ∈ S43.disk r := by
  induction x using OnePoint.rec with
  | infty =>
    obtain ⟨z, _, hz⟩ := hx
    exact (OnePoint.coe_ne_infty z hz).elim
  | coe z =>
    obtain ⟨w, hw, he⟩ := hx
    rw [dilationSphere_some] at he
    have he' : w = (a : ℂ) * z := OnePoint.coe_injective he
    subst w
    refine ⟨z, ?_, rfl⟩
    simp only [Metric.mem_ball, dist_zero_right, norm_mul, Complex.norm_real,
      Real.norm_of_nonneg ha.le] at hw ⊢
    exact (le_mul_of_one_le_left (norm_nonneg z) ha1).trans_lt hw

theorem dilation_discrepancy {a r : ℝ} (ha : 0 < a) (ha1 : 1 ≤ a)
    (Γ Δ : LoopCollection)
    (hb : ∃ b : NonconstantLoop, b.val.trace ⊆ S43.disk r ∧
      (mapCollection (dilationSphere a ha) Γ).multiplicity b ≠
      (mapCollection (dilationSphere a ha) Δ).multiplicity b) :
    ∃ b : NonconstantLoop, b.val.trace ⊆ S43.disk r ∧
      Γ.multiplicity b ≠ Δ.multiplicity b := by
  obtain ⟨b, ht, hm⟩ := hb
  let e := P12.loopEquiv (dilationSphere a ha)
  obtain ⟨c, rfl⟩ := e.surjective b
  refine ⟨c, ?_, ?_⟩
  · intro x hx
    apply dilation_preimage_disk ha ha1
    apply ht
    change dilationSphere a ha x ∈ (c.val.map (dilationSphere a ha)).trace
    rw [loop_map_trace]
    exact mem_image_of_mem _ hx
  · simpa only [e, map_multiplicity] using hm

theorem integer_limit_coupling (h : S43.U6_1a) (hd : P801.StableDiskCouplings)
    {ν : ProbabilityMeasure LoopCollection} (hν : S43.IsWholePlaneNestedCLE4 ν)
    (r ε : ℝ) (hr : 0 < r) (hε : 0 < ε) :
    ∃ N : ℕ, ∀ R : ℕ, N ≤ R →
      ∃ P : ProbabilityMeasure (LoopCollection × LoopCollection),
        (P : Measure (LoopCollection × LoopCollection)).map Prod.fst =
          (s43ExhaustionLaw h R : Measure LoopCollection) ∧
        (P : Measure (LoopCollection × LoopCollection)).map Prod.snd =
          (ν : Measure LoopCollection) ∧
        (P : Measure (LoopCollection × LoopCollection)) {x | ∃ b : NonconstantLoop,
          b.val.trace ⊆ S43.disk r ∧ x.1.multiplicity b ≠ x.2.multiplicity b} ≤
            ENNReal.ofReal ε := by
  obtain ⟨N, hc⟩ := P1023.integer_local_coupling h hd r ε hr hε
  refine ⟨N, fun R hR => ?_⟩
  apply local_coupling_of_tendsto
    (μn := fun _ : ℕ => s43ExhaustionLaw h R)
    (νn := fun n => s43ExhaustionLaw h (n + N)) tendsto_const_nhds
    (((s43_wholePlane_iff_exhaustion h ν).1 hν).comp (tendsto_add_atTop_nat N))
    (OnePoint.isOpen_image_coe.2 Metric.isOpen_ball) (ENNReal.ofReal ε)
  exact fun n => hc R (n + N) hR (by omega)

/-- Expanding a single sufficiently large integer disk gives every larger
real radius. Dilation invariance fixes the second marginal exactly. -/
theorem limitCouplings_of : LimitCouplings := by
  intro h hd ν hν r ε hr hε
  obtain ⟨N, hc⟩ := integer_limit_coupling h hd hν r ε hr hε
  have hN : 0 < (N : ℝ) + 1 := by positivity
  obtain ⟨P, h₁, h₂, hb⟩ := hc N le_rfl
  refine ⟨(N : ℝ) + 1, hN, ?_⟩
  intro R hR
  have hRp : 0 < R := hN.trans_le hR
  let a := R / ((N : ℝ) + 1)
  have ha : 0 < a := div_pos hRp hN
  have ha1 : 1 ≤ a := (le_div_iff₀ hN).2 (by simpa using hR)
  let f := mapCollection (dilationSphere a ha)
  have hf : Measurable f := (mapCollection_continuous _).measurable
  let F : LoopCollection × LoopCollection → LoopCollection × LoopCollection :=
    fun x => (f x.1, f x.2)
  have hF : Measurable F := (hf.comp measurable_fst).prodMk (hf.comp measurable_snd)
  refine ⟨P.map F, ?_, ?_, ?_⟩
  · change ((P : Measure _).map F).map Prod.fst = _
    rw [Measure.map_map measurable_fst hF]
    change (P : Measure (LoopCollection × LoopCollection)).map (f ∘ Prod.fst) = _
    rw [← Measure.map_map hf measurable_fst, h₁]
    exact congrArg (fun μ : ProbabilityMeasure LoopCollection => (μ : Measure LoopCollection))
      (s43_roundDisk_ratio h hN hRp (s43ExhaustionLaw_spec h N)
        (s43DiskLaw_spec h (roundWindow_boundedDisk hRp)))
  · change ((P : Measure _).map F).map Prod.snd = _
    rw [Measure.map_map measurable_snd hF]
    change (P : Measure (LoopCollection × LoopCollection)).map (f ∘ Prod.snd) = _
    rw [← Measure.map_map hf measurable_snd, h₂]
    exact congrArg (fun μ : ProbabilityMeasure LoopCollection => (μ : Measure LoopCollection))
      (s43_wholePlane_dilation h hν a ha)
  · change (P : Measure _).map F _ ≤ _
    rw [Measure.map_apply hF
      (measurableSet_local_discrepancy (U := S43.disk r)
        (OnePoint.isOpen_image_coe.2 Metric.isOpen_ball))]
    exact (measure_mono (fun x hx => dilation_discrepancy ha ha1 x.1 x.2 hx)).trans hb

#print axioms limitCouplings_of
end CriticalFK.P1100
