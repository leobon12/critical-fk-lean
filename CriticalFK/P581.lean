import CriticalFK.P581Base
import CriticalFK.P581Probes
import CriticalFK.I01TopActual11
import CriticalFK.P510

/-! P581: Lemma 11.1 (pp. 197--198). On most levels all bases have a finite witness, and the auxiliary ones
are separated in their offspring disks. The constants of the tests are `1` and no level is omitted. -/
noncomputable section
open MeasureTheory Set Filter Topology
open scoped Classical ENNReal BigOperators
namespace CriticalFK.P581
open I01

variable {c : S20.ScaleParameters} {buffers : S19.Buffers} {s : ℕ → S20.LargeParameters}
  {interval : ℕ → ℕ}

/-- The joint separation of all bases near one limit reading. -/
theorem near_separated (hb : buffers.Admissible) (hs : S20.AdmissibleSequence c s)
    (x : PassageArray c.moment) {E : ℝ} (hE : 1 ≤ E) {l : ℕ → ℕ}
    (hl : ∀ᶠ n in atTop, ∀ i ∈ S20.logLevels c (s n), (l n : ℝ) ≤ levelPerimeter c (s n) i) :
    ∃ A : ℕ, ∀ᶠ p in near c buffers s interval x, p.2 ∉ CloseBases c (s p.1) (A+1) →
      p.2.1 ∉ RingBad (l p.1) → ∀ (a a' : Fin c.moment) (b b' : S21.Bit), Prot x a b → Prot x a' b' →
        ∀ q q' k k', charge s p a b k = some q → charge s p a' b' k' = some q' →
        rad s p < |(p.2.1.2 a : ℝ) - p.2.1.2 a'| → q.aperture.step = q'.aperture.step →
          E * unit s p ≤ S20.cyclicSeparation (p.2.1.1.trace.fillingAt q.aperture.step).1 q.slot q'.slot := by
  have key : ∀ e : Fin c.moment × Fin c.moment × S21.Bit × S21.Bit, ∃ A : ℕ,
      ∀ᶠ p in near c buffers s interval x, p.2 ∉ CloseBases c (s p.1) (A+1) →
      p.2.1 ∉ RingBad (l p.1) → Prot x e.1 e.2.2.1 → Prot x e.2.1 e.2.2.2 →
        ∀ q q' k k', charge s p e.1 e.2.2.1 k = some q → charge s p e.2.1 e.2.2.2 k' = some q' →
        rad s p < |(p.2.1.2 e.1 : ℝ) - p.2.1.2 e.2.1| → q.aperture.step = q'.aperture.step →
          E * unit s p ≤ S20.cyclicSeparation (p.2.1.1.trace.fillingAt q.aperture.step).1 q.slot q'.slot := by
    rintro ⟨a,a',b,b'⟩
    by_cases h : Prot x a b ∧ Prot x a' b'
    · obtain ⟨A,hA⟩ := near_apart (interval := interval) hs hb h.1 h.2 hE hl
      exact ⟨A,hA.mono fun p hp h1 h2 _ _ => hp h1 h2⟩
    · exact ⟨0,Eventually.of_forall fun p _ _ h1 h2 => absurd ⟨h1,h2⟩ h⟩
  choose A hA using key
  obtain ⟨M,hM⟩ := Finite.exists_le A
  refine ⟨M,?_⟩
  filter_upwards [eventually_all.2 hA, rad_large (buffers := buffers) (interval := interval) hs 0 x]
    with p h1 h2 h3 h4 a a' b b'
  refine h1 (a,a',b,b') (fun h5 => h3 ?_) h4
  obtain ⟨i,j,h6,h7⟩ := h5
  refine ⟨i,j,h6,h7.trans (mul_le_mul_of_nonneg_right ?_ h2)⟩
  have : (A (a,a',b,b') : ℝ) ≤ M := by exact_mod_cast hM (a,a',b,b')
  linarith

/-- One sampled level at which all bases are settled and separated is a success. -/
theorem near_success (hb : buffers.Admissible) (hs : S20.AdmissibleSequence c s) {x : PassageArray c.moment}
    (hx : (near c buffers s interval x).NeBot) (h : ∀ a, Facts x a) (K : ℕ) {α : ℝ} (hα : 0 < α) {l : ℕ → ℕ}
    (hl : ∀ᶠ n in atTop, ∀ i ∈ S20.logLevels c (s n), (l n : ℝ) ≤ levelPerimeter c (s n) i) :
    ∃ A : ℕ, ∀ᶠ p in near c buffers s interval x,
      p.2 ∉ CloseBases c (s p.1) (A+1) ∪ {z | z.1 ∈ RingBad (l p.1)} →
        S21.ProbeSuccess (actualWitness c (s p.1) p.2.1) (S20.shellScales c (s p.1)) K 0 1 1 α p.2.2.toNat := by
  set L := Real.log c.shellRatio * K with hL
  obtain ⟨A,hA⟩ := near_separated (interval := interval) hb hs x (E := Real.exp (2*L) + 1)
    (by have := Real.exp_pos (2*L); linarith) hl
  refine ⟨A,?_⟩
  filter_upwards [hA, eventually_all.2 fun a => settled hb hs hx (h a) K L hα, near_levels hs K x,
    unit_large (buffers := buffers) (interval := interval) hs 1 x] with p h1 h2 ⟨h3,h3',_⟩ h4 h5
  rw [mem_union, not_or] at h5
  choose tag q hw ht using h2
  refine ⟨tag,q,hw,?_⟩
  intro a a' bit bit' g g' e e' hr
  obtain ⟨p1,q1,k1,c1,t1⟩ := ht a bit g e
  obtain ⟨p2,q2,k2,c2,t2⟩ := ht a' bit' g' e'
  have o1 : (actualWitness c (s p.1) p.2.1).helper a p.2.2.toNat g =
      q1.observation (p.2.1.1.trace.fillingAt q1.aperture.step) := by
    change taggedHelper p.2.1.1 p.2.1.2 ((shells s p).r (probe p)) a g = _
    rw [h3, t1]
  have o2 : (actualWitness c (s p.1) p.2.1).helper a' p.2.2.toNat g' =
      q2.observation (p.2.1.1.trace.fillingAt q2.aperture.step) := by
    change taggedHelper p.2.1.1 p.2.1.2 ((shells s p).r (probe p)) a' g' = _
    rw [h3, t2]
  dsimp only
  rw [o1, o2]
  intro hu
  change (shells s p).r (probe p) < _ at hr
  rw [h3] at hr
  have h6 := h1 h5.1 h5.2 a a' bit bit' p1 p2 q1 q2 k1 k2 c1 c2 hr hu
  change 1 * Real.exp (2*L) * (shells s p).P (probe p) ≤ _
  rw [h3']
  refine le_trans ?_ h6
  have := Real.exp_pos (2*L)
  nlinarith

/-- Along a convergent sequence of readings the typical probability of a failed level vanishes. -/
theorem failed_rare (hb : buffers.Admissible) (hs : S20.AdmissibleSequence c s)
    (hf : PersistentFailure c buffers s interval) {ν : Measure (PassageArray c.moment)}
    (hν : IsPassageExtraction c buffers s interval id ν) (h : ∀ᵐ x ∂ν, ∀ a, Facts x a) (K : ℕ) {α : ℝ}
    (hα : 0 < α) : Tendsto (fun n => S20.typicalLaw c (helperExperiment c buffers s interval) n
      {z | S21.ProbeSuccess (actualWitness c (s n) z.1) (S20.shellScales c (s n)) K 0 1 1 α z.2.toNat}ᶜ)
      atTop (𝓝 0) := by
  obtain ⟨l,hl,hring⟩ := ring_rare hs hf
  refine full_near hs hf hν (I := ℕ) (fun A n => CloseBases c (s n) (A+1) ∪ {z | z.1 ∈ RingBad (l n)})
    (fun A => ?_) _ ?_
  · have h1 := (close_rare hs hf (A := (A:ℝ)+1) (by positivity)).add hring
    rw [add_zero] at h1
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h1 (fun _ => zero_le)
      fun _ => measure_union_le _ _
  · filter_upwards [h, near_neBot hs hf hν] with x hx hn
    exact near_success hb hs hn hx K hα hl

theorem FiniteTests_actual_of (h1 : CriticalFK.I01.P10_13_actual) (h2 : CriticalFK.I01.U10_3_aperture_actual)
    (h3 : CriticalFK.I01.U10_3_interference_actual) (h4 : CriticalFK.I01.U10_3_helperTangent_actual)
    (h5 : CriticalFK.I01.L10_12_passages) (h6 : CriticalFK.I01.PassageExtractionExists) :
    CriticalFK.I01.FiniteTests_actual := by
  refine ⟨1,1,one_pos,one_pos,fun c buffers s interval hb hs hf hξ => ⟨0,fun K _ α hα =>
    ⟨fun _ _ => .of_discrete, ?_⟩⟩⟩
  have hP : ∀ᶠ n in atTop, IsProbabilityMeasure (S20.liftedLaw c (helperExperiment c buffers s interval) n) :=
    Eventually.of_forall (P572.HelperLiftProbability_of c buffers s interval hb hs hf)
  refine Tendsto.congr' ((probe_average hs.1 hP (fun n i => {x | ¬ S21.ProbeSuccess (actualWitness c (s n) x)
    (S20.shellScales c (s n)) K 0 1 1 α i})).mono fun n hn => hn.symm) ?_
  refine tendsto_of_subseq_tendsto fun ns hns => ?_
  obtain ⟨χ,-,hχ⟩ := strictMono_subseq_of_tendsto_atTop hns
  obtain ⟨ψ,ν,hψ,hν⟩ := h6 c buffers s interval hb hs hf (ns ∘ χ) hχ
  refine ⟨χ ∘ ψ,?_⟩
  have hθ := hν.1.tendsto_atTop
  have hs' : S20.AdmissibleSequence c (s ∘ ((ns ∘ χ) ∘ ψ)) :=
    ⟨hs.1,hs.2.1.comp hθ,hs.2.2.1.comp hθ,hs.2.2.2.1.comp hθ,hθ.eventually hs.2.2.2.2⟩
  have hf' : PersistentFailure c buffers (s ∘ ((ns ∘ χ) ∘ ψ)) (interval ∘ ((ns ∘ χ) ∘ ψ)) := fun n => hf _
  have hν' : IsPassageExtraction c buffers (s ∘ ((ns ∘ χ) ∘ ψ)) (interval ∘ ((ns ∘ χ) ∘ ψ)) id ν :=
    ⟨strictMono_id,hν.2.1,hν.2.2⟩
  refine failed_rare hb hs' hf' hν' ?_ K hα
  rw [ae_all_iff]
  intro a
  have h0 : Measurable fun x : PassageArray c.moment => x 0 a :=
    (measurable_pi_apply a).comp (measurable_pi_apply (0:ℤ))
  have hm : AEMeasurable (fun x : PassageArray c.moment => passageOf (x 0 a)) ν :=
    (P574.measurable_passageOf.comp h0).aemeasurable
  have g1 := h1 c buffers s interval hb hs hf hξ _ ν hν a
  have g2 := ae_of_ae_map hm (h2 c buffers s interval hb hs hf _ ν hν a).1
  have g3 := ae_of_ae_map hm (h3 c buffers s interval hb hs hf _ ν hν a)
  have g4 := ae_of_ae_map hm (h4 c buffers s interval hb hs hf _ ν hν a).2
  have g5 := ae_of_ae_map hm (h5 c buffers s interval hb hs hf _ ν hν a).2.2.2
  have g6 := ae_of_ae_map hm (measure_eq_zero_iff_ae_notMem.1 g1.1.2)
  have g7 := ae_of_ae_map hm (measure_eq_zero_iff_ae_notMem.1 g1.2.2)
  filter_upwards [g2, g3, g4, g5, g6, g7, dichotomy hb hs' hf' hν'] with x k2 k3 k4 k5 k6 k7 k8
  exact ⟨k5.1, fun hF => (k5.2 hF).2.2, k2, k3, k4, k6, k7, k8 a⟩

theorem L11_1_actual_of (h1 : CriticalFK.I01.FiniteTests_actual)
    (h2 : CriticalFK.I01.SparseWitnessExtraction) : CriticalFK.I01.L11_1_actual :=
  I01.L11_1_actual_of h1 h2 P510.AddressScaleAdmissible_of P572.HelperLiftProbability_of

end CriticalFK.P581
