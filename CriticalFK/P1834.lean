import CriticalFK.P1830Plan

/-! P1834: `P1830.Gap1`. Given the bare map the mean of a test of the history is `sampler`, exactly, at every stage. The weight does not
read the tape, so for every flag `P704.Gap4` turns tape and extra seeds into fair coins and a free pool; the sum over the flags is the
mass times `sampler`. Everything is done with integrals in [0,∞], so no integrability is needed. -/
noncomputable section
open Set MeasureTheory ProbabilityTheory Filter Topology IGBlueprint
open scoped ENNReal NNReal Classical BigOperators
namespace CriticalFK.P1834
open I01 P704 P1830

/-! The history with free coins and pool is Borel. -/

section one
variable {k : ℕ} (c : ST1.F (ST4.size k))

def coinBits (σ : ℕ → Bool) (a : ST1.Interface (ST1.representative c).1.val (ST1.representative c).2) : Bool :=
  σ (physicalLoopKey (ST1.representative c) a.out)

theorem signedAt_eq (m : P1861.Marks c) (σ : ℕ → Bool) (s : Bool) :
    signedAt ⟨k,⟨c,m⟩⟩ σ s = P1861.withSign (ST1.representative c).1 (ST1.representative c).2 (coinBits c σ) s m := by
  have e : ((Finset.univ.filter fun a : ST1.Interface (ST1.representative c).1.val (ST1.representative c).2 =>
      σ (physicalLoopKey (ST1.representative c) a.out) = s).val.filterMap
      fun a => simpleLoop (finiteTrace ((⟨c,m⟩,fun _ => 0) : FiniteSample k) a)) =
      (Finset.univ : Finset {a // coinBits c σ a = s}).val.map
        fun a => P266.ringLoop (ST1.representative c).1 (ST1.representative c).2 m a.1 := by
    have h1 : (fun a => simpleLoop (finiteTrace ((⟨c,m⟩,fun _ => 0) : FiniteSample k) a)) =
        some ∘ P266.ringLoop (ST1.representative c).1 (ST1.representative c).2 m :=
      funext fun a => P1861.simpleLoop_ring _ _ m a
    rw [h1, Multiset.filterMap_eq_map]
    have h2 : (Finset.univ.filter fun a : ST1.Interface (ST1.representative c).1.val (ST1.representative c).2 =>
        σ (physicalLoopKey (ST1.representative c) a.out) = s) =
        (Finset.univ : Finset {a // coinBits c σ a = s}).map (Function.Embedding.subtype _) := by
      ext a
      refine ⟨fun h => Finset.mem_map.2 ⟨⟨a, (Finset.mem_filter.1 h).2⟩, Finset.mem_univ _, rfl⟩, fun h => ?_⟩
      obtain ⟨b, -, rfl⟩ := Finset.mem_map.1 h
      exact Finset.mem_filter.2 ⟨Finset.mem_univ _, b.2⟩
    rw [h2, Finset.map_val, Multiset.map_map]
    rfl
  unfold signedAt P1861.withSign ST3.finiteCollection
  simp only [e]

theorem signed_piece (s : Bool) : Measurable fun p : P1861.Marks c × (ℕ → Bool) => signedAt ⟨k,⟨c,p.1⟩⟩ p.2 s := by
  have e : (fun p : P1861.Marks c × (ℕ → Bool) => signedAt ⟨k,⟨c,p.1⟩⟩ p.2 s) =
      (fun p => P1861.withSign (ST1.representative c).1 (ST1.representative c).2 p.2 s p.1) ∘
        fun p : P1861.Marks c × (ℕ → Bool) => (p.1,coinBits c p.2) :=
    funext fun p => signedAt_eq c p.1 p.2 s
  rw [e]
  have h : Measurable (coinBits c) := measurable_pi_iff.2 fun _ => measurable_pi_apply _
  exact (P1861.withSign_measurable _ _ s).comp (measurable_fst.prodMk (h.comp measurable_snd))

theorem free_piece (P : ℝ) (t : ST1.Flag (ST4.size k)) : Measurable fun p : P1861.Marks c × ((ℕ → Bool) × Pool) =>
    ((freeHistory P ⟨k,⟨c,p.1⟩⟩ t p.2.1 p.2.2,startAt ⟨k,⟨c,p.1⟩⟩ t) : P1831.History) := by
  have f1 : Measurable fun p : P1861.Marks c × ((ℕ → Bool) × Pool) => p.1 := measurable_fst
  have f2 : Measurable fun p : P1861.Marks c × ((ℕ → Bool) × Pool) => (p.1,p.2.1) := measurable_fst.prodMk measurable_snd.fst
  have a1 := (P1861.area_measurable (ST1.representative c).1).comp f1
  have a2 := (P1861.side_measurable (ST1.representative c).1 (S03.blueSide (ST1.representative c) (P1861.centre c t))).comp f1
  have a3 := (P1861.loop_piece c t).comp f1
  have a4 (s : Bool) := (signed_piece c s).comp f2
  have a6 := (P266.point_continuous (ST1.representative c).1
    (ST1.flagInclusion (ST1.representative c).1.val t (ST1.triangleCorner 0))).measurable.comp f1
  have a5 : Measurable fun _ : P1861.Marks c × ((ℕ → Bool) × Pool) => (pairAreaUnit P * (2 * (k + 1)) : ℝ) := measurable_const
  exact (((a1.prodMk a2).prodMk (a3.prodMk ((a4 true).prodMk (a4 false)))).prodMk (a5.prodMk measurable_snd.snd)).prodMk a6

end one

theorem free_measurable (P : ℝ) {k : ℕ} (t : ST1.Flag (ST4.size k)) :
    Measurable fun q : ST1.Sample (ST4.size k) × ((ℕ → Bool) × Pool) =>
      ((freeHistory P ⟨k,q.1⟩ t q.2.1 q.2.2,startAt ⟨k,q.1⟩ t) : P1831.History) :=
  P1861.measurable_pieces (g := fun c (p : P1861.Marks c × ((ℕ → Bool) × Pool)) => ((⟨c,p.1⟩ : ST1.Sample (ST4.size k)),p.2))
    (fun c => (P1861.sigma_embedding c).prodMap .id) (fun a => ⟨a.1.1,(a.1.2,a.2),rfl⟩) fun c => free_piece c P t

theorem test_measurable {G : P1831.History → ℝ} (hG : P1831.IsTest G) : Measurable G := by
  have := P1832.history_borel
  exact hG.1.measurable

theorem weight_measurable (P : ℝ) {k : ℕ} (t : ST1.Flag (ST4.size k)) :
    Measurable fun s : ST1.Sample (ST4.size k) => weightAt P ⟨k,s⟩ t := by
  have h : Measurable fun s : ST1.Sample (ST4.size k) => (((s,fun _ => 0),t) : FiniteSample k × ST1.Flag (ST4.size k)) :=
    (measurable_id.prodMk measurable_const).prodMk measurable_const
  exact (P659.palmWeight_measurable P).comp ((P191.measurable_sigma_in k).comp h)

theorem pool_probability : IsProbabilityMeasure poolLaw := by unfold poolLaw; infer_instance

/-- The test, read from the sample, the coins and the pool. -/
def freeTest (P : ℝ) (G : P1831.History → ℝ) (k : ℕ) (t : ST1.Flag (ST4.size k)) (q : ST1.Sample (ST4.size k) × ((ℕ → Bool) × Pool)) : ℝ :=
  G (freeHistory P ⟨k,q.1⟩ t q.2.1 q.2.2,startAt ⟨k,q.1⟩ t)

theorem freeTest_measurable (P : ℝ) {G : P1831.History → ℝ} (hG : P1831.IsTest G) (k : ℕ) (t : ST1.Flag (ST4.size k)) :
    Measurable (freeTest P G k t) := (test_measurable hG).comp (free_measurable P t)

theorem freeTest_slice (P : ℝ) {G : P1831.History → ℝ} (hG : P1831.IsTest G) (k : ℕ) (t : ST1.Flag (ST4.size k))
    (s : ST1.Sample (ST4.size k)) : Measurable fun p => freeTest P G k t (s,p) :=
  (freeTest_measurable P hG k t).comp measurable_prodMk_left

theorem mean_measurable (P : ℝ) {G : P1831.History → ℝ} (hG : P1831.IsTest G) (k : ℕ) (t : ST1.Flag (ST4.size k)) :
    Measurable fun s => ∫ p, freeTest P G k t (s,p) ∂coins.prod poolLaw := by
  have := coins_probability
  have := pool_probability
  exact ((freeTest_measurable P hG k t).stronglyMeasurable.integral_prod_right' (ν := coins.prod poolLaw)).measurable

theorem mass_measurable (P : ℝ) (k : ℕ) : Measurable fun s : ST1.Sample (ST4.size k) => massAt P ⟨k,s⟩ := by
  change Measurable fun s : ST1.Sample (ST4.size k) => ∑ t : ST1.Flag (ST4.size k), weightAt P ⟨k,s⟩ t
  exact Finset.measurable_fun_sum _ fun (t : ST1.Flag (ST4.size k)) _ => weight_measurable P t

theorem sampler_size (P : ℝ) (G : P1831.History → ℝ) (k : ℕ) (s : ST1.Sample (ST4.size k)) : sampler P G ⟨k,s⟩ =
    (massAt P ⟨k,s⟩).toReal⁻¹ * ∑ t : ST1.Flag (ST4.size k), (weightAt P ⟨k,s⟩ t).toReal * ∫ p, freeTest P G k t (s,p) ∂coins.prod poolLaw :=
  rfl

theorem sampler_measurable (P : ℝ) {G : P1831.History → ℝ} (hG : P1831.IsTest G) : Measurable (sampler P G) := by
  refine P191.measurable_sigma_out _ fun k => ?_
  simp only [sampler_size]
  refine (mass_measurable P k).ennreal_toReal.inv.mul ?_
  exact Finset.measurable_fun_sum _ fun t _ => (weight_measurable P t).ennreal_toReal.mul (mean_measurable P hG k t)

/-! One size. -/

/-- The mean of the test over coins and pool, with values in [0,∞]. -/
def flagMean (P : ℝ) (G : P1831.History → ℝ) (k : ℕ) (t : ST1.Flag (ST4.size k)) (s : ST1.Sample (ST4.size k)) : ℝ≥0∞ :=
  ∫⁻ p, ENNReal.ofReal (freeTest P G k t (s,p)) ∂coins.prod poolLaw

theorem flagMean_measurable (P : ℝ) {G : P1831.History → ℝ} (hG : P1831.IsTest G) (k : ℕ) (t : ST1.Flag (ST4.size k)) :
    Measurable (flagMean P G k t) := by
  have := coins_probability
  have := pool_probability
  exact (freeTest_measurable P hG k t).ennreal_ofReal.lintegral_prod_right'

/-- Mass times `sampler` is the weighted sum over the flags. -/
theorem mass_sampler (P : ℝ) {G : P1831.History → ℝ} (hG : P1831.IsTest G) (k : ℕ) (s : ST1.Sample (ST4.size k)) :
    massAt P ⟨k,s⟩ * ENNReal.ofReal (sampler P G ⟨k,s⟩) = ∑ t : ST1.Flag (ST4.size k), weightAt P ⟨k,s⟩ t * flagMean P G k t s := by
  have := coins_probability
  have := pool_probability
  have hs : massAt P ⟨k,s⟩ = ∑ t : ST1.Flag (ST4.size k), weightAt P ⟨k,s⟩ t := rfl
  have hm : massAt P ⟨k,s⟩ ≠ ⊤ := by rw [hs]; exact ENNReal.sum_ne_top.2 fun t _ => weight_top P ⟨k,s⟩ t
  rcases eq_or_ne (massAt P ⟨k,s⟩) 0 with h0 | h0
  · rw [h0, zero_mul]
    rw [hs, Finset.sum_eq_zero_iff] at h0
    exact (Finset.sum_eq_zero fun t ht => by rw [h0 t ht, zero_mul]).symm
  have hr : 0 < (massAt P ⟨k,s⟩).toReal := ENNReal.toReal_pos h0 hm
  have hi (t : ST1.Flag (ST4.size k)) : 0 ≤ ∫ p, freeTest P G k t (s,p) ∂coins.prod poolLaw :=
    integral_nonneg fun p => (hG.2 _).1
  rw [sampler_size]
  nth_rw 1 [← ENNReal.ofReal_toReal hm]
  rw [← ENNReal.ofReal_mul hr.le, mul_inv_cancel_left₀ hr.ne',
    ENNReal.ofReal_sum_of_nonneg fun t _ => mul_nonneg ENNReal.toReal_nonneg (hi t)]
  refine Finset.sum_congr rfl fun t _ => ?_
  rw [ENNReal.ofReal_mul ENNReal.toReal_nonneg, ENNReal.ofReal_toReal (weight_top P ⟨k,s⟩ t)]
  congr 1
  refine ofReal_integral_eq_lintegral_ofReal ?_ (ae_of_all _ fun p => (hG.2 _).1)
  exact Integrable.of_bound (freeTest_slice P hG k t s).aestronglyMeasurable 1 (ae_of_all _ fun p => by
    have h := hG.2 (freeHistory P ⟨k,s⟩ t p.1 p.2,startAt ⟨k,s⟩ t)
    change ‖G (freeHistory P ⟨k,s⟩ t p.1 p.2,startAt ⟨k,s⟩ t)‖ ≤ 1
    rw [Real.norm_eq_abs, abs_of_nonneg h.1]; exact h.2)

/-- The mean of the test over the extra seeds. -/
def seedMean (P : ℝ) (G : P1831.History → ℝ) (z : PalmSample) : ℝ≥0∞ :=
  ∫⁻ e, ENNReal.ofReal (G (P1831.history P z e)) ∂poolLaw

theorem joint_measurable (P : ℝ) {G : P1831.History → ℝ} (hG : P1831.IsTest G) :
    Measurable fun q : PalmSample × Pool => ENNReal.ofReal (G (P1831.history P q.1 q.2)) :=
  ((test_measurable hG).comp (P1861.history_measurable P)).ennreal_ofReal

/-- The history reads the tape only through the signs and the pool. -/
theorem read_free (P : ℝ) (G : P1831.History → ℝ) (k : ℕ) (t : ST1.Flag (ST4.size k)) (y : FiniteSample k) (e : Pool) :
    G (P1831.history P ⟨k,(y,t)⟩ e) = freeTest P G k t (y.1,(fun i : ℕ => loopSign y.2 i,poolOf ⟨k,(y,t)⟩ e)) := rfl

theorem seedMean_free (P : ℝ) (G : P1831.History → ℝ) (k : ℕ) (t : ST1.Flag (ST4.size k)) (y : FiniteSample k) :
    seedMean P G ⟨k,(y,t)⟩ =
      ∫⁻ e, ENNReal.ofReal (freeTest P G k t (y.1,(fun i : ℕ => loopSign y.2 i,poolOf ⟨k,(y,t)⟩ e))) ∂poolLaw :=
  lintegral_congr fun e => congrArg ENNReal.ofReal (read_free P G k t y e)

theorem read_measurable (P : ℝ) {G : P1831.History → ℝ} (hG : P1831.IsTest G) (k : ℕ) (t : ST1.Flag (ST4.size k)) (y : FiniteSample k) :
    Measurable fun e => ENNReal.ofReal (freeTest P G k t (y.1,(fun i : ℕ => loopSign y.2 i,poolOf ⟨k,(y,t)⟩ e))) := by
  have h1 : Measurable fun e : Pool => (y.1,(y.2,e)) := measurable_const.prodMk (measurable_const.prodMk measurable_id)
  have h2 : Measurable fun e : Pool => ((fun i : ℕ => loopSign y.2 i : ℕ → Bool),poolOf ⟨k,(y,t)⟩ e) := (P1829.pool_measurable t).comp h1
  exact ((freeTest_slice P hG k t y.1).comp h2).ennreal_ofReal

theorem seedMean_measurable (P : ℝ) {G : P1831.History → ℝ} (hG : P1831.IsTest G) : Measurable (seedMean P G) := by
  have := pool_probability
  exact (joint_measurable P hG).lintegral_prod_right'

theorem integrands_measurable (P : ℝ) {G : P1831.History → ℝ} (hG : P1831.IsTest G) {B : Set Bare} (hB : MeasurableSet B) :
    (Measurable fun z : PalmSample => B.indicator (fun _ => (1 : ℝ≥0∞)) (bareOf z) * seedMean P G z) ∧
      Measurable fun z : PalmSample => B.indicator (fun _ => (1 : ℝ≥0∞)) (bareOf z) * ENNReal.ofReal (sampler P G (bareOf z)) := by
  have hb : Measurable fun z : PalmSample => B.indicator (fun _ => (1 : ℝ≥0∞)) (bareOf z) :=
    (measurable_const.indicator hB).comp bareOf_measurable
  exact ⟨hb.mul (seedMean_measurable P hG), hb.mul ((sampler_measurable P hG).ennreal_ofReal.comp bareOf_measurable)⟩

/-- One size, one flag: `P704.Gap4` integrated. -/
theorem flag_exact (h4 : P704.Gap4) (P : ℝ) {G : P1831.History → ℝ} (hG : P1831.IsTest G) {B : Set Bare} (hB : MeasurableSet B)
    (k : ℕ) (t : ST1.Flag (ST4.size k)) :
    ∫⁻ y, B.indicator (fun _ => 1) (⟨k,y.1⟩ : Bare) * (weightAt P ⟨k,y.1⟩ t * seedMean P G ⟨k,(y,t)⟩) ∂finiteLaw k =
      ∫⁻ s, B.indicator (fun _ => 1) (⟨k,s⟩ : Bare) * (weightAt P ⟨k,s⟩ t * flagMean P G k t s) ∂ST1.sampleMeasure (ST4.size k) := by
  have := coins_probability
  have := pool_probability
  have : IsProbabilityMeasure (ST1.sampleMeasure (ST4.size k)) := P266.sampleMeasure_probability _
  have : IsProbabilityMeasure seedsLaw := by unfold seedsLaw; infer_instance
  have : IsProbabilityMeasure (finiteLaw k) := by unfold finiteLaw; infer_instance
  let w : ST1.Sample (ST4.size k) → ℝ≥0∞ := fun s => B.indicator (fun _ => 1) (⟨k,s⟩ : Bare) * weightAt P ⟨k,s⟩ t
  have hw : Measurable w :=
    ((measurable_const.indicator hB).comp (P191.measurable_sigma_in k)).mul (weight_measurable P t)
  let F : ST1.Sample (ST4.size k) × ((ℕ → Bool) × Pool) → ℝ≥0∞ := fun q =>
    w q.1 * ENNReal.ofReal (freeTest P G k t q)
  have hF : Measurable F := (hw.comp measurable_fst).mul (freeTest_measurable P hG k t).ennreal_ofReal
  let φ : FiniteSample k × Pool → (ST1.Sample (ST4.size k) × (ℕ → Bool)) × Pool :=
    fun p => ((p.1.1,fun i : ℕ => loopSign p.1.2 i),poolOf ⟨k,(p.1,t)⟩ p.2)
  have hφ : Measurable φ := by
    have h := (P1829.pool_measurable t).comp (MeasurableEquiv.prodAssoc (α := ST1.Sample (ST4.size k)) (β := Seeds) (γ := Pool)).measurable
    exact (measurable_fst.fst.prodMk h.fst).prodMk h.snd
  have e := h4 k t
  change ((finiteLaw k).prod poolLaw).map φ = ((ST1.sampleMeasure (ST4.size k)).prod coins).prod poolLaw at e
  have hF' : Measurable fun q : (ST1.Sample (ST4.size k) × (ℕ → Bool)) × Pool => F (q.1.1,(q.1.2,q.2)) :=
    hF.comp MeasurableEquiv.prodAssoc.measurable
  have l1 : ∫⁻ y, B.indicator (fun _ => 1) (⟨k,y.1⟩ : Bare) * (weightAt P ⟨k,y.1⟩ t * seedMean P G ⟨k,(y,t)⟩) ∂finiteLaw k =
      ∫⁻ p, F ((φ p).1.1,((φ p).1.2,(φ p).2)) ∂(finiteLaw k).prod poolLaw := by
    refine Eq.trans (lintegral_congr fun y => ?_) (lintegral_prod _ (hF'.comp hφ).aemeasurable).symm
    rw [← mul_assoc, seedMean_free, ← lintegral_const_mul (w y.1) (read_measurable P hG k t y)]
    rfl
  have l2 : ∫⁻ q, F (q.1.1,(q.1.2,q.2)) ∂((ST1.sampleMeasure (ST4.size k)).prod coins).prod poolLaw =
      ∫⁻ q, F q ∂(ST1.sampleMeasure (ST4.size k)).prod (coins.prod poolLaw) :=
    (measurePreserving_prodAssoc (ST1.sampleMeasure (ST4.size k)) coins poolLaw).lintegral_comp hF
  rw [l1, ← lintegral_map hF' hφ, e, l2, lintegral_prod _ hF.aemeasurable]
  refine lintegral_congr fun s => ?_
  rw [← mul_assoc]
  change _ = w s * flagMean P G k t s
  exact lintegral_const_mul (w s) (freeTest_slice P hG k t s).ennreal_ofReal

/-- The maps with k+1 edges and a flag. -/
def sizeSource (k : ℕ) : Measure PalmSample := ((finiteLaw k).prod Measure.count).map (Sigma.mk k)

theorem size_lintegral (k : ℕ) {H : PalmSample → ℝ≥0∞} (hH : Measurable H) :
    ∫⁻ z, H z ∂sizeSource k = ∑ t, ∫⁻ y, H ⟨k,(y,t)⟩ ∂finiteLaw k := by
  have hk : Measurable fun z : FiniteSample k × ST1.Flag (ST4.size k) => (⟨k,z⟩ : PalmSample) := P191.measurable_sigma_in k
  have : SFinite (finiteLaw k) := by unfold finiteLaw; infer_instance
  rw [sizeSource, lintegral_map hH hk]
  refine (lintegral_prod_symm _ (hH.comp hk).aemeasurable).trans ?_
  rw [lintegral_count, tsum_fintype]
  rfl

theorem size_exact (h4 : P704.Gap4) (P : ℝ) {G : P1831.History → ℝ} (hG : P1831.IsTest G) {B : Set Bare} (hB : MeasurableSet B)
    (k : ℕ) : ∫⁻ z, palmWeight P z * (B.indicator (fun _ => 1) (bareOf z) * seedMean P G z) ∂sizeSource k =
      ∫⁻ z, palmWeight P z * (B.indicator (fun _ => 1) (bareOf z) * ENNReal.ofReal (sampler P G (bareOf z))) ∂sizeSource k := by
  have : IsProbabilityMeasure (ST1.sampleMeasure (ST4.size k)) := P266.sampleMeasure_probability _
  have : IsProbabilityMeasure seedsLaw := by unfold seedsLaw; infer_instance
  have hw := P659.palmWeight_measurable P
  have hs : Measurable fun b : Bare => ENNReal.ofReal (sampler P G b) := (sampler_measurable P hG).ennreal_ofReal
  obtain ⟨m1, m2⟩ := integrands_measurable P hG hB
  have hin : Measurable fun s : ST1.Sample (ST4.size k) => (⟨k,s⟩ : Bare) :=
    P191.measurable_sigma_in (E := fun k => ST1.Sample (ST4.size k)) k
  have hsk : Measurable fun s : ST1.Sample (ST4.size k) => ENNReal.ofReal (sampler P G ⟨k,s⟩) := hs.comp hin
  have hbk : Measurable fun s : ST1.Sample (ST4.size k) => B.indicator (fun _ => (1 : ℝ≥0∞)) (⟨k,s⟩ : Bare) :=
    (measurable_const.indicator hB).comp hin
  rw [size_lintegral k (hw.fun_mul m1), size_lintegral k (hw.fun_mul m2)]
  have e1 (t : ST1.Flag (ST4.size k)) : ∫⁻ y, palmWeight P ⟨k,(y,t)⟩ * (B.indicator (fun _ => 1) (bareOf ⟨k,(y,t)⟩) *
      seedMean P G ⟨k,(y,t)⟩) ∂finiteLaw k =
      ∫⁻ s, B.indicator (fun _ => 1) (⟨k,s⟩ : Bare) * (weightAt P ⟨k,s⟩ t * flagMean P G k t s) ∂ST1.sampleMeasure (ST4.size k) := by
    rw [← flag_exact h4 P hG hB k t]
    exact lintegral_congr fun y => mul_left_comm _ _ _
  have e2 (t : ST1.Flag (ST4.size k)) : ∫⁻ y, palmWeight P ⟨k,(y,t)⟩ * (B.indicator (fun _ => 1) (bareOf ⟨k,(y,t)⟩) *
      ENNReal.ofReal (sampler P G (bareOf ⟨k,(y,t)⟩))) ∂finiteLaw k =
      ∫⁻ s, B.indicator (fun _ => 1) (⟨k,s⟩ : Bare) * (weightAt P ⟨k,s⟩ t * ENNReal.ofReal (sampler P G ⟨k,s⟩))
        ∂ST1.sampleMeasure (ST4.size k) := by
    have hm : Measurable fun s : ST1.Sample (ST4.size k) =>
        B.indicator (fun _ => 1) (⟨k,s⟩ : Bare) * (weightAt P ⟨k,s⟩ t * ENNReal.ofReal (sampler P G ⟨k,s⟩)) :=
      hbk.mul ((weight_measurable P t).mul (hs.comp hin))
    refine (lintegral_congr fun y => mul_left_comm _ _ _).trans ?_
    exact (measurePreserving_fst (μ := ST1.sampleMeasure (ST4.size k)) (ν := seedsLaw)).lintegral_comp hm
  rw [Finset.sum_congr rfl fun t _ => e1 t, Finset.sum_congr rfl fun t _ => e2 t,
    ← lintegral_finsetSum _ fun t _ => hbk.fun_mul ((weight_measurable P t).fun_mul (flagMean_measurable P hG k t)),
    ← lintegral_finsetSum _ fun t _ => hbk.fun_mul ((weight_measurable P t).fun_mul hsk)]
  refine lintegral_congr fun s => ?_
  rw [← Finset.mul_sum, ← Finset.mul_sum, ← mass_sampler P hG k s, massAt, Finset.sum_mul]

/-! The laws of the stages. -/

/-- The statement for a law of the finite sample, in [0,∞]. -/
def Exact (L : Measure PalmSample) (P : ℝ) (G : P1831.History → ℝ) (B : Set Bare) : Prop :=
  ∫⁻ z, B.indicator (fun _ => 1) (bareOf z) * seedMean P G z ∂L =
    ∫⁻ z, B.indicator (fun _ => 1) (bareOf z) * ENNReal.ofReal (sampler P G (bareOf z)) ∂L

theorem weighted_exact (P : ℝ) {G : P1831.History → ℝ} (hG : P1831.IsTest G) {B : Set Bare} (hB : MeasurableSet B)
    {S : Measure PalmSample} (h : ∫⁻ z, palmWeight P z * (B.indicator (fun _ => 1) (bareOf z) * seedMean P G z) ∂S =
      ∫⁻ z, palmWeight P z * (B.indicator (fun _ => 1) (bareOf z) * ENNReal.ofReal (sampler P G (bareOf z))) ∂S) :
    Exact (S15.weightedPrototype S (palmWeight P)) P G B := by
  have hw := P659.palmWeight_measurable P
  obtain ⟨m1, m2⟩ := integrands_measurable P hG hB
  unfold Exact S15.weightedPrototype
  rw [lintegral_smul_measure, lintegral_smul_measure, lintegral_withDensity_eq_lintegral_mul _ hw m1,
    lintegral_withDensity_eq_lintegral_mul _ hw m2]
  exact congrArg _ h

theorem pair_exact (h4 : P704.Gap4) (P : ℝ) {G : P1831.History → ℝ} (hG : P1831.IsTest G) {B : Set Bare} (hB : MeasurableSet B) :
    Exact (pairLaw P) P G B := by
  refine weighted_exact P hG hB ?_
  rw [palmSource, lintegral_sum_measure, lintegral_sum_measure]
  exact tsum_congr fun k => size_exact h4 P hG hB k

theorem palm_exact (h4 : P704.Gap4) (n : ℕ) (P : ℝ) {G : P1831.History → ℝ} (hG : P1831.IsTest G) {B : Set Bare}
    (hB : MeasurableSet B) : Exact (exactPalmLaw n P) P G B :=
  weighted_exact P hG hB (size_exact h4 P hG hB n)

theorem sampler_nonneg (P : ℝ) {G : P1831.History → ℝ} (hG : P1831.IsTest G) (b : Bare) : 0 ≤ sampler P G b :=
  mul_nonneg (inv_nonneg.2 ENNReal.toReal_nonneg) (Finset.sum_nonneg fun _ _ =>
    mul_nonneg ENNReal.toReal_nonneg (integral_nonneg fun _ => (hG.2 _).1))

theorem Gap1_of : CriticalFK.P1830.Gap1 := by
  intro h4 κ Ω _ x hx G hG
  refine ⟨fun P => sampler_measurable P hG, fun j B hB => ?_⟩
  have := pool_probability
  have hm := finite_measurable hx j
  have hb := bare_measurable hx j
  set P := x.primary.scale j
  have key : Exact (x.primary.law.map (x.primary.finite j)) P G B := by
    cases κ with
    | free => rw [(hx.1.1.1.2.1 j).2.2]; exact pair_exact h4 P hG hB
    | unit n => rw [(hx.1.2.2.1 j).2]; exact palm_exact h4 (n j) P hG hB
  obtain ⟨m1, m2⟩ := integrands_measurable P hG hB
  unfold Exact at key
  rw [lintegral_map m1 hm, lintegral_map m2 hm] at key
  have hBm : MeasurableSet {ω | bare x j ω ∈ B} := hb hB
  have hBp : MeasurableSet {p : Ω × Pool | bare x j p.1 ∈ B} := (hb.comp measurable_fst) hB
  have hGm : Measurable fun p : Ω × Pool => G (P1831.historyAt x j p) := (test_measurable hG).comp (P1861.historyAt_measurable hx j)
  rw [integral_eq_lintegral_of_nonneg_ae (ae_of_all _ fun p => (hG.2 _).1) hGm.aestronglyMeasurable,
    integral_eq_lintegral_of_nonneg_ae (ae_of_all _ fun ω => sampler_nonneg P hG _)
      ((sampler_measurable P hG).comp hb).aestronglyMeasurable]
  congr 1
  rw [← lintegral_indicator hBp, ← lintegral_indicator hBm, pooledLaw,
    lintegral_prod _ (hGm.ennreal_ofReal.indicator hBp).aemeasurable]
  refine Eq.trans (lintegral_congr fun ω => ?_) (key.trans (lintegral_congr fun ω => ?_))
  · by_cases h : bare x j ω ∈ B
    · have h' : bareOf (x.primary.finite j ω) ∈ B := h
      simp only [indicator, mem_ofPred_eq, h, h', ite_true, one_mul]
      rfl
    · have h' : bareOf (x.primary.finite j ω) ∉ B := h
      simp only [indicator, mem_ofPred_eq, h, h', ite_false, zero_mul, lintegral_zero]
  · by_cases h : bare x j ω ∈ B
    · have h' : bareOf (x.primary.finite j ω) ∈ B := h
      simp only [indicator, mem_ofPred_eq, h, h', ite_true, one_mul]
      rfl
    · have h' : bareOf (x.primary.finite j ω) ∉ B := h
      simp only [indicator, mem_ofPred_eq, h, h', ite_false, zero_mul]

end CriticalFK.P1834

#print axioms CriticalFK.P1834.Gap1_of
