import CriticalFK.S09StatementsTours

/-! P263: recognition of all tours from fixed-ring matching with finite address
capture, and survival of the tour matching under uniform homeomorphism promotion
(page 82). Both are deterministic and need no hypothesis. -/
noncomputable section
open Set Filter Topology
namespace CriticalFK.P263
open CriticalFK CriticalFK.S09

/-- A loop which stays within `r` of a set of diameter at most `d` has diameter at most `d + 2r`. -/
theorem diameter_le_of_near (η : ST3.ParametrizedLoop) (C : Set ST3.Sphere) (r : ℝ)
    (hr : 0 ≤ r) (h : ∀ t, ∃ z ∈ C, dist (η t) z ≤ r) :
    (ST3.loopOf η).diameter ≤ Metric.diam C + 2 * r := by
  have hb : Bornology.IsBounded C := (isCompact_univ (X := ST3.Sphere)).isBounded.subset
    (subset_univ _)
  unfold ST3.Loop.diameter
  rw [ST3.trace_loopOf]
  apply Metric.diam_le_of_forall_dist_le (by have := Metric.diam_nonneg (s := C); linarith)
  rintro _ ⟨s, rfl⟩ _ ⟨t, rfl⟩
  obtain ⟨z, hz, hsz⟩ := h s
  obtain ⟨w, hw, htw⟩ := h t
  have h1 := Metric.dist_le_diam_of_mem hb hz hw
  have h2 := dist_triangle4 (η s) z w (η t)
  rw [dist_comm w] at h2
  linarith

/-- Post-composition with two uniformly close maps gives close loops. -/
theorem dLoop_le_of_near (η ζ : ST3.ParametrizedLoop) (r : ℝ) (hr : 0 ≤ r)
    (h : ∀ t, dist (η t) (ζ t) ≤ r) : ST3.dLoop (ST3.loopOf η) (ST3.loopOf ζ) ≤ r := by
  rw [ST3.dLoop_loopOf]
  exact (P12.frechet_le_dist η ζ).trans ((ContinuousMap.dist_le hr).2 h)

/-- An injective partial matching restricts to a bijection of a set on which it is defined
with its image. -/
theorem exists_equiv {I L : Type*} (m : I → Option L)
    (hm : ∀ i j c, m i = some c → m j = some c → i = j) (B : Set I)
    (hB : ∀ i ∈ B, ∃ c, m i = some c) :
    ∃ e : {c | ∃ i ∈ B, m i = some c} ≃ B, ∀ c, m (e c).val = some c.val := by
  let f : {c | ∃ i ∈ B, m i = some c} → B := fun c =>
    ⟨c.property.choose, c.property.choose_spec.1⟩
  have hf : ∀ c, m (f c).val = some c.val := fun c => c.property.choose_spec.2
  refine ⟨Equiv.ofBijective f ⟨?_, ?_⟩, hf⟩
  · intro c d h
    have h1 := hf c
    rw [h, hf d] at h1
    exact Subtype.ext (Option.some.inj h1).symm
  · intro i
    obtain ⟨c, hc⟩ := hB i.val i.property
    exact ⟨⟨c, i.val, i.property, hc⟩, Subtype.ext (hm _ _ c (hf _) hc)⟩

theorem RingTourRecognition_of : CriticalFK.S09.RingTourRecognition := by
  intro x y G χ m C address err hχ hm hmatch hC herr0 herr hcell hcap
  refine ⟨χ, hχ, fun ε hε => ?_⟩
  obtain ⟨J, hJ⟩ := hcap (hC (ε / 2) (by linarith)).toFinset
  have hlarge := ST3.finite_large_occurrences y.1.2 ε hε
  have hfin : ((J : Set (ST3.Occurrence y.1.2)) ∪
      {i | ε < (ST3.occurrenceLoop i).diameter}).Finite := J.finite_toSet.union hlarge
  have hall := (hfin.eventually_all (l := atTop)).2 fun i _ => hmatch i ε hε
  have hsmall : ∀ᶠ n in atTop, err n < ε / 4 := herr.eventually_lt_const (by linarith)
  filter_upwards [hJ, hall, hsmall] with n hJn halln hn
  obtain ⟨e, he⟩ := exists_equiv (m n) (hm n) _
    (fun i hi => (halln i hi).imp fun _ h => h.1)
  refine ⟨_, _, e, fun c => ?_, fun c hc => ?_, fun j hj => ?_⟩
  · obtain ⟨d, hd, h⟩ := halln (e c).val (e c).property
    have : d = c.val := Option.some.inj (hd.symm.trans (he c))
    exact this ▸ h
  · have hK : address n c ∉ (hC (ε / 2) (by linarith)).toFinset := fun hK => by
      obtain ⟨i, hi, hic⟩ := hJn c hK
      exact hc ⟨i, Or.inl hi, hic⟩
    have hd : Metric.diam (C (address n c)) < ε / 2 := by simpa using hK
    have := diameter_le_of_near ((G n).comp (χ n c)) _ (err n) (herr0 n) (hcell n c)
    linarith
  · exact not_lt.1 fun h => hj (Or.inr h)

theorem TourPromotion_of : CriticalFK.S09.TourPromotion := by
  rintro x y G H ⟨χ, hχ, hG⟩ hnear
  refine ⟨fun n i => (⟨H n, (H n).continuous⟩ : C(Source (x n), ST3.Sphere)).comp (χ n i),
    fun n i => ⟨(H n).injective.comp (hχ n i).1, ?_⟩, fun ε hε => ?_⟩
  · rw [← (hχ n i).2]
    exact range_comp (H n) (χ n i)
  obtain ⟨N, hN⟩ := hnear (ε / 4) (by linarith)
  filter_upwards [hG (ε / 2) (by linarith), eventually_ge_atTop N] with n ⟨A, B, e, h1, h2, h3⟩ hn
  have hd : ∀ i, ST3.dLoop (ST3.loopOf
      ((⟨H n, (H n).continuous⟩ : C(Source (x n), ST3.Sphere)).comp (χ n i)))
      (ST3.loopOf ((G n).comp (χ n i))) ≤ ε / 4 := fun i =>
    dLoop_le_of_near _ _ _ (by linarith) fun t => (hN n hn (χ n i t)).le
  refine ⟨A, B, e, fun i => ⟨?_, ?_, ?_⟩, fun i hi => ?_, fun j hj => ?_⟩
  · have := ST3.dLoop_properties.2.2.1 (ST3.loopOf
      ((⟨H n, (H n).continuous⟩ : C(Source (x n), ST3.Sphere)).comp (χ n i.val)))
      (ST3.loopOf ((G n).comp (χ n i.val))) (ST3.occurrenceLoop (e i).val)
    linarith [hd i.val, (h1 i).1]
  · linarith [(h1 i).2.1]
  · linarith [(h1 i).2.2]
  · have := (abs_le.1 (ST3.diameter_lipschitz (ST3.loopOf
      ((⟨H n, (H n).continuous⟩ : C(Source (x n), ST3.Sphere)).comp (χ n i)))
      (ST3.loopOf ((G n).comp (χ n i))))).2
    linarith [hd i, h2 i hi]
  · linarith [h3 j hj]

theorem U5_16c_of : CriticalFK.S09.U5_16c := ⟨RingTourRecognition_of, TourPromotion_of⟩

end CriticalFK.P263
