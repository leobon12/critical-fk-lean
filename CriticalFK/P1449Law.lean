import CriticalFK.P573Plan
import Mathlib.MeasureTheory.Integral.Marginal

/-! P1449: one filling of the main trace, the survivor included, may be redrawn. -/
noncomputable section
open MeasureTheory ProbabilityTheory Set
open scoped Classical ENNReal
namespace CriticalFK.P1449
open I01 F14 S19

/-- The trace with a given word and a given list of all fillings. -/
def mkTrace (p : ℕ) (w : Word) (F : FillingState) : SegmentTrace :=
  ⟨p, w.zip (P504.entries F), (P504.entries F)[w.length]?.getD pointFilling⟩

lemma entries_length (F : FillingState) : (P504.entries F).length = F.1.length := by
  simp [P504.entries]

lemma entries_get (F : FillingState) (i : Fin F.1.length) :
    (P504.entries F)[i.val]? = some ⟨F.1[i], F.2 i⟩ := by
  simp [P504.entries]

lemma decoded_map (ds : List DiskCode) (h : ∀ d ∈ ds, d.WellFormed) :
    ds.map (fun d => (decodedDisk d).getD pointFilling) = P504.entries (decodedFillings ds) := by
  refine P504.forall_unique (ds := ds) ?_ (P504.decoded_spec ds h)
  rw [List.forall₂_map_right_iff, List.forall₂_same]
  intro d hd
  have hx := P503.represents_exists d (h d hd)
  have h1 : (decodedDisk d).getD pointFilling = hx.choose := by
    simp only [decodedDisk, hx, dite_true, Option.getD_some]
  rw [h1]
  exact hx.choose_spec

lemma trace_eq (c : DiskCode) (h : c.WellFormed) :
    balancedTrace c = mkTrace c.perimeter (balancedSegment c).word
      (decodedFillings (balancedSegment c).fillings) := by
  unfold balancedTrace mkTrace
  dsimp only
  rw [decoded_map _ (run_segment_fillings c.perimeter (segmentBudget c.perimeter) c h)]

/-- The number of the filling which is read by child `u`. -/
def pick (w : Word) (u : ℕ) : ℕ := min u w.length

lemma mk_filling (p : ℕ) (w : Word) (F : FillingState) (hl : F.1.length = w.length+1) (u : ℕ)
    (m : Fin F.1.length) (hm : m.val = pick w u) :
    (mkTrace p w F).fillingAt u = ⟨F.1[m], F.2 m⟩ := by
  have hg := entries_get F m
  unfold SegmentTrace.fillingAt mkTrace
  dsimp only
  unfold pick at hm
  by_cases hu : u < w.length
  · rw [min_eq_left hu.le] at hm
    have h1 : (w.zip (P504.entries F))[u]? = some (w[u], ⟨F.1[m], F.2 m⟩) := by
      rw [List.getElem?_zip_eq_some]
      exact ⟨List.getElem?_eq_getElem hu, hm ▸ hg⟩
    rw [h1]; rfl
  · rw [min_eq_right (not_lt.1 hu)] at hm
    have h1 : (w.zip (P504.entries F))[u]? = none :=
      List.getElem?_eq_none (by rw [List.length_zip]; omega)
    rw [h1, ← hm, hg]; rfl

lemma mk_words (p : ℕ) (w : Word) (F : FillingState) (hl : F.1.length = w.length+1) :
    (mkTrace p w F).steps.map Prod.fst = w := by
  unfold mkTrace
  exact List.map_fst_zip (by rw [entries_length]; omega)

lemma mk_others (p : ℕ) (w : Word) (qs : List ℕ) (hl : qs.length = w.length+1) (u : ℕ)
    (m : Fin qs.length) (hm : m.val = pick w u) (y' y : skeletonFillings qs)
    (hy : ∀ i, i ≠ m → y' i = y i) :
    (mkTrace p w ⟨qs, y'⟩).steps.eraseIdx u =
      (mkTrace p w ⟨qs,y⟩).steps.eraseIdx u := by
  unfold pick at hm
  have key : ∀ i, i < w.length → i ≠ u →
      (mkTrace p w ⟨qs, y'⟩).steps[i]? = (mkTrace p w ⟨qs,y⟩).steps[i]? := by
    intro i hi hu
    unfold mkTrace
    dsimp only
    have h1 := entries_get ⟨qs, y'⟩ ⟨i, by dsimp only; omega⟩
    have h2 := entries_get ⟨qs, y⟩ ⟨i, by dsimp only; omega⟩
    have hne : (⟨i, by omega⟩ : Fin qs.length) ≠ m := by
      intro h; have := congrArg Fin.val h; dsimp only at this; omega
    have h3 : (P504.entries ⟨qs,y'⟩)[i]? = (P504.entries ⟨qs,y⟩)[i]? :=
      h1.trans ((congrArg (fun D => some (⟨qs[i],D⟩ : S08.Filling)) (hy _ hne)).trans h2.symm)
    simp only [List.zip, List.getElem?_zipWith, h3]
  have hlen : ∀ F : skeletonFillings qs, (mkTrace p w ⟨qs,F⟩).steps.length = w.length := fun F => by
    simpa using congrArg List.length (mk_words p w ⟨qs,F⟩ hl)
  refine List.ext_getElem? fun i => ?_
  rw [List.getElem?_eraseIdx, List.getElem?_eraseIdx]
  have key2 : ∀ i, i ≠ u →
      (mkTrace p w ⟨qs, y'⟩).steps[i]? = (mkTrace p w ⟨qs,y⟩).steps[i]? := by
    intro i hu
    by_cases hi : i < w.length
    · exact key i hi hu
    · rw [List.getElem?_eq_none (by rw [hlen]; omega), List.getElem?_eq_none (by rw [hlen]; omega)]
  split_ifs with h
  · exact key2 i (by omega)
  · exact key2 (i+1) (by omega)

instance disk_prob (q : ℕ) : IsProbabilityMeasure (S03.criticalDisk q) := P397.disk_probability q

/-- Redraw one coordinate of a finite product. -/
theorem redraw {ι : Type*} [Fintype ι] {X : ι → Type*} [∀ i, MeasurableSpace (X i)]
    [∀ i, Countable (X i)] [∀ i, DiscreteMeasurableSpace (X i)]
    (μ : ∀ i, Measure (X i)) [∀ i, IsProbabilityMeasure (μ i)] (m : ι)
    (Φ : (∀ i, X i) → X m → ℝ≥0∞) (hΦ : ∀ y v a, Φ (Function.update y m v) a = Φ y a) :
    ∫⁻ y, Φ y (y m) ∂Measure.pi μ = ∫⁻ y, ∫⁻ a, Φ y a ∂μ m ∂Measure.pi μ := by
  refine lintegral_eq_of_lmarginal_eq {m} (measurable_of_countable _) (measurable_of_countable _) ?_
  funext x
  rw [lmarginal_singleton, lmarginal_singleton]
  simp only [hΦ, Function.update_self, lintegral_const, measure_univ, mul_one]

/-- What is read outside child `u`. -/
def Outside (u : ℕ) (T T' : SegmentTrace) : Prop :=
  T.perimeter = T'.perimeter ∧ T.steps.map Prod.fst = T'.steps.map Prod.fst ∧
    T.steps.eraseIdx u = T'.steps.eraseIdx u

/-- Mean over a critical disk of perimeter `q`. -/
def avg (g : S08.Filling → ℝ≥0∞) (q : ℕ) : ℝ≥0∞ := ∫⁻ D, g ⟨q,D⟩ ∂S03.criticalDisk q

lemma fresh_redraw (p : ℕ) (w : Word) (u : ℕ) (Φ : SegmentTrace → S08.Filling → ℝ≥0∞)
    (hΦ : ∀ T T' J, Outside u T T' → Φ T J = Φ T' J) :
    ∫⁻ F, Φ (mkTrace p w F) ((mkTrace p w F).fillingAt u) ∂freshFillingState (children p w) =
      ∫⁻ F, avg (Φ (mkTrace p w F)) ((mkTrace p w F).fillingAt u).1
        ∂freshFillingState (children p w) := by
  have hl : (children p w).length = w.length+1 := children_length p w
  generalize children p w = qs at hl
  let m : Fin qs.length := ⟨pick w u, by unfold pick; omega⟩
  have hs : Measurable (Sigma.mk qs : skeletonFillings qs → FillingState) :=
    measurable_of_countable _
  unfold freshFillingState
  rw [lintegral_map (measurable_of_countable _) hs, lintegral_map (measurable_of_countable _) hs]
  have hf : ∀ y : skeletonFillings qs, (mkTrace p w ⟨qs,y⟩).fillingAt u = ⟨qs[m], y m⟩ :=
    fun y => mk_filling p w ⟨qs,y⟩ hl u m rfl
  simp only [hf]
  refine redraw (fun i : Fin qs.length => S03.criticalDisk qs[i]) m
    (fun y a => Φ (mkTrace p w ⟨qs,y⟩) ⟨qs[m],a⟩) fun y v a => hΦ _ _ _ ⟨rfl, ?_, ?_⟩
  · exact (mk_words p w ⟨qs,_⟩ hl).trans (mk_words p w ⟨qs,_⟩ hl).symm
  · exact mk_others p w qs hl u m rfl _ y fun i hi => by simp [Function.update, hi]

/-- The joint law of the word and of all fillings of the main disk. -/
theorem joint_integral (p : ℕ) (hp : 0 < p) (f : SegmentTrace → ℝ≥0∞) :
    ∫⁻ x, f (balancedTrace (diskCode x.1 x.2)) ∂diskLaw p =
      ∑' w, wordMass p w * ∫⁻ F, f (mkTrace p w F) ∂freshFillingState (children p w) := by
  have h1 : ∀ x : S03.Disk p × (ℕ → Bool), balancedTrace (diskCode x.1 x.2) =
      mkTrace p (balancedSegment (diskCode x.1 x.2)).word
        (decodedFillings (balancedSegment (diskCode x.1 x.2)).fillings) := fun x => by
    obtain ⟨h1,h2,-⟩ := P587.code_facts x.1 x.2
    rw [trace_eq _ h1, h2]
  let R : S03.Disk p × (ℕ → Bool) → Word × FillingState := fun x =>
    ((balancedSegment (diskCode x.1 x.2)).word,
      decodedFillings (balancedSegment (diskCode x.1 x.2)).fillings)
  have hR : Measurable R := (measurable_of_countable fun d : DiskCode =>
    ((balancedSegment d).word, decodedFillings (balancedSegment d).fillings)).comp
      (P504.code_measurable P503.DiskEncoding_of p)
  have h2 : ∀ w F, (diskLaw p).map R {(w,F)} =
      wordMass p w * freshFillingState (children p w) {F} := fun w F => by
    rw [Measure.map_apply hR (measurableSet_singleton _),
      ← P504.StoppedFreshness_of.2.2 p hp w {F} (measurableSet_singleton _)]
    congr 1
    ext x
    simp only [mem_preimage, mem_singleton_iff, Prod.mk.injEq, mem_ofPred_eq, R]
    rfl
  simp only [h1]
  have h3 := lintegral_map (μ := diskLaw p)
    (measurable_of_countable fun y : Word × FillingState => f (mkTrace p y.1 y.2)) hR
  refine h3.symm.trans ?_
  rw [lintegral_countable', ENNReal.tsum_prod']
  refine tsum_congr fun w => ?_
  rw [lintegral_countable', ← ENNReal.tsum_mul_left]
  refine tsum_congr fun F => ?_
  rw [h2]
  ring

lemma read_code (p : ℕ) (z : (S03.Disk p × (ℕ → Bool)) × (Fin (segmentBudget p) → S08.RawMove)) :
    (P509.readSample p z).code = diskCode z.1.1 z.1.2 :=
  P504.code_prefix P503.DiskEncoding_of z.1.1 _ _ fun i hi => by
    change (List.ofFn fun i : Fin (S03.diskLoops z.1.1) => z.1.2 i)[i]?.getD false = _
    simp [hi]

lemma main_integral (p : ℕ) (f : SegmentTrace → ℝ≥0∞) :
    ∫⁻ z, f (balancedTrace z.code) ∂finiteBalancedLaw p =
      ∫⁻ x, f (balancedTrace (diskCode x.1 x.2)) ∂diskLaw p := by
  have hm : Measurable fun x : S03.Disk p × (ℕ → Bool) => f (balancedTrace (diskCode x.1 x.2)) :=
    (measurable_of_countable fun d : DiskCode => f (balancedTrace d)).comp
      (P504.code_measurable P503.DiskEncoding_of p)
  rw [P509.law_eq, lintegral_map (measurable_of_countable _) (P509.read_measurable p)]
  simp only [read_code]
  have h := lintegral_prod (μ := diskLaw p)
    (ν := S08.rawWordLaw S03.cStar S03.f S03.gTilde (segmentBudget p)) _
    (hm.comp measurable_fst).aemeasurable
  refine h.trans ?_
  simp only [Function.comp, lintegral_const, measure_univ, mul_one]

/-- Under the main law child `u` may be replaced by a fresh critical disk. -/
theorem main_redraw (p : ℕ) (hp : 0 < p) (u : ℕ) (Φ : SegmentTrace → S08.Filling → ℝ≥0∞)
    (hΦ : ∀ T T' J, Outside u T T' → Φ T J = Φ T' J) :
    ∫⁻ z, Φ (balancedTrace z.code) ((balancedTrace z.code).fillingAt u) ∂finiteBalancedLaw p =
      ∫⁻ z, avg (Φ (balancedTrace z.code)) ((balancedTrace z.code).fillingAt u).1
        ∂finiteBalancedLaw p := by
  rw [main_integral p fun T => Φ T (T.fillingAt u),
    main_integral p fun T => avg (Φ T) (T.fillingAt u).1,
    joint_integral p hp fun T => Φ T (T.fillingAt u),
    joint_integral p hp fun T => avg (Φ T) (T.fillingAt u).1]
  exact tsum_congr fun w => by rw [fresh_redraw p w u Φ hΦ]

end CriticalFK.P1449
