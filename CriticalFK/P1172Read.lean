import CriticalFK.P1172Resolve
import CriticalFK.P912

/-! P1172: `DartFine` in a coded frame is a Borel relation, and it reads of the seeds only the target and the trace of the caller. -/
noncomputable section
open Set Filter Topology MeasureTheory TopologicalSpace
open scoped ENNReal NNReal Classical
namespace CriticalFK.P1172
open S48 I01 ST3 P660
open scoped CriticalFK.P912

/-- `DartFine` as three countable families. -/
theorem dartFine_iff {k : ℕ} (x : FiniteSample k) (c : FanCaller (ST1.representative x.1.1)) (place) (K : ℕ) (τ s ε : ℝ) :
    DartFine k x c place K τ s ε ↔
      (∀ l r : ℕ, (r : ℝ) - l ≤ s * F05.peelingTime K → (∀ (i : ℕ) e, l ≤ i → i < r → (callerTrace x c)[i]? = some e → (stepSize e.step : ℝ) ≤ s * K) →
        Small ε (place '' ⋃ d ∈ offSides x c l r, sideCell _ d)) ∧
      (∀ l : ℕ, (τ - s) * F05.peelingTime K ≤ l → Small ε (place '' ⋃ d ∈ endSides x c l, sideCell _ d)) ∧
      ∀ l lo hi : ℕ, (hi : ℝ) - lo ≤ s * K → Small ε (place '' ⋃ d ∈ ringSides x c l lo hi, sideCell _ d) := by
  constructor
  · exact fun H => ⟨fun l r h hs => H _ (.off l r h hs), fun l h => H _ (.rest l h), fun l lo hi h => H _ (.ring l lo hi h)⟩
  · rintro ⟨h1, h2, h3⟩ B hB
    cases hB with
    | off l r h hs => exact h1 l r h hs
    | rest l h => exact h2 l h
    | ring l lo hi h => exact h3 l lo hi h

/-- The seeds enter through the target and the trace. -/
theorem dartFine_congr {k : ℕ} {m} {u u' : Seeds} {c : FanCaller (ST1.representative (show FiniteSample k from (m, u)).1.1)} {place} {K : ℕ} {τ s ε : ℝ}
    (h1 : c.target (k := k) (m, u) = c.target (k := k) (m, u')) (h2 : callerTrace (k := k) (m, u) c = callerTrace (k := k) (m, u') c)
    (H : DartFine k (m, u) c place K τ s ε) : DartFine k (m, u') c place K τ s ε := by
  have hs (j : ℕ) : stateOf (k := k) (m, u') c j = stateOf (k := k) (m, u) c j := by unfold stateOf; rw [h1, h2]
  have h3 (l r : ℕ) : offSides (k := k) (m, u') c l r = offSides (k := k) (m, u) c l r := by unfold offSides; simp only [hs, h2]
  have h4 (l : ℕ) : endSides (k := k) (m, u') c l = endSides (k := k) (m, u) c l := by unfold endSides; simp only [hs]
  have h5 (l lo hi : ℕ) : ringSides (k := k) (m, u') c l lo hi = ringSides (k := k) (m, u) c l lo hi := by
    unfold ringSides; simp only [hs, h2]; rfl
  rw [dartFine_iff] at H ⊢
  refine ⟨fun l r g1 g2 => ?_, fun l g => ?_, fun l lo hi g => ?_⟩
  · rw [h3]; exact H.1 l r g1 fun i e a1 a2 a3 => g2 i e a1 a2 (by rw [← h2]; exact a3)
  · rw [h4]; exact H.2.1 l g
  · rw [h5]; exact H.2.2 l lo hi g

variable {X : Type} [MeasurableSpace X] {D : S08.Filling}

theorem isOpen_small {K : Type} [TopologicalSpace K] [CompactSpace K] (ε : ℝ) : IsOpen {f : C(K, Sphere) | ∀ z w, dist (f z) (f w) < ε} := by
  have hf : Continuous fun p : C(K, Sphere) × (K × K) => p.1 p.2.1 := continuous_eval.comp (continuous_fst.prodMk continuous_snd.fst)
  have hg : Continuous fun p : C(K, Sphere) × (K × K) => p.1 p.2.2 := continuous_eval.comp (continuous_fst.prodMk continuous_snd.snd)
  have h := P493.isClosed_exists_compact (P := fun (f : C(K, Sphere)) (p : K × K) => ε ≤ dist (f p.1) (f p.2))
    (isClosed_le continuous_const (hf.dist hg))
  convert h.isOpen_compl using 1
  ext f
  simp only [mem_ofPred_eq, mem_compl_iff, not_exists, Prod.forall, not_le]

theorem compact_sides {n : ℕ+} (M : ST1.Decorated n) (B : Set (S03.TutteSide M)) : IsCompact (⋃ d ∈ B, sideCell M d) := by
  have hc (t : ST1.Flag n) : Continuous (ST1.flagInclusion M.1.val t) := continuous_quot_mk.comp (continuous_const.prodMk continuous_id)
  refine (Set.toFinite B).isCompact_biUnion fun d _ => ?_
  cases d with
  | inl t => exact isCompact_range (hc t)
  | inr q => exact isCompact_singleton

/-- A compact set has a small image: a Borel relation of the frame. -/
theorem measurable_small (F : Frame D) (f : X → P493.FrameCode F) (hf : Measurable f) {A : Set (Cap F.cap)} (hA : IsCompact A) (ε : ℝ) :
    MeasurableSet {x | Small ε (((f x).frame F).place '' A)} := by
  have ht : T2Space (Cap F.cap) := P70.flagSphere_t2 (ST1.representative F.cap.sample.1).1.val
  have : CompactSpace A := isCompact_iff_compactSpace.1 hA
  have hm : Measurable fun x => (⟨fun p : A => ((f x).frame F).place (show Cap F.cap from p),
      ((f x).frame F).place.continuous.comp continuous_subtype_val⟩ : C(A, Sphere)) :=
    ContinuousMap.measurable_iff_eval.mpr fun p => (P493.measurable_frame_eval F p).comp hf
  convert hm (isOpen_small (K := A) ε).measurableSet using 1
  ext x
  simp only [mem_ofPred_eq, mem_preimage, ContinuousMap.coe_mk, Subtype.forall]
  constructor
  · exact fun h a ha b hb => h _ (mem_image_of_mem _ ha) _ (mem_image_of_mem _ hb)
  · rintro h _ ⟨a, ha, rfl⟩ _ ⟨b, hb, rfl⟩
    exact h a ha b hb

variable {Ω Z : Type} [MeasurableSpace Ω] [MeasurableSpace Z] {T : TreeSpace Ω} {Φ : FanSpace T Z}

theorem measurable_imp {P Q : X → Prop} (hP : MeasurableSet {p | P p}) (hQ : MeasurableSet {p | Q p}) : MeasurableSet {p | P p → Q p} := by
  convert hP.compl.union hQ using 1
  ext p
  simp only [mem_ofPred_eq, mem_union, mem_compl_iff, imp_iff_not_or]

theorem measurable_dartFine (F : Frame D) (f : X → P493.FrameCode F) (hf : Measurable f) (u : Seeds)
    (c : FanCaller (ST1.representative F.cap.sample.1)) (K : ℕ) {τ s : X → ℝ} (hτ : Measurable τ) (hs : Measurable s) (ε : ℝ) :
    MeasurableSet {p | DartFine _ (seeded F.cap u) c ((f p).frame F).place K (τ p) (s p) ε} := by
  have e : {p | DartFine _ (seeded F.cap u) c ((f p).frame F).place K (τ p) (s p) ε} = {p |
      (∀ l r : ℕ, (r : ℝ) - l ≤ s p * F05.peelingTime K → (∀ (i : ℕ) e, l ≤ i → i < r → (callerTrace (seeded F.cap u) c)[i]? = some e →
        (stepSize e.step : ℝ) ≤ s p * K) → I01.Small ε (((f p).frame F).place '' ⋃ d ∈ offSides (seeded F.cap u) c l r, sideCell _ d)) ∧
      (∀ l : ℕ, (τ p - s p) * F05.peelingTime K ≤ l → I01.Small ε (((f p).frame F).place '' ⋃ d ∈ endSides (seeded F.cap u) c l, sideCell _ d)) ∧
      ∀ l lo hi : ℕ, (hi : ℝ) - lo ≤ s p * K → I01.Small ε (((f p).frame F).place '' ⋃ d ∈ ringSides (seeded F.cap u) c l lo hi, sideCell _ d)} := by
    ext p; exact dartFine_iff ..
  rw [e]
  have hm (B : Set (S03.TutteSide (ST1.representative F.cap.sample.1))) := measurable_small F f hf (compact_sides _ B) ε
  refine .inter ?_ (.inter ?_ ?_)
  · refine P493.measurable_all fun l => P493.measurable_all fun r => measurable_imp (measurableSet_le measurable_const (hs.mul_const _))
      (measurable_imp ?_ (hm _))
    exact P493.measurable_all fun i => P493.measurable_all fun e => P493.measurable_const_imp _ (P493.measurable_const_imp _
      (P493.measurable_const_imp _ (measurableSet_le measurable_const (hs.mul_const _))))
  · exact P493.measurable_all fun l => measurable_imp (measurableSet_le ((hτ.sub hs).mul_const _) measurable_const) (hm _)
  · exact P493.measurable_all fun l => P493.measurable_all fun lo => P493.measurable_all fun hi =>
      measurable_imp (measurableSet_le measurable_const (hs.mul_const _)) (hm _)

/-- The estimates at all addresses, for measurable moduli. -/
theorem measurable_fineAt (h : IsFan Φ) {s : Z → List ℕ → ℕ → ℝ} (hs : ∀ a n, Measurable fun z => s z a n) (d : ℕ) (ε : ℝ) (u : Seeds) (F : Frame D) :
    MeasurableSet {p : Z × P493.FrameCode F | FineAt DartFine Φ s d ε (D, u) (p.2.frame F) p.1} := by
  refine P493.measurable_all fun a => P493.measurable_const_imp _ (P493.measurable_const_imp _ (P493.measurable_all fun n => P493.measurable_const_imp _ ?_))
  change MeasurableSet {p : Z × P493.FrameCode F | ∃ c, capFan F.cap u a = some c ∧
    DartFine _ (seeded F.cap u) c (p.2.frame F).place c.disk.filling.1 (Φ.path p.1 a).1.toReal (s p.1 a n) (1 / ((n : ℝ) + 1))}
  cases hc : capFan F.cap u a with
  | none => simp
  | some c =>
    simp only [Option.some.injEq, exists_eq_left']
    exact measurable_dartFine F Prod.snd measurable_snd u c _
      (((h.1.2.2.1.comp (h.2.2.2.2.1 a)).fst.ennreal_toReal).comp measurable_fst) ((hs a n).comp measurable_fst) _

/-- At fixed seeds. -/
theorem nearWith_null (h : IsFan Φ) {s : Z → List ℕ → ℕ → ℝ} (hs : ∀ a n, AEMeasurable (fun z => s z a n) Φ.law) (d : ℕ) {ε : ℝ} (hε : 0 < ε)
    (x : FanInput) : NullMeasurableSet {z | NearWith Φ (FineAt DartFine Φ s) d ε x z} Φ.law := by
  obtain ⟨B, u⟩ := x
  cases hJ : joinedDisk B.2 with
  | none =>
    convert P484.null_const (μ := Φ.law) False using 1
    ext z
    simp only [mem_ofPred_eq, iff_false]
    rintro ⟨F, hF, -⟩
    exact absurd (hF.symm.trans hJ) (by simp)
  | some J =>
    let s' : Z → List ℕ → ℕ → ℝ := fun z a n => (hs a n).mk _ z
    have hs' : ∀ a n, Measurable fun z => s' z a n := fun a n => (hs a n).measurable_mk
    let _ : MeasurableSpace (Closeds Sphere) := borel _
    have hn := P655.null_case h (I := {a : List ℕ // a.length = d}) (fun a z => P655.vmap Φ z [] a.1 '' Metric.closedBall 0 1)
        (fun a => P655.cellK Φ a.1) (fun a => P655.measurable_cellK h a.1) (fun a z => P655.cellK_coe h a.1 z) none d hε u J
        (fun z F => FineAt DartFine Φ s' d ε (B, u) F z) fun F => measurable_fineAt h hs' d ε u F
    refine hn.congr ?_
    have hall : ∀ᵐ z ∂Φ.law, ∀ a n, s z a n = s' z a n := ae_all_iff.2 fun a => ae_all_iff.2 fun n => (hs a n).ae_eq_mk
    filter_upwards [P655.typical_ae h, hall] with z hz he
    have hc : (range fun a : {a : List ℕ // a.length = d} => P655.vmap Φ z [] a.1 '' Metric.closedBall 0 1) = Φ.cells d z := by
      ext S
      constructor
      · rintro ⟨a, rfl⟩; exact ⟨a.1, a.2, ((P655.view_eq hz a.1 []).image_eq).symm⟩
      · rintro ⟨a, ha, rfl⟩; exact ⟨⟨a, ha⟩, ((P655.view_eq hz a []).image_eq).symm⟩
    refine propext (exists_congr fun F => ?_)
    rw [hc]
    have e1 : FineAt DartFine Φ s' d ε (B, u) F z ↔ FineAt DartFine Φ s d ε (B, u) F z := by unfold FineAt; simp only [he]
    have e2 : F.cap = J ↔ joinedDisk B.2 = some F.cap := by rw [hJ, Option.some.injEq, eq_comm]
    change (F.cap = J ∧ _ ∧ FineAt DartFine Φ s' d ε (B, u) F z ∧ _) ↔ _
    rw [e1, e2]
    tauto

#print axioms nearWith_null
end CriticalFK.P1172
