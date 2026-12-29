import CriticalFK.P557Cover2
import CriticalFK.P1602Frame

/-! P557: the repaired advance from the four statements of `P557Kernels` and FieldInputMeasurable. -/
noncomputable section
open Set MeasureTheory ProbabilityTheory Filter Topology IGBlueprint
open scoped ENNReal NNReal Classical BigOperators
namespace CriticalFK.P557
open CriticalFK.S15 CriticalFK.I01 CriticalFK.P571

/-- Constants for the whole array, then the level n, then the compact set, then the sample. -/
def CoverExists : Prop :=
  ∀ (Ω : Type) [MeasurableSpace Ω] (y : ℕ → ℕ → RawSurfaceData Ω) (ε : ℕ → ℝ) (u : ℕ → ℕ → ℝ),
    IsBarrierArray y ε u → ∃ (ε₁ β a : ℝ) (M : ℕ), 0 < ε₁ ∧ 0 < β ∧ 0 < a ∧ ∀ n, ε n < ε₁ → ∀ K : Set ℂ, MarkFree K →
      ∀ᵐ ω ∂(y n 0).primary.law, GoodCover (y n 0) (lengthUnits (u n)) ω K β a M

/-- One experiment of the array. The rings are read in the chart `marks`, on the event that the third mark is red; `to_sphere`
leads to the chart `sphere`. -/
theorem cover_member (hF : FieldInputMeasurable) (hfr : FrameKernels) (h9 : S08.P5_9) (hPr : ShellProducts) (hL : SurfaceLocalClass)
    {q₀ β a : ℝ} {M : ℕ}
    (hR : ∀ K : Set ℂ, MarkFree K → ∀ (E : Type) [MeasurableSpace E] (P : Measure E) [IsProbabilityMeasure P]
      (F : E → PlaneField × S10.AuxiliaryField) (bad : GridCode → Set E)
      (B : ℤ → LocalPair ringWindow → ℝ≥0∞), AEMeasurable F P →
      (∀ (W : Window) (R : ℝ), MarkFree (closure (points W)) → closure (points W) ⊆ Metric.ball 0 R →
        P.map (fun e => S16.localFields W (F e)) ≪ prototypePairLaw W R) →
      (∀ i, Measurable (B i) ∧ ∀ f, B i f ≤ 1) →
      (∀ i : ℕ, ∫⁻ f, B i f ∂prototypePairLaw ringWindow 4 ≤ ENNReal.ofReal q₀) →
      (∀ c, NullMeasurableSet (bad c) P) →
      (∀ s : Finset GridCode, Separated s → (∀ c ∈ s, Free c ∧ 0 ≤ (ringAt c).label) →
        ∀ A : Set (PlaneField × S10.AuxiliaryField), MeasurableSet A →
          P {e | F e ∈ A ∧ ∀ c ∈ s, e ∈ bad c} ≤
            ∫⁻ e in F ⁻¹' A, ∏ c ∈ s, B (ringAt c).label (shellPair c (F e)) ∂P) →
      ∀ᵐ e ∂P, ∀ᶠ N : ℕ in atTop, ∃ S : Finset GridCode, OverlapAtMost ringGeometry M (S.image ringAt) ∧
        ShellCoverage ringGeometry K β a N (Finset.Icc (N : ℤ) (2 * N))
          (fun t => ∃ c, ringAt c = t ∧ e ∉ bad c) (S.image ringAt))
    {Ω : Type} [MeasurableSpace Ω] {x : RawSurfaceData Ω} {T : CostUnits} (hx : IsSurface .free x)
    (hT : T.Positive) (hl : HasSurfaceLimits x T) (he : EvenRed (I01.inputLaw x)) [IsFiniteMeasure (fieldLaw x)]
    {C : S14.AtomCatalogue (LocalPair ringWindow × Seeds) (ℕ → ProbabilityMeasure LocalProfiles)}
    (hC : C.IsMeasurable) {c₀ c₁ c : RegionCode} {k₀ : ℕ} (ht : RingTest c₀ c₁ c k₀) (m : ℕ → ℕ)
    (hsmall : ∀ i, ∫⁻ f, fieldBad C (badSet (portTest c₀ c₁ c)) (m i) f ∂prototypePairLaw ringWindow 4 ≤
      ENNReal.ofReal q₀)
    (hshell : ∀ s : Finset GridCode, Separated s → (∀ d ∈ s, Free d) →
      ∃ κ : Kernel FieldInput (s → Seeds), IsPools x κ ∧ ∀ (d : s) (i : ℕ), (ringAt d).label = i →
        ∀ᵐ v ∂(inputLaw x) ⊗ₘ κ, onRed v.1 → ∃ k < C.count (shellPair d (chartFields v.1),v.2 d),
          shellKernel x T d v.1 = C.value (shellPair d (chartFields v.1),v.2 d) k (m i))
    {K : Set ℂ} (hK : MarkFree K) : ∀ᵐ ω ∂x.primary.law, GoodCover x T ω K β a M := by
  obtain ⟨hP, hfst, hin, hfm, hloc⟩ := hF .free Ω x hx .marks (by decide)
  set D := badSet (portTest c₀ c₁ c) with hDdef
  have hD : MeasurableSet D := badSet_measurable _
  have hred : MeasurableSet {v : FieldInput | onRed v} := P1602.onRed_measurable
  let B : ℤ → LocalPair ringWindow → ℝ≥0∞ := fun i => fieldBad C D (m i.toNat)
  have hbad : ∀ d, MeasurableSet (profBad (portTest c₀ c₁ c) d) := profBad_measurable _
  have hbad' : ∀ d, MeasurableSet {s : Ω × S10.WallSample | shellReading x T d s ∈ D} := fun d =>
    ((hl .marks).2.1.comp measurable_fst) (hbad d)
  have key := hR K hK (Ω × S10.WallSample) (fieldLaw x) (fun ω => chartFields (fieldInput x ω))
    (fun d => {s | fieldInput x s ∈ {v | onRed v} ∧ shellReading x T d s ∈ D}) B
    (AEMeasurable.comp_aemeasurable (g := chartFields) hfm hin) ?_ ?_ ?_ ?_ ?_
  · have h1 : ∀ᵐ s ∂fieldLaw x, onRed (fieldInput x s) →
        CodeCover (profBad (portTest c₀ c₁ c)) K β a M (surfaceProfiles .marks x T s.1) := by
      filter_upwards [key] with s hs hr
      filter_upwards [hs] with N ⟨S, h2, h3, h4⟩
      exact ⟨S, h2, fun t ht' => by
        obtain ⟨h5, h6, h7, d, h8, h9⟩ := h3 t ht'
        exact ⟨h5, h6, h7, d, h8, fun hc => h9 ⟨hr, hc⟩⟩, h4⟩
    have hG := codeCover_measurable hbad K β a M
    have h2 : ∀ᵐ ω ∂x.primary.law, (surfaceInput x ω).2 ∈ thirdRed →
        surfaceProfiles .marks x T ω ∈ {v | CodeCover (profBad (portTest c₀ c₁ c)) K β a M v} := by
      have hX := (P589.SurfaceInputMeasurable_of .free Ω x hx).2
      have hm : NullMeasurableSet {ω | (surfaceInput x ω).2 ∈ thirdRed →
          surfaceProfiles .marks x T ω ∈ {v | CodeCover (profBad (portTest c₀ c₁ c)) K β a M v}} x.primary.law := by
        have h3 : NullMeasurableSet {ω | (surfaceInput x ω).2 ∈ thirdRed} x.primary.law :=
          hX.nullMeasurable P1602.redInput_measurable
        have h4 := ((hl .marks).2.1 hG).nullMeasurableSet (μ := x.primary.law)
        convert h3.compl.union h4 using 1
        ext ω; simp only [mem_ofPred_eq, mem_union, mem_compl_iff, mem_preimage]; tauto
      rw [← hfst] at hm ⊢
      exact (P1602.ae_map_null measurable_fst.aemeasurable hm).2 h1
    exact (P1602.to_sphere hfr h9 hx hT hl he hG h2).mono fun ω hω => ht.goodCover hω
  · intro W R h1 h2
    have h3 := (hL Ω x hx).2 W R h1 h2
    have h4 : (inputLaw x).map (fun v => S16.localFields W (chartFields v)) =
        (fieldLaw x).map (fun ω => S16.localFields W (chartFields (fieldInput x ω))) :=
      AEMeasurable.map_map_of_aemeasurable (hloc W).2 hin
    rwa [h4] at h3
  · intro i
    refine ⟨(measurable_listBad hC hD _).lintegral_prod_right', fun f => ?_⟩
    refine (lintegral_mono fun p => (min_le_left _ _ : listBad C D (m i.toNat) (f, p) ≤ 1)).trans ?_
    simp
  · intro i
    simpa only [B, Int.toNat_natCast] using hsmall i
  · exact fun d => (hin.nullMeasurable hred).inter (hbad' d).nullMeasurableSet
  · intro s hs hf A hA
    obtain ⟨κ, ⟨hMk, hpool⟩, hk⟩ := hshell s hs fun d hd => (hf d hd).1
    refine bound_transfer (X := fieldInput x) (φ := chartFields) (ν := seedsLaw) (κ := κ) hin hfm hpool
      (k := fun d v => {v | onRed v}.indicator (fun v => shellKernel x T d v D) v)
      (fun d => (Kernel.measurable_coe _ hD).indicator hred)
      (S := fun d => listBad C D (m (ringAt d).label.toNat)) (fun d => measurable_listBad hC hD _)
      (ψ := shellPair) (fun d => shellPair_measurable d (radius_pos d)) (fun d => ?_) (fun A' hA' => ?_) hA
    · filter_upwards [hk d (ringAt d).label.toNat (Int.toNat_of_nonneg (hf d d.2).2).symm] with v hv
      by_cases hr : onRed v.1
      · obtain ⟨k, h1, h2⟩ := hv hr
        rw [indicator_of_mem (show v.1 ∈ {v | onRed v} from hr), h2]; exact le_listBad h1
      · rw [indicator_of_notMem (show v.1 ∉ {v | onRed v} from hr)]; exact zero_le
    · rcases s.eq_empty_or_nonempty with rfl | ⟨d₀, hd₀⟩
      · have h1 := hPr Ω x T hx hT hl ∅ (by simp [Separated]) (by simp) (fun _ => D) A' (fun _ => hD) hA'
        simpa only [Finset.notMem_empty, false_implies, implies_true, and_true, Finset.prod_empty, P557.inputLaw, P557.fieldLaw, fieldInputLaw] using h1
      · have h1 := hPr Ω x T hx hT hl s hs (fun d hd => (hf d hd).1) (fun _ => D) ({v | onRed v} ∩ A') (fun _ => hD)
          (hred.inter hA')
        refine Eq.trans (congrArg _ ?_) (h1.trans ?_)
        · ext z
          simp only [mem_ofPred_eq, mem_inter_iff]
          exact ⟨fun h => ⟨⟨(h.2 d₀ hd₀).1, h.1⟩, fun c hc => (h.2 c hc).2⟩, fun h => ⟨h.1.2, fun c hc => ⟨h.1.1, h.2 c hc⟩⟩⟩
        · rw [← Measure.restrict_restrict hred, ← lintegral_indicator hred]
          refine lintegral_congr fun v => ?_
          by_cases hr : v ∈ {v | onRed v}
          · rw [indicator_of_mem hr]
            exact Finset.prod_congr rfl fun c _ => by rw [indicator_of_mem hr]
          · rw [indicator_of_notMem hr]
            exact (Finset.prod_eq_zero hd₀ (indicator_of_notMem hr _)).symm

/-- The prototype in the chart `marks`, third mark red, is bad with small probability when the level is small. -/
theorem marks_mean (hF : FieldInputMeasurable) {Ω' : Type} [MeasurableSpace Ω'] {x : RawSurfaceData Ω'} {T : CostUnits} [IsFiniteMeasure (fieldLaw x)]
    (hx : IsSurface .free x) (hl : HasSurfaceLimits x T) {D : Set LocalProfiles} (hD : MeasurableSet D) :
    ∫⁻ v in {v | onRed v}, protoKernel x T v D ∂inputLaw x = x.primary.law {ω |
      (surfaceInput x ω).2 ∈ thirdRed ∧ restrictProfiles protoBand (surfaceProfiles .marks x T ω) 0 ∈ D} := by
  obtain ⟨-, hfst, hin, -⟩ := hF .free _ x hx .marks (by decide)
  have hred : MeasurableSet {v : FieldInput | onRed v} := P1602.onRed_measurable
  have hY := protoReading_measurable hl
  have h1 := congrArg (fun m => m ({v | onRed v} ×ˢ D)) (compProd_map_condDistrib hin hY.aemeasurable)
  rw [Measure.compProd_apply_prod hred hD,
    Measure.map_apply_of_aemeasurable (hin.prodMk hY.aemeasurable) (hred.prod hD)] at h1
  refine Eq.trans h1 ?_
  have hX := (P589.SurfaceInputMeasurable_of .free _ x hx).2
  have hE : NullMeasurableSet {ω | (surfaceInput x ω).2 ∈ thirdRed ∧
      restrictProfiles protoBand (surfaceProfiles .marks x T ω) 0 ∈ D} x.primary.law := by
    refine (hX.nullMeasurable P1602.redInput_measurable).inter ?_
    exact ((measurable_pi_iff.2 fun q => (measurable_pi_apply _).comp ((measurable_pi_apply 0).comp (hl .marks).2.1)) hD).nullMeasurableSet
  rw [← hfst] at hE ⊢
  rw [Measure.map_apply₀ measurable_fst.aemeasurable hE]
  rfl

theorem cover_of_statements (hF : FieldInputMeasurable) (h9 : S08.P5_9) (hR : AlignedRings) (hC : ShellCatalogue)
    (hPr : ShellProducts) (hL : SurfaceLocalClass) (hfr : FrameKernels) : CoverExists := by
  intro Ω _ y ε u h
  obtain ⟨q₀, β, a, M, hq₀, hβ, ha, hR⟩ := hR
  obtain ⟨c₀, c₁, c, k₀, ht⟩ := exists_ringTest
  let x : ℕ → RawSurfaceData Ω := fun e => y e.unpair.1 e.unpair.2
  let T : ℕ → CostUnits := fun e => lengthUnits (u e.unpair.1)
  have hx : IsSurfaceFamily x T := h.2.1
  have hsh : ∀ e, IsSharedInput (I01.inputLaw (x e)) := fun e => (h.2.2 _ _).2.2.2
  have hfin : ∀ e, IsFiniteMeasure (fieldLaw (x e)) := fun e => by
    have := (hF .free Ω (x e) (hx e).1 .marks (by decide)).1; infer_instance
  obtain ⟨C, ⟨κ, hκ, hA, hac⟩, hshell⟩ := hC Ω x T hx (hsh 0)
  set D := badSet (portTest c₀ c₁ c) with hDdef
  have hD : MeasurableSet D := badSet_measurable (portTest c₀ c₁ c)
  obtain ⟨δ, hδ, hsmall⟩ := small_fieldBad hF hL hx hκ hA hac hD (q := ENNReal.ofReal q₀) (ENNReal.ofReal_pos.2 hq₀)
    ENNReal.ofReal_ne_top
  have hlaw : ∀ e, I01.inputLaw (x e) = I01.inputLaw (x 0) := fun e => by
    unfold I01.inputLaw
    rw [(hx e).2.2.2.1]; exact Measure.map_congr (hx e).2.2.2.2
  obtain ⟨η, hη, htr⟩ := P1602.to_marks hfr h9 (hx 0).1 (hsh 0).2.1 (δ := min δ 1) (lt_min hδ one_pos)
    ((min_le_right _ _).trans_lt ENNReal.one_lt_top).ne
  have hδ1 : min η 1 ≠ ∞ := (min_le_right _ _).trans_lt ENNReal.one_lt_top |>.ne
  have hx' : ∀ n i, x (Nat.pair n i) = y n i := fun n i => by simp [x]
  have hT' : ∀ n i, T (Nat.pair n i) = lengthUnits (u n) := fun n i => by simp [T]
  refine ⟨(min η 1).toReal, β, a, M, ENNReal.toReal_pos (lt_min hη one_pos).ne' hδ1, hβ, ha, fun n hn K hK => ?_⟩
  have hn1 : ENNReal.ofReal (ε n) ≤ min η 1 := (ENNReal.ofReal_le_iff_le_toReal hδ1).2 hn.le
  have hε1 : ε n < 1 := by
    refine hn.trans_le ?_
    have := ENNReal.toReal_mono ENNReal.one_ne_top (min_le_right η 1)
    simpa using this
  have hmem := hx (Nat.pair n 0)
  have main := cover_member (x := x (Nat.pair n 0)) (T := T (Nat.pair n 0)) hF hfr h9 hPr hL hR hmem.1 hmem.2.1 hmem.2.2.1
    (hsh _).2.1 hA.1 ht (fun i => Nat.pair n i) (fun i => ?_) (fun s hs hf => ?_) hK
  · rwa [hx', hT'] at main
  · refine hsmall _ ?_
    have hi := hx (Nat.pair n i)
    rw [← family_input hx hF (Nat.pair n i), marks_mean hF hi.1 hi.2.2.1 hD]
    have hG : MeasurableSet {v : SurfaceProfiles | restrictProfiles protoBand v 0 ∈ D} :=
      (measurable_pi_iff.2 fun q => (measurable_pi_apply (supportCoordinate protoBand q)).comp (measurable_pi_apply 0)) hD
    refine (htr Ω _ _ hi.1 hi.2.1 hi.2.2.1 (hlaw _) _ hG ?_).trans (min_le_left _ _)
    refine le_trans (le_of_eq ?_) ((ht.proto_bad hi.1 (fun j => (hi.2.1 0 j).2) hi.2.2.1 (h.1 n) hε1 ?_).trans
      (hn1.trans (min_le_left _ _)))
    · congr 1
      ext ω
      simp only [mem_ofPred_eq, hDdef, badSet, restrictProfiles, supportCoordinate_exact _ _ ht.support]
    · rw [hx', hT']; exact (h.2.2 n i).2.2.1
  · exact hshell (Nat.pair n 0) (fun i => Nat.pair n i) (fun i => ⟨by rw [hT', hT'], fun j => by
      rw [hx', hx']; exact (h.2.2 n i).1 j⟩) s hs hf

/-- Compact sets without the marks. -/
def markFreeBall (m : ℕ) : Set ℂ := {z | ‖z‖ ≤ m ∧ 1 / ((m : ℝ) + 1) ≤ ‖z‖ ∧ 1 / ((m : ℝ) + 1) ≤ ‖z - 1‖}

theorem markFreeBall_free (m : ℕ) : MarkFree (markFreeBall m) := by
  have h0 : ¬ 1 / ((m : ℝ) + 1) ≤ 0 := not_le.2 (by positivity)
  refine ⟨(isCompact_closedBall (0 : ℂ) m).of_isClosed_subset ?_ fun z hz => by simpa using hz.1,
    fun h => h0 (by simpa using h.2.1), fun h => h0 (by simpa using h.2.2)⟩
  exact (isClosed_le continuous_norm continuous_const).inter ((isClosed_le continuous_const continuous_norm).inter
    (isClosed_le continuous_const (continuous_id.sub continuous_const).norm))

theorem exists_markFreeBall {K : Set ℂ} (hK : IsCompact K) (h0 : (0:ℂ) ∉ K) (h1 : (1:ℂ) ∉ K) :
    ∃ m, K ⊆ markFreeBall m := by
  obtain ⟨R, hR⟩ := hK.isBounded.subset_closedBall (0 : ℂ)
  have pos : ∀ w : ℂ, w ∉ K → ∃ δ > 0, ∀ z ∈ K, δ ≤ ‖z - w‖ := fun w hw => by
    obtain ⟨δ, hδ, h⟩ := Metric.isOpen_iff.1 hK.isClosed.isOpen_compl w hw
    refine ⟨δ, hδ, fun z hz => ?_⟩
    by_contra h2
    exact h (Metric.mem_ball.2 (by rw [dist_eq_norm]; exact not_le.1 h2)) hz
  obtain ⟨δ, hδ, h2⟩ := pos 0 h0
  obtain ⟨δ', hδ', h3⟩ := pos 1 h1
  obtain ⟨m₁, hm₁⟩ := exists_nat_ge R
  obtain ⟨m₂, hm₂⟩ := exists_nat_one_div_lt (lt_min hδ hδ')
  have h4 : 1 / (((max m₁ m₂ : ℕ) : ℝ) + 1) ≤ 1 / ((m₂ : ℝ) + 1) :=
    one_div_le_one_div_of_le (by positivity) (by gcongr; exact le_max_right _ _)
  refine ⟨max m₁ m₂, fun z hz => ⟨?_, ?_, ?_⟩⟩
  · have h5 : ‖z‖ ≤ R := by simpa using hR hz
    exact h5.trans (hm₁.trans (by exact_mod_cast le_max_left _ _))
  · have := h2 z hz
    rw [sub_zero] at this
    exact h4.trans (hm₂.le.trans ((min_le_left _ _).trans this))
  · exact h4.trans (hm₂.le.trans ((min_le_right _ _).trans (h3 z hz)))

/-- The repaired U8.5-advance from the cover. -/
theorem advance_of_cover (h : CoverExists) : U8_5_advance_array := by
  intro Ω _ y ε u hy
  obtain ⟨ε₁, β, a, M, h1, hβ, ha, h2⟩ := h Ω y ε u hy
  refine ⟨ε₁, h1, fun n hn R _ => ⟨2 * β, 16 * M ^ 2 + 16 * β + 5, a, by positivity, by positivity, ha, ?_⟩⟩
  have hu : ∀ j, 0 < u n j := ((row_of_array hy n).2).1
  filter_upwards [ae_all_iff.2 fun m => h2 n hn _ (markFreeBall_free m)] with ω hω U hU
  obtain ⟨-, hc, -, h0, h1'⟩ := hU
  obtain ⟨m, hm⟩ := exists_markFreeBall hc h0 h1'
  exact budget_of_cover (A := fun j => (rawChartReaders (y n 0) R).area j ω)
    (ψ := fun j => (rawChartReaders (y n 0) R).project j ω)
    (D := fun j => (rawChartReaders (y n 0) R).chartDomain j ω) hu
    (hc.isBounded.subset subset_closure) (subset_closure.trans hm) hβ (ringCover_of_good R (hω m))

theorem advance_of_statements (hF : FieldInputMeasurable) (h9 : S08.P5_9) (hR : AlignedRings) (hC : ShellCatalogue)
    (hPr : ShellProducts) (hL : SurfaceLocalClass) (hfr : FrameKernels) : U8_5_advance_array :=
  advance_of_cover (cover_of_statements hF h9 hR hC hPr hL hfr)

end CriticalFK.P557

#print axioms CriticalFK.P557.advance_of_statements
#print axioms CriticalFK.P557.budget_of_cover
