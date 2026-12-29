import CriticalFK.P1761Top
import CriticalFK.P701FieldsLaw
import CriticalFK.P705Fields
import CriticalFK.P923Final
import CriticalFK.P924
import CriticalFK.P925
import CriticalFK.P513Sphere

/-! P1761: the repaired zero-one law from four facts: the germ of the fields (`FieldGerm`), small disks around almost every point
(`SmallDisks`), disks around a point are nested (`Nested`), and the place of the outermost disk is read from the fields (`WallRule`). -/
noncomputable section
open Set MeasureTheory ProbabilityTheory Filter Topology IGBlueprint
open scoped ENNReal NNReal Classical
namespace CriticalFK.P1761
open I01 P1432 P1586

abbrev win (z : ℂ) (n : ℕ) : Window := S15.germWindow z n

/-- Near almost every point the pair of fields of the free sphere is dominated by the ordinary pair. -/
def FieldGerm : Prop :=
  ∀ᵐ z ∂(volume : Measure ℂ), P555.LocalDomination (P701.freeRealLaw.prod S10.auxiliaryLaw) P555.ordinaryReference z

/-- Almost every point has arbitrarily small positive disks around it. -/
def SmallDisks : Prop :=
  ∀ (Ω : Type) [MeasurableSpace Ω] (x : RawSurfaceData Ω), IsSurface .free x →
    ∀ᵐ z ∂(volume : Measure ℂ), ∀ᵐ v ∂inputLaw x, ∀ n, ∃ a, DiskAt z (win z n) v a

/-- Two disks around one point lie one below the other. -/
def Nested : Prop :=
  ∀ (Ω : Type) [MeasurableSpace Ω] (x : RawSurfaceData Ω), IsSurface .free x →
    ∀ᵐ z ∂(volume : Measure ℂ), ∀ᵐ v ∂inputLaw x, ∀ a b, DiskAt z ⊤ v a → DiskAt z ⊤ v b → a <+: b ∨ b <+: a

/-- The place of the outermost disk around z in a small ball is read from the fields in this ball. -/
def WallRule : Prop :=
  ∀ (Ω : Type) [MeasurableSpace Ω] (x : RawSurfaceData Ω), IsSurface .free x → ∀ᵐ z ∂(volume : Measure ℂ),
    ∃ ω : ∀ n, S15.LocalPair (win z n) → Code, (∀ n, Measurable (ω n)) ∧ ∀ᵐ s ∂painted (inputLaw x), ∀ᶠ n in atTop,
      ∀ a, IsTop z (win z n) s.1 a → coreCode s.1 a = ω n (loc (win z n) s)

/-! ### Disks are left by small balls -/

theorem disk_mono {z : ℂ} {U V : Window} (h : (U : Set ℂ) ⊆ V) {v : SurfaceInput} {a : S12.Address} (hd : DiskAt z U v a) :
    DiskAt z V v a := by
  obtain ⟨h1, h2, p, h3, h4, h5, h6, h7, h8⟩ := hd
  exact ⟨h1, h2, p, h3, h4, h5, h6, h7.trans (image_mono h), h8⟩

theorem escape {z : ℂ} {v : SurfaceInput} (a : S12.Address) : ∀ᶠ n in atTop, ¬DiskAt z (win z n) v a := by
  by_cases h : ∃ n, DiskAt z (win z n) v a
  · obtain ⟨n, -, -, p, -, -, -, -, -, δ, hδ, h8⟩ := h
    have hlim := tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)
    refine (hlim.eventually (gt_mem_nhds hδ)).mono fun m hm hd => ?_
    obtain ⟨-, -, q, -, -, -, -, h7, -⟩ := hd
    have h9 : pt (z + (δ : ℂ)) ∈ pt '' ((win z m : Window) : Set ℂ) := h7 (h8 z rfl ⟨_, by
      rw [Metric.mem_closedBall, dist_eq_norm, add_sub_cancel_left, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hδ], rfl⟩)
    obtain ⟨y, hy, he⟩ := h9
    have hy' : y = z + (δ : ℂ) := OnePoint.coe_injective he
    have h10 : dist y z < 1 / ((m : ℝ) + 1) := hy
    rw [hy', dist_eq_norm, add_sub_cancel_left, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hδ] at h10
    exact absurd h10 (not_lt.2 hm.le)
  · exact .of_forall fun n hn => h ⟨n, hn⟩

theorem escape_prefixes {z : ℂ} {v : SurfaceInput} (a : S12.Address) :
    ∀ᶠ n in atTop, ∀ b, b <+: a → ¬DiskAt z (win z n) v b := by
  have h : ∀ᶠ n in atTop, ∀ b ∈ a.inits.toFinset, ¬DiskAt z (win z n) v b :=
    (Filter.eventually_all_finset _).2 fun b _ => escape b
  exact h.mono fun n hn b hb => hn b (by simpa using hb)

/-- Rare in the limit. -/
theorem rare {X : Type} [MeasurableSpace X] {P : Measure X} [IsProbabilityMeasure P] {S : ℕ → Set X} (hS : ∀ n, MeasurableSet (S n))
    (h : ∀ᵐ x ∂P, ∀ᶠ n in atTop, x ∉ S n) : Tendsto (fun n => P.real (S n)) atTop (𝓝 0) := by
  have h1 := tendsto_measure_of_ae_tendsto_indicator_of_isFiniteMeasure (μ := P) (A := ∅) (L := atTop) .empty hS
    (h.mono fun x hx => hx.mono fun n hn => by simp [hn])
  have h2 := (ENNReal.tendsto_toReal (measure_ne_top P ∅)).comp h1
  simpa [Function.comp_def, Measure.real] using h2

/-! ### The painted law of a surface -/

section law
variable {Ω : Type} [MeasurableSpace Ω] {x : RawSurfaceData Ω}

theorem painted_eq (hC : S02.CLE4SphereLaw) (h6 : S10.U6_1b) (hx : IsSurface .free x) :
    fieldInputLaw .marks x = painted (inputLaw x) := by
  have hf := P513.FieldCompanionExtension_of hC h6
  have : IsMarkovKernel fieldCompanionKernel := hf.1
  have hi := P589.FieldInputMeasurable_of hf
  obtain ⟨hp, -, hs, -⟩ := P589.surface_core .free x hx
  have hm := (P589.SurfaceInputMeasurable_of .free Ω x hx).2
  have hX := (hi .free Ω x hx .marks (by decide)).2.2.1
  rw [fieldInputLaw, P705.surfaceLaw_painted .marks x hs] at *
  let f := hm.mk (surfaceInput x)
  have hfm : Measurable f := hm.measurable_mk
  have hfe : surfaceInput x =ᵐ[x.primary.law] f := hm.ae_eq_mk
  let K : Kernel SurfaceInput S10.WallSample := (P705.paintedKernel .marks).comap (fun v : SurfaceInput => v.2.1.1) (by fun_prop)
  have hK : x.primary.law ⊗ₘ (P705.paintedKernel .marks).comap x.sphere hs = x.primary.law ⊗ₘ K.comap f hfm := by
    refine Measure.compProd_congr (hfe.mono fun ω h => ?_)
    rw [Kernel.comap_apply, Kernel.comap_apply, Kernel.comap_apply, ← h]
    rfl
  have e1 : fieldInput x =ᵐ[x.primary.law ⊗ₘ K.comap f hfm] Prod.map f id := by
    have h1 : ∀ᵐ s ∂(x.primary.law ⊗ₘ K.comap f hfm), surfaceInput x s.1 = f s.1 := by
      have h2 : ∀ᵐ ω ∂(x.primary.law ⊗ₘ K.comap f hfm).fst, surfaceInput x ω = f ω := by rw [Measure.fst_compProd]; exact hfe
      exact ae_of_ae_map measurable_fst.aemeasurable h2
    exact h1.mono fun s h => Prod.ext h rfl
  rw [hK, Measure.map_congr e1, P705.push_compProd hfm, painted, inputLaw, Measure.map_congr hfe]

theorem painted_prob (hC : S02.CLE4SphereLaw) (h6 : S10.U6_1b) (hx : IsSurface .free x) : IsProbabilityMeasure (painted (inputLaw x)) := by
  have hf := P513.FieldCompanionExtension_of hC h6
  have : IsMarkovKernel fieldCompanionKernel := hf.1
  have := (P589.surface_core _ x hx).1
  have : IsProbabilityMeasure (inputLaw x) :=
    (Measure.isProbabilityMeasure_map_iff (P589.SurfaceInputMeasurable_of .free Ω x hx).2).2 inferInstance
  unfold painted
  infer_instance

theorem painted_marginal (hC : S02.CLE4SphereLaw) (h6 : S10.U6_1b) (hx : IsSurface .free x) :
    (painted (inputLaw x)).fst = inputLaw x := by
  have hf := P513.FieldCompanionExtension_of hC h6
  have : IsMarkovKernel fieldCompanionKernel := hf.1
  have := (P589.surface_core _ x hx).1
  have : IsProbabilityMeasure (inputLaw x) :=
    (Measure.isProbabilityMeasure_map_iff (P589.SurfaceInputMeasurable_of .free Ω x hx).2).2 inferInstance
  unfold painted
  rw [Measure.fst_compProd]

theorem painted_fst (hC : S02.CLE4SphereLaw) (h6 : S10.U6_1b) (hx : IsSurface .free x) {p : SurfaceInput → Prop}
    (h : ∀ᵐ v ∂inputLaw x, p v) : ∀ᵐ s ∂painted (inputLaw x), p s.1 := by
  rw [← painted_marginal hC h6 hx] at h
  exact ae_of_ae_map measurable_fst.aemeasurable h

/-- **The germ of the fields of a surface is trivial.** -/
theorem germ_trivial (hC : S02.CLE4SphereLaw) (h6 : S10.U6_1b) (hx : IsSurface .free x) {z : ℂ}
    (hz : P555.LocalDomination (P701.freeRealLaw.prod S10.auxiliaryLaw) P555.ordinaryReference z) :
    ∀ A, MeasurableSet[⨅ n, MeasurableSpace.comap (loc (win z n)) inferInstance] A →
      painted (inputLaw x) A = 0 ∨ painted (inputLaw x) A = 1 := by
  have hi := P589.FieldInputMeasurable_of (P513.FieldCompanionExtension_of hC h6)
  have hP := painted_prob hC h6 hx
  have hQ : IsProbabilityMeasure ((painted (inputLaw x)).map (inputFields .marks)) :=
    (Measure.isProbabilityMeasure_map_iff fields_measurable.aemeasurable).2 inferInstance
  have hac : (painted (inputLaw x)).map (inputFields .marks) ≪ P701.freeRealLaw.prod S10.auxiliaryLaw := by
    rw [← painted_eq hC h6 hx]
    exact P701.fieldsLaw_ac hC h6 hi hx
  have : IsProbabilityMeasure S10.auxiliaryLaw := S10.auxiliaryLaw_spec.1
  have hfin : IsFiniteMeasure (P701.freeRealLaw.prod S10.auxiliaryLaw) := by
    have : IsFiniteMeasure P701.freeRealLaw := by unfold P701.freeRealLaw P701.unitRealLaw; infer_instance
    infer_instance
  have := P923.Gap5_of.1
  have h1 := P924.Gap6_of _ _ _ z hac hz (P923.Gap5_of.2 z)
  have h2 := P925.Gap7_of _ (painted (inputLaw x)) (inputFields .marks) fields_measurable z h1
  intro A hA
  refine h2 A ?_
  refine MeasurableSpace.measurableSet_iInf.2 fun n => ?_
  exact (le_sup_left : _ ≤ S15.completedSigma _ _) _ (MeasurableSpace.measurableSet_iInf.1 hA n)

end law

/-! ### Assembly -/

theorem input_measurable {X : Type} [MeasurableSpace X] {f : X → SurfaceInput} (h1 : ∀ d, Measurable fun s => (f s).1 d)
    (h2 : Measurable fun s => (f s).2.1) (h3 : ∀ d, Measurable fun s => (f s).2.2 d) : Measurable f :=
  (measurable_pi_iff.2 h1).prodMk (h2.prodMk (measurable_pi_iff.2 h3))

/-- **Two events of positive mass contain a pair of inputs which shares a disk**, for an explored surface. -/
theorem explored_meets (hC : S02.CLE4SphereLaw) (h6 : S10.U6_1b) {Ω : Type} [MeasurableSpace Ω] {x : RawSurfaceData Ω}
    (hx : IsSurface .free x) (hE : Explored (inputLaw x)) (hcol : P1586.ColourOf (fieldInputLaw .marks x)) {z : ℂ}
    (h1 : P555.LocalDomination (P701.freeRealLaw.prod S10.auxiliaryLaw) P555.ordinaryReference z)
    (h2 : ∀ᵐ v ∂inputLaw x, ∀ n, ∃ a, DiskAt z (win z n) v a)
    (h3 : ∀ᵐ v ∂inputLaw x, ∀ a b, DiskAt z ⊤ v a → DiskAt z ⊤ v b → a <+: b ∨ b <+: a)
    {ω : ∀ n, S15.LocalPair (win z n) → Code} (hω : ∀ n, Measurable (ω n))
    (h4 : ∀ᵐ s ∂painted (inputLaw x), ∀ᶠ n in atTop, ∀ a, IsTop z (win z n) s.1 a → coreCode s.1 a = ω n (loc (win z n) s)) :
    Meets (inputLaw x) z := by
  have hP := painted_prob hC h6 hx
  have hst (n : ℕ) : StandardBorelSpace (S15.LocalPair (win z n)) := P589.localPair_standardBorel _
  choose κ hκ hlaw using fun n => hE z (win z n)
  let P := painted (inputLaw x)
  rw [painted_eq hC h6 hx] at hcol
  choose col _ hcol using fun n => hcol {z} (win z n) isCompact_singleton
  have hcol' : ∀ᵐ s ∂P, ∀ n a, DiskAt z (win z n) s.1 a → P598.blueAt s.1 a = col n (loc (win z n) s,coreCode s.1 a) :=
    ae_all_iff.2 fun n => ae_all_iff.2 (hcol n)
  obtain ⟨N, hNs, mN, hN0⟩ := exists_measurable_superset_of_null hcol'
  have hN (s : FieldInput) (hs : s ∉ N) := not_not.1 fun h => hs (hNs h)
  have hNe (S : Set FieldInput) : (S \ N : Set FieldInput) =ᵐ[P] S := diff_null_ae_eq_self hN0
  let κ' (n : ℕ) : Kernel (S15.LocalPair (win z n)) Content := (κ n).comap (fun l => (l,ω n l)) (measurable_id.prodMk (hω n))
  have hκ' (n) : IsMarkovKernel (κ' n) := inferInstance
  let t (n : ℕ) (s : FieldInput) : S12.Address := topAt z (win z n) s.1
  have ht (n) : Measurable (t n) := (topAt_measurable z _).comp measurable_fst
  let r (n : ℕ) (s : FieldInput) : Outer := outer z (win z n) (t n s) s
  have hr (n) : Measurable (r n) := read_top (g := fun a s => outer z (win z n) a s) fun a => outer_measurable z _ a
  let c (n : ℕ) (s : FieldInput) : Content := inside (t n s) s.1
  have hc (n) : Measurable (c n) := read_top (g := fun a s => inside a s.1) fun a => (inside_measurable a).comp measurable_fst
  let H (n : ℕ) : Set FieldInput := ruled z (win z n) (ω n)
  have hH (n) : MeasurableSet (H n) := ruled_meas (hω n)
  let G (n : ℕ) : Set FieldInput := {s | ∃ b, b ≠ [] ∧ DiskAt z (win z n) s.1 (t n s ++ b)}
  have hG (n) : MeasurableSet (G n) := by
    have : G n = ⋃ b, ⋃ (_ : b ≠ []), ⋃ a, t n ⁻¹' {a} ∩ {s | DiskAt z (win z n) s.1 (a ++ b)} := by
      ext s; simp [G]
    rw [this]
    exact .iUnion fun b => .iUnion fun _ => .iUnion fun a =>
      (ht n (measurableSet_singleton a)).inter (measurable_fst (disk_meas z _ (a ++ b)))
  have k2 := painted_fst hC h6 hx h2
  have k3 := painted_fst hC h6 hx h3
  have hch : ∀ᵐ s ∂P, ∀ n, Chosen z (win z n) s.1 (t n s) := k2.mono fun s hs n => exists_chosen (hs n)
  have hH0 : Tendsto (fun n => P.real (H n)ᶜ) atTop (𝓝 0) := by
    refine rare (fun n => (hH n).compl) ?_
    filter_upwards [hch, h4] with s hs hs'
    exact hs'.mono fun n hn => fun h => h ⟨hs n, hn _ (hs n).1⟩
  have hG0 : Tendsto (fun n => P.real (G n)ᶜ) atTop (𝓝 0) := by
    refine rare (fun n => (hG n).compl) ?_
    filter_upwards [hch, k2, k3] with s hs hs2 hs3
    refine .of_forall fun n => fun h => h ?_
    obtain ⟨m, hm, hnm⟩ := ((escape_prefixes (z := z) (v := s.1) (t n s)).and (eventually_ge_atTop n)).exists
    obtain ⟨a, ha⟩ := hs2 m
    have hU : ((win z m : Window) : Set ℂ) ⊆ (win z n : Window) :=
      Metric.ball_subset_ball (one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.succ_le_succ hnm))
    have hT {k} {a} (h : DiskAt z (win z k) s.1 a) : DiskAt z ⊤ s.1 a := disk_mono (subset_univ _) h
    rcases hs3 _ _ (hT (hs n).1.1) (hT ha) with ⟨b, hb⟩ | h
    · refine ⟨b, fun e => hm a ?_ ha, hb ▸ disk_mono hU ha⟩
      rw [← hb, e, List.append_nil]
    · exact absurd ha (hm a h)
  have hrare (d : S12.Address) : Tendsto (fun n => P.real {s | t n s <+: d}) atTop (𝓝 0) := by
    refine rare (S := fun n => {s | t n s <+: d}) (fun n => ht n (.of_discrete (s := {a | a <+: d}))) ?_
    filter_upwards [hch] with s hs
    exact (escape_prefixes (z := z) (v := s.1) d).mono fun n hn h => hn _ h (hs n).1.1
  have hshown : Measurable[shownSpace P r] (fun s : FieldInput => s.1) := by
    have small {Y : Type} [MeasurableSpace Y] {q : FieldInput → Y} (hq : Measurable q) {q' : Outer → Y} (hq' : Measurable q')
        (d : S12.Address) (h : ∀ n s, ¬t n s <+: d → q' (r n s) = q s) : Measurable[shownSpace P r] q := by
      refine shown_of_reading hq (q' := fun _ => q') (fun _ => hq') ?_
      refine squeeze_zero (fun _ => measureReal_nonneg) (fun n => measureReal_mono fun s hs => ?_) (hrare d)
      by_contra hn
      exact hs (h n s hn)
    refine @input_measurable FieldInput (shownSpace P r) _ (fun d => ?_) ?_ fun d => ?_
    · exact small (q := fun s => s.1.1 d) (by fun_prop) (q' := fun o => o.1.1.1 d) (by fun_prop) d fun n s hn => ite_eq_right hn
    · refine shown_of_reading (q := fun s : FieldInput => s.1.2.1) (by fun_prop) (q' := fun _ o => o.1.1.2.1) (fun _ => by fun_prop) ?_
      have e : ∀ n, {s | (r n s).1.1.2.1 ≠ s.1.2.1} = ∅ := fun n => eq_empty_of_forall_notMem fun s hs => hs rfl
      simp only [e, measureReal_empty]
      exact tendsto_const_nhds
    · exact small (q := fun s => s.1.2.2 d) (by fun_prop) (q' := fun o => o.1.1.2.2 d) (by fun_prop) d fun n s hn => ite_eq_right hn
  have hfst (B : Set SurfaceInput) (hB : MeasurableSet B) (h0 : inputLaw x B ≠ 0) : P (Prod.fst ⁻¹' B) ≠ 0 := by
    intro h
    have h5 : ∀ᵐ s ∂P, s.1 ∉ B := measure_eq_zero_iff_ae_notMem.1 h
    have h7 : P.fst B = 0 := by rw [Measure.fst_apply hB]; exact h
    rw [show P.fst = inputLaw x from painted_marginal hC h6 hx] at h7
    exact h0 h7
  intro B C hB hC' hB0 hC0
  obtain ⟨n, s, ⟨hsB, ⟨hsH, hsN⟩, b, hb, hsb⟩, s', ⟨hsC, ⟨hsH', hsN'⟩, -⟩, hl, he⟩ := exists_pair (P := P) (fun n => loc (win z n))
    (fun n => loc_measurable _) r hr c hc (fun n => H n \ N)
    (fun n => (hH n).diff mN) κ'
    (fun n m h => by
      have h5 := MeasurableSpace.comap_mono (g := inputFields .marks) (P924.restrictionSigma_antitone z h)
      simp only [S15.restrictionSigma, MeasurableSpace.comap_comp] at h5
      exact h5)
    (germ_trivial hC h6 hx h1) (fun n D B hD hB => by
      have e : ((H n \ N) ∩ r n ⁻¹' B : Set FieldInput) =ᵐ[P] (H n ∩ r n ⁻¹' B : Set FieldInput) := (hNe _).inter (ae_eq_refl _)
      rw [measure_congr (e.inter (ae_eq_refl _)), setLIntegral_congr e]
      exact top_law (hω n) (hlaw n) hD hB)
    (hH0.congr fun n => (measureReal_congr (hNe (H n)).compl).symm) G hG hG0
    (hshown hB) (hshown hC') (hfst B hB hB0) (hfst C hC' hC0)
  refine ⟨s.1, hsB, s'.1, hsC, shares_of_inside hsH.1.1.1.1 hsH'.1.1.1.1 hb hsb he ?_⟩
  rw [hN s hsN n _ hsH.1.1.1, hN s' hsN' n _ hsH'.1.1.1, hsH.2, hsH'.2]
  exact congrArg (fun l => col n (l,ω n l)) hl

/-- **The repaired zero-one law** from the four facts. -/
theorem repaired_of_facts (hC : S02.CLE4SphereLaw) (h6 : S10.U6_1b) (h1 : FieldGerm) (h2 : SmallDisks) (h3 : Nested)
    (h4 : WallRule) : GermZeroOne_repaired := by
  rintro Ω _ x hx ⟨Ω', _, y, hy, hE, hcol, hac⟩
  have := (P589.surface_core _ x hx).1
  have : IsProbabilityMeasure (inputLaw x) :=
    (Measure.isProbabilityMeasure_map_iff (P589.SurfaceInputMeasurable_of .free Ω x hx).2).2 inferInstance
  filter_upwards [h1, h2 Ω' y hy, h3 Ω' y hy, h4 Ω' y hy] with z k1 k2 k3 k4
  obtain ⟨ω, hω, k4⟩ := k4
  exact zeroOne_of_meets (meets_of_view hac (explored_meets hC h6 hy hE hcol k1 k2 k3 hω k4))

end CriticalFK.P1761
#print axioms CriticalFK.P1761.repaired_of_facts
