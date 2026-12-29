import CriticalFK.P1995Use
import CriticalFK.P1998Plan

/-! P1995: the repaired twins serve `P1622.TwinWeyl` too (`weyl_of_rooted`). The proofs are those of `P1622Plan` (author: P1622), with the root point in the link. -/
noncomputable section
open Set MeasureTheory ProbabilityTheory Filter Topology IGBlueprint
open scoped ENNReal NNReal Classical
namespace CriticalFK.P1995
open I01 P701 P1621 P1622 P598 P1998

/-- `P1622.Linked` with the root point. -/
def RootedOne (t : ℝ) (U W : Window) (m : ℕ) (v v' : FieldInput) : Prop := Linked t U W m v v' ∧ SameRoot 0 1 v.1 v'.1

/-- New text of `P1622.Gap6`. -/
def OneTwins : Prop := ForPairs fun x y _ _ t => ∀ U W : Window, Inside W U → ∀ K : Set ℂ, IsCompact K → K ⊆ points W →
  ∀ (e : LocalChartType) (G : Set (_ × MosaicMarks)), (G.Nonempty → P1629.Normal e.1) → MeasurableSet G → (∀ p ∈ G, Good .marks x K (points W) e p) →
    ∃ E : ℕ → Set (_ × MosaicMarks), (∀ m, MeasurableSet (E m) ∧ E m ⊆ G) ∧
      (∀ᵐ p ∂x.primary.law.prod mosaicMarkLaw, p ∈ G → ∃ m, p ∈ E m) ∧
      ∀ m Γ, Couples (surfaceLaw .marks x) (surfaceLaw .marks y) Γ → (∀ᵐ r ∂Γ, RootedOne t U W m (fieldInput x r.1) (fieldInput y r.2)) →
        ∃ Λ, Couples (ptLaw x) (ptLaw y) Λ ∧ Λ.map samples ≪ Γ ∧
          Γ.restrict {r | mosaicMarkLaw {u | (r.1.1,u) ∈ E m} ≠ 0} ≪ Λ.map samples ∧
          ∀ᵐ q ∂Λ, ∃ e', (P1629.Normal e.1 ∧ P1629.Normal e'.1) ∧ TwinCharts x y K W e e' (ptChart q.1,ptChart q.2)

theorem one_of_rooted (h : RootedTwins) : OneTwins := by
  intro κ κ' Ω Ω' _ _ _ _ x y T T' F F' L N t hx hy ex ey hv ht hr U W hW K hK hKW e G he hG hg
  obtain ⟨E,e1,e2,e3⟩ := h.occurring κ κ' Ω Ω' x y T T' F F' L N t hx hy ex ey hv ht hr 0 1 ∅ one_ne_zero U W hW K hK hKW e G he hG
    (by rw [image_one, seen_one]; exact hg)
  refine ⟨E,e1,e2,fun m Γ hΓ hl => ?_⟩
  obtain ⟨Λ,l1,l2,l3,l4⟩ := e3 1 one_pos (by simp) m Γ hΓ (hl.mono fun r hr => ⟨link_one.2 hr.1,hr.2⟩)
  exact ⟨Λ,l1,l2,l3,l4.mono fun q ⟨e',hN,hq⟩ => ⟨e',hN,charts_one.1 hq⟩⟩

section Pair
variable {κ κ' : SurfaceKind} {Ω Ω' : Type} [MeasurableSpace Ω] [MeasurableSpace Ω'] [StandardBorelSpace Ω] [StandardBorelSpace Ω']
  {x : RawSurfaceData Ω} {y : RawSurfaceData Ω'} {T T' : CostUnits} {F F' : LocalReaders} {L : BlockLimits Ω} {N : BlockLimits Ω'} {t : ℝ}

theorem linked_family (hi : FieldInputMeasurable) (HC : P1860.CutInputs) (g1 : P1622.Gap1) (g2 : P1622.Gap2) (g3 : P1622.Gap3) (g4 : P1622.Gap4) (hx : IsSurfaceBlocks κ x T F L) (hy : IsSurfaceBlocks κ' y T' F' N)
    (ex : K13.HasExploration (inputLaw x)) (ey : K13.HasExploration (inputLaw y)) (hv : ∃ V : ViewReaders, V.IsBorel ∧ V.Reads x L ∧ V.Reads y N)
    (ht : 0 < t) (hr : Tendsto (fun j => y.primary.scale j / x.primary.scale j) atTop (𝓝 t)) {U O V W : Window} (hO : Inside O U) (hV : Inside V O) (hW : Inside W V)
    (P : Measure (Fields × Fields)) [IsProbabilityMeasure P] (p1 : P.map Prod.fst ≪ fieldsLaw x) (p2 : P.map Prod.snd ≪ fieldsLaw y) (hP : ∀ᵐ p ∂P, FieldsLinked t U p) (m : ℕ) :
    ∃ Δ : ℕ → Measure (FieldInput × FieldInput), (∀ n, Couples (fieldInputLaw .marks x) (fieldInputLaw .marks y) (Δ n) ∧ (Δ n).map (Prod.map readFields readFields) ≪ P ∧
      ∀ᵐ v ∂Δ n, RootedOne t U W m v.1 v.2) ∧ Covers P (fieldInputLaw .marks x) readFields readFields Δ := by
  obtain ⟨q,hq⟩ := ex
  obtain ⟨q',hq'⟩ := ey
  have ex : K13.HasExploration (inputLaw x) := ⟨q,hq⟩
  have ey : K13.HasExploration (inputLaw y) := ⟨q',hq'⟩
  have i1 := hq.markov
  have i2 := hq'.markov
  have i3 := (hi _ _ x hx.1 .marks (by decide)).1
  have i4 := (hi _ _ y hy.1 .marks (by decide)).1
  have i5 : IsFiniteMeasure (fieldInputLaw .marks x) := by unfold fieldInputLaw; infer_instance
  have i6 : IsFiniteMeasure (fieldInputLaw .marks y) := by unfold fieldInputLaw; infer_instance
  have w1 := (joint_shown hi hx.1 hq).and (joint_nice HC hi hx.1 hq)
  have w2 := (joint_shown hi hy.1 hq').and (joint_nice HC hi hy.1 hq')
  have i7 : IsFiniteMeasure (K13.jointInput x q) := by unfold K13.jointInput; infer_instance
  have e1 : (K13.jointInput x q).map Prod.fst = fieldInputLaw .marks x := Measure.fst_compProd _ _
  have e2 : (K13.jointInput y q').map Prod.fst = fieldInputLaw .marks y := Measure.fst_compProd _ _
  obtain ⟨B2,S2,b2,c2,s2,r2⟩ := g2 m κ κ' Ω Ω' x y T T' F F' L N t hx hy ex ey hv ht hr q q' hq hq' U O V W hO hV hW
  obtain ⟨B3,S3,b3,c3,s3,r3⟩ := g3 κ κ' Ω Ω' x y T T' F F' L N t hx hy ex ey hv ht hr q q' hq hq' U O V W hO hV hW
  obtain ⟨B4,S4,b4,c4,s4,r4⟩ := g4 κ κ' Ω Ω' x y T T' F F' L N t hx hy ex ey hv ht hr q q' hq hq' U O V W hO hV hW
  choose Γ hΓ f1 sh cov using g1 κ κ' Ω Ω' x y T T' F F' L N t hx hy ex ey hv ht hr q q' hq hq' U O V hO hV P p1 p2 hP
  let C : ℕ → Set Explored := fun n => upTo B2 n ∩ upTo B3 n ∩ upTo B4 n
  have hC : ∀ n, MeasurableSet (C n) := fun n => ((upTo_measurable b2 n).inter (upTo_measurable b3 n)).inter (upTo_measurable b4 n)
  have cC : ∀ᵐ r ∂K13.jointInput x q, ∃ n, r ∈ C n := by
    filter_upwards [c2,c3,c4] with r ⟨n2,h2⟩ ⟨n3,h3⟩ ⟨n4,h4⟩
    exact ⟨n2 + n3 + n4,⟨mem_iUnion₂.2 ⟨n2,by omega,h2⟩,mem_iUnion₂.2 ⟨n3,by omega,h3⟩⟩,mem_iUnion₂.2 ⟨n4,by omega,h4⟩⟩
  let Γ' : ℕ → Measure (Explored × Explored) := fun n => (Γ n).restrict (Prod.fst ⁻¹' C n)
  have hΓ' : ∀ n, Couples (K13.jointInput x q) (K13.jointInput y q') (Γ' n) := fun n => (hΓ n).restrict _
  have cov' : Covers P (K13.jointInput x q) fieldsAt fieldsAt Γ' :=
    (covers_restrict (Γ := fun n (_ : Unit) => Γ n) cov hC cC).reindex fun p => ⟨p.1,Measure.AbsolutelyContinuous.rfl⟩
  have hF : Measurable (fieldsAt) := readFields_measurable.comp measurable_fst
  have link : ∀ n, ∀ᵐ r ∂Γ' n, RootedOne t U W m r.1.1 r.2.1 := fun n => by
    have a1 : ∀ᵐ r ∂Γ n, FieldsLinked t U (fieldsAt r.1,fieldsAt r.2) := ae_of_ae_map (hF.prodMap hF).aemeasurable ((f1 n).ae_le hP)
    have a2 := ae_restrict_mem (μ := Γ n) (measurable_fst (β := Explored) (hC n))
    filter_upwards [ae_restrict_of_ae a1,ae_restrict_of_ae (sh n),a2,(hΓ' n).snd_ae s2,(hΓ' n).snd_ae s3,(hΓ' n).snd_ae s4,(hΓ' n).fst_ae w1,(hΓ' n).snd_ae w2] with r h1 h2 h3 h5 h6 h7 h8 h9
    obtain ⟨⟨m2,m3⟩,m4⟩ := h3
    obtain ⟨j2,l2,m2⟩ := mem_iUnion₂.1 m2
    obtain ⟨j3,l3,m3⟩ := mem_iUnion₂.1 m3
    obtain ⟨j4,l4,m4⟩ := mem_iUnion₂.1 m4
    exact ⟨⟨h1,r2 j2 _ m2 _ h5 h1 (h2.mono l2),r3 j3 _ m3 _ h6 h1 (h2.mono l3),r4 j4 _ m4 _ h7 h1 (h2.mono l4)⟩,_,_,h8.1,h9.1,h8.2,h9.2,by rw [affine_id]; exact h2.spot⟩
  refine ⟨fun n => (Γ' n).map (Prod.map Prod.fst Prod.fst),fun n => ⟨?_,?_,?_⟩,?_⟩
  · rw [← e1, ← e2]; exact (hΓ' n).map measurable_fst measurable_fst
  · rw [Measure.map_map (readFields_measurable.prodMap readFields_measurable) (measurable_fst.prodMap measurable_fst)]
    exact (Measure.restrict_le_self.absolutelyContinuous.map (hF.prodMap hF)).trans (f1 n)
  · have := (hΓ' n).finite
    exact P192.ae_map_push (P := fun v : FieldInput × FieldInput => RootedOne t U W m v.1 v.2) (measurable_fst.prodMap measurable_fst) (link n)
  · rw [← e1]
    exact covers_push measurable_fst measurable_fst readFields_measurable cov'

theorem chart_family (hi : FieldInputMeasurable) (g5 : P2067.ChartsNormal) (g6 : OneTwins) (g7 : P1622.Gap7) (g8 : P1622.Gap8) (hx : IsSurfaceBlocks κ x T F L) (hy : IsSurfaceBlocks κ' y T' F' N)
    (ex : K13.HasExploration (inputLaw x)) (ey : K13.HasExploration (inputLaw y)) (hv : ∃ V : ViewReaders, V.IsBorel ∧ V.Reads x L ∧ V.Reads y N)
    (ht : 0 < t) (hr : Tendsto (fun j => y.primary.scale j / x.primary.scale j) atTop (𝓝 t)) {U W : Window} (hW : Inside W U) {K : Set ℂ} (hK : IsCompact K) (hKW : K ⊆ points W)
    {P : Measure (Fields × Fields)} [IsProbabilityMeasure P] {a : Ω × S10.WallSample → Fields} {b : Ω' × S10.WallSample → Fields} (ha : Measurable a) (hb : Measurable b)
    {Γ : ℕ → ℕ → Measure ((Ω × S10.WallSample) × (Ω' × S10.WallSample))}
    (hΓ : ∀ m n, Couples (surfaceLaw .marks x) (surfaceLaw .marks y) (Γ m n) ∧ (Γ m n).map (Prod.map a b) ≪ P ∧
      ∀ᵐ r ∂Γ m n, RootedOne t U W m (fieldInput x r.1) (fieldInput y r.2))
    (hc : ∀ m, Covers P (surfaceLaw .marks x) a b (Γ m)) :
    ∃ Λ : (ℕ × LocalChartType) × ℕ → Measure (Pt Ω × Pt Ω'), (∀ i, Couples (ptLaw x) (ptLaw y) (Λ i) ∧ ((Λ i).map samples).map (Prod.map a b) ≪ P ∧ ∀ᵐ q ∂Λ i, Fits x y L N K U q) ∧
      Covers P (surfaceLaw .marks x) a b fun i => (Λ i).map samples := by
  obtain ⟨D,hD,cD⟩ := g5 κ Ω x T F L hx K W hK hKW hW.1
  choose E hE cE hΛ using fun e => g6 κ κ' Ω Ω' x y T T' F F' L N t hx hy ex ey hv ht hr U W hW K hK hKW e (D e) (hD e).1 (hD e).2.1 (hD e).2.2
  choose Λ c1 c2 c3 c4 using fun e m n => hΛ e m (Γ m n) (hΓ m n).1 (hΓ m n).2.2
  let B : ℕ × LocalChartType → Set (Ω × S10.WallSample) := fun k => {s | mosaicMarkLaw {u | (s.1,u) ∈ E k.2 k.1} ≠ 0}
  have hB : ∀ k, MeasurableSet (B k) := fun k => by
    have h1 : Measurable fun ω : Ω => mosaicMarkLaw (Prod.mk ω ⁻¹' E k.2 k.1) := measurable_measure_prodMk_left (hE k.2 k.1).1
    exact ((h1.comp (measurable_fst (β := S10.WallSample))) (measurableSet_singleton 0)).compl
  have cB : ∀ᵐ s ∂surfaceLaw .marks x, ∃ k, s ∈ B k := by
    have h1 : ∀ᵐ ω ∂x.primary.law, ∀ e, ∀ᵐ u ∂mosaicMarkLaw, (ω,u) ∈ D e → ∃ m, (ω,u) ∈ E e m :=
      ae_all_iff.2 fun e => Measure.ae_ae_of_ae_prod (cE e)
    have h2 : ∀ᵐ ω ∂x.primary.law, ∃ (e : LocalChartType) (m : ℕ), mosaicMarkLaw {u | (ω,u) ∈ E e m} ≠ 0 := by
      filter_upwards [cD,h1] with ω ⟨e,he⟩ h
      refine ⟨e,?_⟩
      by_contra hn
      push Not at hn
      refine he (measure_mono_null (t := {u | (ω,u) ∈ D e ∧ ¬∃ m, (ω,u) ∈ E e m} ∪ ⋃ m, {u | (ω,u) ∈ E e m}) (fun u hu => ?_) (measure_union_null ?_ (measure_iUnion_null hn)))
      · by_cases h' : ∃ m, (ω,u) ∈ E e m
        · exact .inr (mem_iUnion.2 h')
        · exact .inl ⟨hu,h'⟩
      · refine measure_eq_zero_iff_ae_notMem.2 ((h e).mono fun u hu hu' => hu'.2 (hu hu'.1))
    rw [← (hi _ _ x hx.1 .marks (by decide)).2.1] at h2
    filter_upwards [ae_of_ae_map measurable_fst.aemeasurable h2] with s ⟨e,m,h⟩
    exact ⟨(m,e),h⟩
  refine ⟨fun i => Λ i.1.2 i.1.1 i.2,fun i => ⟨c1 _ _ _,?_,?_⟩,?_⟩
  · exact ((c2 _ _ _).map (ha.prodMap hb)).trans (hΓ _ _).2.1
  · obtain ⟨⟨m,e⟩,n⟩ := i
    have hl : ∀ᵐ q ∂Λ e m n, RootedOne t U W m (ptInput x q.1) (ptInput y q.2) :=
      ae_of_ae_map samples_measurable.aemeasurable ((c2 e m n).ae_le (hΓ m n).2.2)
    filter_upwards [c4 e m n,g7 κ κ' Ω Ω' x y T T' F F' L N t hx hy ex ey hv ht hr U W hW K hK hKW m _ (c1 e m n) (hl.mono fun _ h => h.1),
      g8 κ κ' Ω Ω' x y T T' F F' L N t hx hy ex ey hv ht hr U W hW K hK hKW m _ (c1 e m n) (hl.mono fun _ h => h.1)] with q ⟨e',hN,h⟩ h7 h8
    exact fits_of hW hN h (h7 e e' h) (h8 e e' h)
  · exact (covers_restrict (κ := ℕ × LocalChartType) (ι := ℕ) (Γ := fun k n => Γ k.1 n) (fun k => hc k.1) hB cB).mono fun i => c3 i.1.2 i.1.1 i.2

/-- A coupling over P which reaches almost every sample of x. -/
theorem one_side (hi : FieldInputMeasurable) (HC : P1860.CutInputs) (g1 : P1622.Gap1) (g2 : P1622.Gap2) (g3 : P1622.Gap3) (g4 : P1622.Gap4) (g5 : P2067.ChartsNormal) (g6 : OneTwins) (g7 : P1622.Gap7) (g8 : P1622.Gap8)
    (hx : IsSurfaceBlocks κ x T F L) (hy : IsSurfaceBlocks κ' y T' F' N)
    (ex : K13.HasExploration (inputLaw x)) (ey : K13.HasExploration (inputLaw y)) (hv : ∃ V : ViewReaders, V.IsBorel ∧ V.Reads x L ∧ V.Reads y N)
    (ht : 0 < t) (hr : Tendsto (fun j => y.primary.scale j / x.primary.scale j) atTop (𝓝 t)) {K : Set ℂ} {U : Window} (hK : IsCompact K) (hKU : K ⊆ (U : Set ℂ))
    (P : Measure (Fields × Fields)) [IsProbabilityMeasure P] (p1 : P.map Prod.fst ≪ fieldsLaw x) (p2 : P.map Prod.snd ≪ fieldsLaw y) (hP : ∀ᵐ p ∂P, FieldsLinked t U p) :
    ∃ Λ : Measure (Pt Ω × Pt Ω'), IsLift x y P Λ ∧ (fieldsLaw x ≪ P.map Prod.fst → fieldInputLaw .marks x ≪ Λ.map fun q => ptInput x q.1) ∧ ∀ᵐ q ∂Λ, Fits x y L N K U q := by
  obtain ⟨O₀,oO,h1,h2,h3⟩ := exists_open_between_and_isCompact_closure hK U.isOpen hKU
  obtain ⟨V₀,oV,h4,h5,h6⟩ := exists_open_between_and_isCompact_closure hK oO h1
  obtain ⟨W₀,oW,h7,h8,h9⟩ := exists_open_between_and_isCompact_closure hK oV h4
  let O : Window := ⟨O₀,oO⟩
  let V : Window := ⟨V₀,oV⟩
  let W : Window := ⟨W₀,oW⟩
  have hO : Inside O U := ⟨h3,h2⟩
  have hV : Inside V O := ⟨h6,h5⟩
  have hW : Inside W V := ⟨h9,h8⟩
  have hWU : Inside W U := ⟨h9,h8.trans (subset_closure.trans (h5.trans (subset_closure.trans h2)))⟩
  choose Δ dΔ cΔ using linked_family hi HC g1 g2 g3 g4 hx hy ex ey hv ht hr hO hV hW P p1 p2 hP
  choose Γ dΓ cΓ using fun m => sample_family hi hx.1 hy.1 (P := P) (R := RootedOne t U W m) (dΔ m) (cΔ m)
  have i3 := (hi _ _ x hx.1 .marks (by decide)).1
  let a := readFields ∘ inputAt hi hx.1
  let b := readFields ∘ inputAt hi hy.1
  have ha : Measurable a := readFields_measurable.comp (inputAt_measurable hi hx.1)
  have hb : Measurable b := readFields_measurable.comp (inputAt_measurable hi hy.1)
  have hab := ha.prodMap hb
  obtain ⟨Λ,dΛ,cΛ⟩ := chart_family hi g5 g6 g7 g8 hx hy ex ey hv ht hr hWU hK h7 ha hb dΓ cΓ
  have fin := fun i => (dΛ i).1.finite
  have ea : (surfaceLaw .marks x).map a = fieldsLaw x := by
    rw [← Measure.map_map readFields_measurable (inputAt_measurable hi hx.1), inputAt_law]; rfl
  have cc := fields_ac ha hb (P := P) (by rw [ea]; exact p1) cΛ
  have s0 : Measurable (samples (Ω := Ω) (Ω' := Ω')) := samples_measurable
  simp only [Measure.map_map hab s0] at cc
  obtain ⟨M,m1,m2,m3⟩ := exists_exact (P := P) Λ (a := Prod.map a b ∘ samples) (fun i => (hab.comp s0).aemeasurable)
    (fun i => by have := (dΛ i).2.1; rwa [Measure.map_map hab s0] at this) cc
  have hM : ∀ {A : Pt Ω × Pt Ω' → Prop}, (∀ i, ∀ᵐ q ∂Λ i, A q) → ∀ᵐ q ∂M, A q := fun h => m2.ae_le (Measure.ae_sum_iff.2 h)
  have l1 : M.map Prod.fst ≪ ptLaw x := by
    refine (m2.map measurable_fst).trans ?_
    rw [Measure.map_sum measurable_fst.aemeasurable]
    exact Measure.absolutelyContinuous_sum_left fun i => (dΛ i).1.left
  have l2 : M.map Prod.snd ≪ ptLaw y := by
    refine (m2.map measurable_snd).trans ?_
    rw [Measure.map_sum measurable_snd.aemeasurable]
    exact Measure.absolutelyContinuous_sum_left fun i => (dΛ i).1.right
  have k1 : ∀ᵐ q ∂M, inputAt hi hx.1 q.1.1 = ptInput x q.1 :=
    ae_of_ae_map measurable_fst.aemeasurable (l1.ae_le (ae_of_ae_map measurable_fst.aemeasurable ((fst_ac x).ae_le (inputAt_ae hi hx.1))))
  have k2 : ∀ᵐ q ∂M, inputAt hi hy.1 q.2.1 = ptInput y q.2 :=
    ae_of_ae_map measurable_snd.aemeasurable (l2.ae_le (ae_of_ae_map measurable_fst.aemeasurable ((fst_ac y).ae_le (inputAt_ae hi hy.1))))
  have hp : IsProbabilityMeasure M := by
    have : IsProbabilityMeasure (M.map (Prod.map a b ∘ samples)) := by rw [m1]; infer_instance
    exact (Measure.isProbabilityMeasure_map_iff (hab.comp s0).aemeasurable).1 this
  refine ⟨M,⟨hp,?_,l1,l2⟩,fun hh => ?_,hM fun i => (dΛ i).2.2⟩
  · rw [← m1]
    refine Measure.map_congr ?_
    filter_upwards [k1,k2] with q e1 e2
    change (readFields (ptInput x q.1),readFields (ptInput y q.2)) = (readFields (inputAt hi hx.1 q.1.1),readFields (inputAt hi hy.1 q.2.1))
    rw [e1, e2]
  · have c1 := covers_first ha (P := P) (by rw [ea]; exact hh) (by rw [ea]; exact p1) cΛ
    have hf : Measurable fun q : Pt Ω × Pt Ω' => q.1.1 := measurable_fst.fst
    have c2 : surfaceLaw .marks x ≪ M.map fun q => q.1.1 := by
      refine c1.trans ?_
      have e2 : (Measure.sum fun i => ((Λ i).map samples).map Prod.fst) = (Measure.sum Λ).map fun q => q.1.1 := by
        rw [Measure.map_sum hf.aemeasurable]
        congr 1; funext i
        rw [Measure.map_map measurable_fst s0]; rfl
      rw [e2]
      exact m3.map hf
    have c3 := c2.map (inputAt_measurable hi hx.1)
    rw [inputAt_law, Measure.map_map (inputAt_measurable hi hx.1) hf] at c3
    have e3 : M.map (inputAt hi hx.1 ∘ fun q => q.1.1) = M.map fun q => ptInput x q.1 := Measure.map_congr (k1.mono fun q hq => hq)
    rwa [e3] at c3

end Pair

/-- `TwinWeyl` from the pieces of `P1622Plan` with the repaired twins. -/
theorem weyl_of_one (hi : FieldInputMeasurable) (HC : P1860.CutInputs) (g1 : P1622.Gap1) (g2 : P1622.Gap2) (g3 : P1622.Gap3) (g4 : P1622.Gap4)
    (g5 : P2067.ChartsNormal) (g6 : OneTwins) (g7 : P1622.Gap7) (g8 : P1622.Gap8) : CriticalFK.P1622.TwinWeyl := by
  intro κ κ' Ω Ω' _ _ _ _ x y T T' F F' L N t hx hy ex ey hv ht hr K U hK hKU P hP p1 p2 hae
  obtain ⟨M,l1,c1,f1⟩ := one_side hi HC g1 g2 g3 g4 g5 g6 g7 g8 hx hy ex ey hv ht hr hK hKU P p1 p2 hae
  have hr' : Tendsto (fun j => x.primary.scale j / y.primary.scale j) atTop (𝓝 t⁻¹) := (hr.inv₀ ht.ne').congr fun j => inv_div _ _
  have hv' : ∃ V : ViewReaders, V.IsBorel ∧ V.Reads y N ∧ V.Reads x L := by obtain ⟨V,v1,v2,v3⟩ := hv; exact ⟨V,v1,v3,v2⟩
  have hQ : IsProbabilityMeasure (P.map Prod.swap) := (Measure.isProbabilityMeasure_map_iff measurable_swap.aemeasurable).2 inferInstance
  have q1 : (P.map Prod.swap).map Prod.fst = P.map Prod.snd := Measure.map_map measurable_fst measurable_swap
  have q2 : (P.map Prod.swap).map Prod.snd = P.map Prod.fst := Measure.map_map measurable_snd measurable_swap
  have hae' : ∀ᵐ p ∂P.map Prod.swap, FieldsLinked t⁻¹ U p :=
    (MeasurableEquiv.prodComm.measurableEmbedding.ae_map_iff (μ := P)).2 (hae.mono fun p hp => weyl_symm hp)
  obtain ⟨M',l2,c2,f2⟩ := one_side hi HC g1 g2 g3 g4 g5 g6 g7 g8 hy hx ey ex hv' (inv_pos.2 ht) hr' hK hKU (P.map Prod.swap) (by rw [q1]; exact p2) (by rw [q2]; exact p1) hae'
  have l2' := lift_swap hi hx.1 hy.1 l2
  have f2' : ∀ᵐ q ∂M'.map Prod.swap, Fits x y L N K U q :=
    (MeasurableEquiv.prodComm.measurableEmbedding.ae_map_iff (μ := M')).2 (f2.mono fun q hq => fits_swap hq)
  have two : (2⁻¹ : ℝ≥0∞) ≠ 0 := by simp
  have b1 : M ≪ (2⁻¹ : ℝ≥0∞) • M + (2⁻¹ : ℝ≥0∞) • M'.map Prod.swap := (Measure.absolutelyContinuous_smul two).trans (Measure.le_add_right le_rfl).absolutelyContinuous
  have b2 : M'.map Prod.swap ≪ (2⁻¹ : ℝ≥0∞) • M + (2⁻¹ : ℝ≥0∞) • M'.map Prod.swap := (Measure.absolutelyContinuous_smul two).trans (Measure.le_add_left le_rfl).absolutelyContinuous
  have l3 := lift_mean hi hx.1 hy.1 l1 l2'
  have am := (inputs_facts hi hx.1 hy.1 l3).1
  refine ⟨_,l3,fun h => (c1 h).trans (map_ac b1 am.fst),fun h => ?_,ae_add_measure_iff.2 ⟨Measure.ae_smul_measure f1 _,Measure.ae_smul_measure f2' _⟩⟩
  have c3 := c2 (by rw [q1]; exact h)
  have am' := am.snd.mono_ac b2
  have e : (M'.map Prod.swap).map (fun q => ptInput y q.2) = M'.map fun q => ptInput y q.1 := AEMeasurable.map_map_of_aemeasurable am' measurable_swap.aemeasurable
  rw [← e] at c3
  exact c3.trans (map_ac b2 am.snd)

/-- **`TwinWeyl` from the pieces of `P1998Plan`** with the repaired twins in place of `P1998.Gap8`. -/
theorem weyl_of_rooted (hi : FieldInputMeasurable) (HC : P1860.CutInputs) (g4 : P1998.Gap4) (g5 : P1998.Gap5) (g6 : P1998.Gap6) (g7 : P1998.Gap7) (h5 : P2067.ChartsNormal) (g8 : RootedTwins) (g9 : P1998.Gap9)
    (g10 : P1998.Gap10) : P1622.TwinWeyl :=
  weyl_of_one hi HC (gap1_of g4) (fun m => from_one (g5 m)) (from_one g6) (from_one g7) h5 (one_of_rooted g8) (gap7_of g9) (gap8_of g10)

end CriticalFK.P1995
