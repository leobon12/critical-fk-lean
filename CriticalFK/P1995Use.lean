import CriticalFK.P1995Rel
import CriticalFK.P1998Balls
import CriticalFK.P2067Normal

/-! P1995: the repaired twins serve `P1622.TwinBalls` as the old text did (`balls_of_rooted`). The proofs are those of `P1998Moves`, `P1998Balls` (author: P1998); new is only `joint_shown`, from which
`link_family` gets the root point of the link, and `joint_nice`: the two explorations are nice, from `P1860.CutInputs`. The charts are normal by `P2067.ChartsNormal`. -/
noncomputable section
open Set MeasureTheory ProbabilityTheory Filter Topology IGBlueprint
open scoped ENNReal NNReal Classical
namespace CriticalFK.P1995
open I01 P701 P1621 P1622 P598 P1998

/-- Almost every sample of input and exploration: the input shows the exploration. -/
theorem joint_shown (hi : FieldInputMeasurable) {κ : SurfaceKind} {Ω : Type} [MeasurableSpace Ω] {x : RawSurfaceData Ω} (hx : IsSurface κ x) {q : Kernel SurfaceInput K13.Data}
    (hq : K13.IsExploration q (inputLaw x)) : ∀ᵐ r ∂K13.jointInput x q, K13.Realizes r.1.1 r.2 := by
  have iq := hq.markov
  obtain ⟨p1,p2,p3,-⟩ := hi κ Ω x hx .marks (by decide)
  have ip : IsProbabilityMeasure (fieldInputLaw .marks x) := (Measure.isProbabilityMeasure_map_iff p3).2 p1
  have e0 : (fieldInputLaw .marks x).map Prod.fst = inputLaw x := by
    have hs := (P589.SurfaceInputMeasurable_of κ Ω x hx).2
    unfold fieldInputLaw I01.inputLaw
    rw [AEMeasurable.map_map_of_aemeasurable measurable_fst.aemeasurable p3]
    conv_rhs => rw [← p2]
    rw [AEMeasurable.map_map_of_aemeasurable (by rw [p2]; exact hs) measurable_fst.aemeasurable]
    rfl
  have e := P599.map_compProd_pull (fieldInputLaw .marks x) (q.comap Prod.fst measurable_fst) q measurable_fst.aemeasurable (ae_of_all _ fun u => rfl)
  have h : ∀ᵐ r ∂(inputLaw x ⊗ₘ q), K13.Realizes r.1 r.2 := hq.shown
  rw [← e0, ← e] at h
  exact ae_of_ae_map (f := fun s : Explored => (s.1.1,s.2)) (p := fun r => K13.Realizes r.1 r.2) (by fun_prop) h

/-- Almost every drawn exploration is nice (as `P1995.joint_shown`). -/
theorem joint_nice (H : P1860.CutInputs) (hi : FieldInputMeasurable) {κ : SurfaceKind} {Ω : Type} [MeasurableSpace Ω] {x : RawSurfaceData Ω} (hx : IsSurface κ x)
    {q : Kernel SurfaceInput K13.Data} (hq : K13.IsExploration q (inputLaw x)) : ∀ᵐ r ∂K13.jointInput x q, ∀ n, K13.Met r.2.1 n → P1860.NiceFan r.2.1 n := by
  have iq := hq.markov
  obtain ⟨p1,p2,p3,-⟩ := hi κ Ω x hx .marks (by decide)
  have ip : IsProbabilityMeasure (fieldInputLaw .marks x) := (Measure.isProbabilityMeasure_map_iff p3).2 p1
  have e0 : (fieldInputLaw .marks x).map Prod.fst = inputLaw x := by
    have hs := (P589.SurfaceInputMeasurable_of κ Ω x hx).2
    unfold fieldInputLaw I01.inputLaw
    rw [AEMeasurable.map_map_of_aemeasurable measurable_fst.aemeasurable p3]
    conv_rhs => rw [← p2]
    rw [AEMeasurable.map_map_of_aemeasurable (by rw [p2]; exact hs) measurable_fst.aemeasurable]
    rfl
  have i1 : IsProbabilityMeasure (inputLaw x) := by rw [← e0]; exact (Measure.isProbabilityMeasure_map_iff measurable_fst.aemeasurable).2 inferInstance
  have e := P599.map_compProd_pull (fieldInputLaw .marks x) (q.comap Prod.fst measurable_fst) q measurable_fst.aemeasurable (ae_of_all _ fun u => rfl)
  have h := P1860.nice_ae H hq
  rw [← e0, ← e] at h
  exact ae_of_ae_map (f := fun s : Explored => (s.1.1,s.2)) (p := fun r => ∀ n, K13.Met r.2.1 n → P1860.NiceFan r.2.1 n) (by fun_prop) h

section Pair
variable {κ κ' : SurfaceKind} {Ω Ω' : Type} [MeasurableSpace Ω] [MeasurableSpace Ω'] [StandardBorelSpace Ω] [StandardBorelSpace Ω']
  {x : RawSurfaceData Ω} {y : RawSurfaceData Ω'} {T T' : CostUnits} {F F' : LocalReaders} {L : BlockLimits Ω} {N : BlockLimits Ω'} {t : ℝ}

/-- Couplings of inputs with linked trees, which reach almost every input of x. -/
theorem link_family (hi : FieldInputMeasurable) (HC : P1860.CutInputs) (g1 : SharedMoves) (g2 : ∀ m : ℕ, FromMoved fun _ _ => Skeleton m) (g3 : FromMoved fun t W => RoutesAgree t (points W))
    (g4 : FromMoved fun t W => EndsAgree t (points W)) (hx : IsSurfaceBlocks κ x T F L) (hy : IsSurfaceBlocks κ' y T' F' N)
    (ex : K13.HasExploration (inputLaw x)) (ey : K13.HasExploration (inputLaw y)) (hv : ∃ V : ViewReaders, V.IsBorel ∧ V.Reads x L ∧ V.Reads y N)
    (ht : 0 < t) (hr : Tendsto (fun j => y.primary.scale j / x.primary.scale j) atTop (𝓝 t)) {z a : ℂ} {S : Finset ℂ} (ha : a ≠ 0) {U O V W : Window} (hO : Inside O U) (hV : Inside V O) (hW : Inside W V)
    {ρ : ℕ → ℝ} {P : ℕ → Measure (Fields × Fields)} [∀ j, IsProbabilityMeasure (P j)] (hP : Shrinking x y t z a U S ρ P) (full : ∀ j, fieldsLaw x ≪ (P j).map Prod.fst) (m : ℕ) :
    ∃ Δ : ℕ × ℕ → Measure (FieldInput × FieldInput), (∀ p, Couples (fieldInputLaw .marks x) (fieldInputLaw .marks y) (Δ p) ∧ (Δ p).map (Prod.map readFields readFields) ≪ P p.1 ∧
      ∀ᵐ v ∂Δ p, RootedLink t z a U W S (ρ p.1) m v.1 v.2) ∧ fieldInputLaw .marks x ≪ Measure.sum fun p => (Δ p).map Prod.fst := by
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
  obtain ⟨B2,S2,b2,c2,s2,r2⟩ := g2 m κ κ' Ω Ω' x y T T' F F' L N t hx hy ex ey hv ht hr q q' hq hq' z a S ha U O V W hO hV hW
  obtain ⟨B3,S3,b3,c3,s3,r3⟩ := g3 κ κ' Ω Ω' x y T T' F F' L N t hx hy ex ey hv ht hr q q' hq hq' z a S ha U O V W hO hV hW
  obtain ⟨B4,S4,b4,c4,s4,r4⟩ := g4 κ κ' Ω Ω' x y T T' F F' L N t hx hy ex ey hv ht hr q q' hq hq' z a S ha U O V W hO hV hW
  choose B Γ hB cB hΓ using g1 κ κ' Ω Ω' x y T T' F F' L N t hx hy ex ey hv ht hr q q' hq hq' z a S ha U O V hO hV ρ P hP
  let C : ℕ → Set Explored := fun n => upTo B2 n ∩ upTo B3 n ∩ upTo B4 n
  have hC : ∀ n, MeasurableSet (C n) := fun n => ((upTo_measurable b2 n).inter (upTo_measurable b3 n)).inter (upTo_measurable b4 n)
  have cC : ∀ᵐ r ∂K13.jointInput x q, ∃ n, r ∈ C n := by
    filter_upwards [c2,c3,c4] with r ⟨n2,h2⟩ ⟨n3,h3⟩ ⟨n4,h4⟩
    exact ⟨n2 + n3 + n4,⟨mem_iUnion₂.2 ⟨n2,by omega,h2⟩,mem_iUnion₂.2 ⟨n3,by omega,h3⟩⟩,mem_iUnion₂.2 ⟨n4,by omega,h4⟩⟩
  let Γ' : ℕ × ℕ → Measure (Explored × Explored) := fun p => (Γ p.2 p.1).restrict (Prod.fst ⁻¹' C p.2)
  have hΓ' : ∀ p, Couples (K13.jointInput x q) (K13.jointInput y q') (Γ' p) := fun p => (hΓ p.2 p.1).1.restrict _
  have hF : Measurable (fieldsAt) := readFields_measurable.comp measurable_fst
  have link : ∀ p, ∀ᵐ r ∂Γ' p, RootedLink t z a U W S (ρ p.1) m r.1.1 r.2.1 := fun p => by
    have a1 : ∀ᵐ r ∂Γ p.2 p.1, MovedFields t z a U S (ρ p.1) (fieldsAt r.1,fieldsAt r.2) :=
      ae_of_ae_map (hF.prodMap hF).aemeasurable ((hΓ p.2 p.1).2.1.ae_le (hP.moved p.1))
    have a2 := ae_restrict_mem (μ := Γ p.2 p.1) (measurable_fst (β := Explored) (hC p.2))
    filter_upwards [ae_restrict_of_ae a1,ae_restrict_of_ae (hΓ p.2 p.1).2.2.1,a2,(hΓ' p).snd_ae s2,(hΓ' p).snd_ae s3,(hΓ' p).snd_ae s4,(hΓ' p).fst_ae w1,(hΓ' p).snd_ae w2] with r h1 h2 h3 h5 h6 h7 h8 h9
    obtain ⟨⟨m2,m3⟩,m4⟩ := h3
    obtain ⟨j2,l2,m2⟩ := mem_iUnion₂.1 m2
    obtain ⟨j3,l3,m3⟩ := mem_iUnion₂.1 m3
    obtain ⟨j4,l4,m4⟩ := mem_iUnion₂.1 m4
    have mono : ∀ {j}, j ≤ p.2 → MovedEnds z a V O j r.1.2 r.2.2 := fun hj => ⟨h2.field,h2.root,h2.spot,fun k hk k' hm hp =>
      ⟨(h2.first k (hk.trans_le hj) k' hm hp).1,fun i hi => (h2.first k (hk.trans_le hj) k' hm hp).2 i (hi.trans_le hj)⟩,h2.inner,h2.crossing⟩
    have pj := hP.positive p.1
    have aw := hP.away p.1
    exact ⟨⟨h1,r2 _ pj aw j2 _ m2 _ h5 h1 (mono l2),r3 _ pj aw j3 _ m3 _ h6 h1 (mono l3),r4 _ pj aw j4 _ m4 _ h7 h1 (mono l4)⟩,_,_,h8.1,h9.1,h8.2,h9.2,h2.spot⟩
  have reach : K13.jointInput x q ≪ Measure.sum fun p => (Γ' p).map Prod.fst := by
    refine Measure.AbsolutelyContinuous.mk fun A hA h0 => ?_
    rw [Measure.sum_apply_eq_zero' hA] at h0
    have ef : (K13.jointInput x q).map fieldsAt = fieldsLaw x := by
      change (K13.jointInput x q).map (readFields ∘ Prod.fst) = _
      rw [← Measure.map_map readFields_measurable measurable_fst, e1]; rfl
    have h1 : ∀ p : ℕ × ℕ, ∀ᵐ r ∂K13.jointInput x q, r ∈ B p.2 p.1 → r ∉ A ∩ C p.2 := fun p => by
      refine (hΓ p.2 p.1).2.2.2.first hF (by rw [ef]; exact full p.1) (by rw [ef]; exact hP.left p.1) (hA.inter (hC p.2)) ?_
      have h2 := h0 p
      rw [Measure.map_apply measurable_fst hA] at h2
      have h3 := (ae_restrict_iff' (measurable_fst (β := Explored) (hC p.2))).1 (measure_eq_zero_iff_ae_notMem.1 h2)
      exact h3.mono fun r hr hm => hr hm.2 hm.1
    refine measure_eq_zero_iff_ae_notMem.2 ?_
    filter_upwards [ae_all_iff.2 h1,cC,ae_all_iff.2 cB] with r hr ⟨n,hn⟩ hb hA'
    obtain ⟨j,hj⟩ := hb n
    exact hr (j,n) hj ⟨hA',hn⟩
  refine ⟨fun p => (Γ' p).map (Prod.map Prod.fst Prod.fst),fun p => ⟨?_,?_,?_⟩,?_⟩
  · rw [← e1, ← e2]; exact (hΓ' p).map measurable_fst measurable_fst
  · rw [Measure.map_map (readFields_measurable.prodMap readFields_measurable) (measurable_fst.prodMap measurable_fst)]
    exact (Measure.restrict_le_self.absolutelyContinuous.map (hF.prodMap hF)).trans (hΓ p.2 p.1).2.1
  · have := (hΓ' p).finite
    exact P192.ae_map_push (P := fun v : FieldInput × FieldInput => RootedLink t z a U W S (ρ p.1) m v.1 v.2) (measurable_fst.prodMap measurable_fst) (link p)
  · rw [← e1]
    refine (reach.map measurable_fst).trans ?_
    rw [Measure.map_sum measurable_fst.aemeasurable]
    refine Measure.absolutelyContinuous_of_le (Measure.le_iff.2 fun A hA => le_of_eq ?_)
    rw [Measure.sum_apply _ hA, Measure.sum_apply _ hA]
    refine tsum_congr fun p => ?_
    rw [Measure.map_map measurable_fst measurable_fst, Measure.map_map measurable_fst (measurable_fst.prodMap measurable_fst)]
    rfl

/-- Couplings of samples with linked trees become couplings of points with twin charts. -/
theorem chart_reach (hi : FieldInputMeasurable) (g5 : P2067.ChartsNormal) (g6 : RootedTwins) (g7 : MovedPlaces) (g8 : MovedNames) (hx : IsSurfaceBlocks κ x T F L) (hy : IsSurfaceBlocks κ' y T' F' N)
    (ex : K13.HasExploration (inputLaw x)) (ey : K13.HasExploration (inputLaw y)) (hv : ∃ V : ViewReaders, V.IsBorel ∧ V.Reads x L ∧ V.Reads y N)
    (ht : 0 < t) (hr : Tendsto (fun j => y.primary.scale j / x.primary.scale j) atTop (𝓝 t)) {z a : ℂ} {S : Finset ℂ} (ha : a ≠ 0) {U W : Window} (hW : Inside W U) {K : Set ℂ} (hK : IsCompact K)
    (hKW : K ⊆ points W) {ι : Type} [Countable ι] {ρ : ι → ℝ} (hρ : ∀ i, 0 < ρ i) (away : ∀ i, ∀ s ∈ S, Disjoint (Metric.closedBall s (ρ i)) (U : Set ℂ))
    {Γ : ℕ → ι → Measure ((Ω × S10.WallSample) × (Ω' × S10.WallSample))}
    (hΓ : ∀ m i, Couples (surfaceLaw .marks x) (surfaceLaw .marks y) (Γ m i) ∧ ∀ᵐ r ∂Γ m i, RootedLink t z a U W S (ρ i) m (fieldInput x r.1) (fieldInput y r.2))
    (hc : ∀ m, surfaceLaw .marks x ≪ Measure.sum fun i => (Γ m i).map Prod.fst) :
    ∃ Λ : (ℕ × LocalChartType) × ι → Measure (Pt Ω × Pt Ω'), (∀ i, Couples (ptLaw x) (ptLaw y) (Λ i) ∧ (Λ i).map samples ≪ Γ i.1.1 i.2 ∧ ∀ᵐ q ∂Λ i, Matched x y L N z a K U q) ∧
      surfaceLaw .marks x ≪ Measure.sum fun i => (Λ i).map fun q => q.1.1 := by
  obtain ⟨D,hD,cD⟩ := g5 κ Ω x T F L hx _ (seen z a W) (hK.image (f := fun w : ℂ => z + a * w) (by fun_prop)) (image_seen ha hKW) (seen_compact ha hW.1)
  choose E hE cE hΛ using fun e => g6.occurring κ κ' Ω Ω' x y T T' F F' L N t hx hy ex ey hv ht hr z a S ha U W hW K hK hKW e (D e) (hD e).1 (hD e).2.1 (hD e).2.2
  choose Λ c1 c2 c3 c4 using fun e m i => hΛ e (ρ i) (hρ i) (away i) m (Γ m i) (hΓ m i).1 (hΓ m i).2
  let B : ℕ × LocalChartType → Set (Ω × S10.WallSample) := fun k => {s | mosaicMarkLaw {u | (s.1,u) ∈ E k.2 k.1} ≠ 0}
  have hB : ∀ k, MeasurableSet (B k) := fun k => by
    have := P599.Cut.markLaw_sfinite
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
  have s0 : Measurable (samples (Ω := Ω) (Ω' := Ω')) := samples_measurable
  refine ⟨fun i => Λ i.1.2 i.1.1 i.2,fun i => ⟨c1 _ _ _,c2 _ _ _,?_⟩,?_⟩
  · obtain ⟨⟨m,e⟩,i⟩ := i
    have hl : ∀ᵐ q ∂Λ e m i, RootedLink t z a U W S (ρ i) m (ptInput x q.1) (ptInput y q.2) :=
      ae_of_ae_map s0.aemeasurable ((c2 e m i).ae_le (hΓ m i).2)
    filter_upwards [c4 e m i,g7 κ κ' Ω Ω' x y T T' F F' L N t hx hy ex ey hv ht hr z a S (ρ i) ha (hρ i) U W (away i) hW K hK hKW m _ (c1 e m i) (hl.mono fun _ h => h.link),
      g8 κ κ' Ω Ω' x y T T' F F' L N t hx hy ex ey hv ht hr z a S (ρ i) ha (hρ i) U W (away i) hW K hK hKW m _ (c1 e m i) (hl.mono fun _ h => h.link)] with q ⟨e',hN,h⟩ h7 h8
    exact matched_of hW hN h (h7 e e' h) (h8 e e' h)
  · refine Measure.AbsolutelyContinuous.mk fun A hA h0 => ?_
    rw [Measure.sum_apply_eq_zero' hA] at h0
    have h1 : ∀ k : ℕ × LocalChartType, ∀ᵐ s ∂surfaceLaw .marks x, s ∉ A ∩ B k := fun k => by
      refine measure_eq_zero_iff_ae_notMem.1 (hc k.1 ?_)
      rw [Measure.sum_apply_eq_zero' (hA.inter (hB k))]
      intro i
      have h2 := h0 (k,i)
      have e : (Λ k.2 k.1 i).map (fun q => q.1.1) = ((Λ k.2 k.1 i).map samples).map Prod.fst := by rw [Measure.map_map measurable_fst s0]; rfl
      simp only at h2
      rw [e, Measure.map_apply measurable_fst hA] at h2
      have h3 := c3 k.2 k.1 i h2
      change (Γ k.1 i).restrict (Prod.fst ⁻¹' B k) (Prod.fst ⁻¹' A) = 0 at h3
      rw [Measure.restrict_apply (measurable_fst hA)] at h3
      rw [Measure.map_apply measurable_fst (hA.inter (hB k))]; exact h3
    refine measure_eq_zero_iff_ae_notMem.2 ?_
    filter_upwards [ae_all_iff.2 h1,cB] with s hs ⟨k,hk⟩ hA' using hs k ⟨hA',hk⟩

end Pair

/-- **`P1622.TwinBalls`** from the general pieces, with the repaired twins in place of `P1998.MovedTwins`. -/
theorem balls_of_rooted (hi : FieldInputMeasurable) (HC : P1860.CutInputs) (g1 : SharedMoves) (g2 : ∀ m : ℕ, FromMoved fun _ _ => Skeleton m) (g3 : FromMoved fun t W => RoutesAgree t (points W))
    (g4 : FromMoved fun t W => EndsAgree t (points W)) (g5 : P2067.ChartsNormal) (g6 : RootedTwins) (g7 : MovedPlaces) (g8 : MovedNames) : TwinBalls := by
  intro Ω Ω' _ _ _ _ x y T T' F F' L N t hx hy ex ey hv ht hr z a K U ha hK hKU S ρ hρ hρ0 hS P hP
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
  have hp := fun j => (hP j).1
  have sh : Shrinking x y t z a U S ρ P := ⟨hρ,hρ0,hS,fun j => (hP j).2.1,fun j => (hP j).2.2.2.1,fun j => (hP j).2.2.2.2.mono fun p hp => moved_of_ball hp⟩
  choose Δ dΔ cΔ using link_family hi HC g1 g2 g3 g4 hx hy ex ey hv ht hr ha hO hV hW sh fun j => (hP j).2.2.1
  choose Γ dΓ cΓ using fun m => sample_reach hi hx.1 hy.1 (P := fun p : ℕ × ℕ => P p.1) (R := fun p => RootedLink t z a U W S (ρ p.1) m) (dΔ m) (cΔ m)
  obtain ⟨Λ,dΛ,cΛ⟩ := chart_reach hi g5 g6 g7 g8 hx hy ex ey hv ht hr ha hWU hK h7 (ρ := fun p : ℕ × ℕ => ρ p.1) (fun p => hρ _) (fun p => hS _)
    (fun m p => ⟨(dΓ m p).1,(dΓ m p).2.2⟩) cΓ
  have fin := fun i => (dΛ i).1.finite
  -- each measure which is not 0 is made a probability measure
  have a1 := fun i => toFinite_absolutelyContinuous (Λ i)
  have a2 := fun i => absolutelyContinuous_toFinite (Λ i)
  have hf : Measurable fun q : Pt Ω × Pt Ω' => q.1.1 := measurable_fst.fst
  have s0 : Measurable (samples (Ω := Ω) (Ω' := Ω')) := samples_measurable
  have i3 := (hi _ _ x hx.1 .marks (by decide)).1
  have m1 := inputAt_measurable hi hx.1
  have m2 := inputAt_measurable hi hy.1
  have k1 : ∀ i, ∀ᵐ q ∂Λ i, inputAt hi hx.1 q.1.1 = ptInput x q.1 := fun i =>
    ae_of_ae_map measurable_fst.aemeasurable ((dΛ i).1.left.ae_le (ae_of_ae_map measurable_fst.aemeasurable ((fst_ac x).ae_le (inputAt_ae hi hx.1))))
  have k2 : ∀ i, ∀ᵐ q ∂Λ i, inputAt hi hy.1 q.2.1 = ptInput y q.2 := fun i =>
    ae_of_ae_map measurable_snd.aemeasurable ((dΛ i).1.right.ae_le (ae_of_ae_map measurable_fst.aemeasurable ((fst_ac y).ae_le (inputAt_ae hi hy.1))))
  refine ⟨{i // Λ i ≠ 0},inferInstance,fun i => i.1.2.1,fun i => (Λ i.1).toFinite,fun i => ⟨?_,⟨inferInstance,((a1 _).map measurable_fst).trans (dΛ _).1.left,
    ((a1 _).map measurable_snd).trans (dΛ _).1.right⟩,?_,(a1 _).ae_le (dΛ _).2.2⟩,?_⟩
  · have : NeZero (Λ i.1) := ⟨i.2⟩
    infer_instance
  · have hm := (readFields_measurable.comp m1).prodMap (readFields_measurable.comp m2)
    have e : (Λ i.1).toFinite.map (fun q => (ptFields x q.1,ptFields y q.2)) =
        ((Λ i.1).toFinite.map samples).map (Prod.map (readFields ∘ inputAt hi hx.1) (readFields ∘ inputAt hi hy.1)) := by
      rw [Measure.map_map hm s0]
      refine Measure.map_congr ?_
      filter_upwards [(a1 _).ae_le (k1 i.1),(a1 _).ae_le (k2 i.1)] with q e1 e2
      change (readFields (ptInput x q.1),readFields (ptInput y q.2)) = (readFields (inputAt hi hx.1 q.1.1),readFields (inputAt hi hy.1 q.2.1))
      rw [e1, e2]
    rw [e]
    exact ((((a1 _).map s0).trans (dΛ i.1).2.1).map hm).trans (dΓ i.1.1.1 i.1.2).2.1
  · rw [← inputAt_law hi hx.1]
    refine (cΛ.map m1).trans (Measure.AbsolutelyContinuous.mk fun A hA h0 => ?_)
    rw [Measure.sum_apply_eq_zero' hA] at h0
    rw [Measure.map_apply m1 hA, Measure.sum_apply_eq_zero' (m1 hA)]
    intro i
    by_cases hz : Λ i = 0
    · simp only [hz, Measure.map_zero]; rfl
    · have h1 := h0 ⟨i,hz⟩
      have e : (Λ i).toFinite.map (fun q => ptInput x q.1) = (Λ i).toFinite.map (inputAt hi hx.1 ∘ fun q => q.1.1) :=
        Measure.map_congr ((a1 i).ae_le ((k1 i).mono fun q hq => hq.symm))
      simp only at h1
      rw [e, Measure.map_apply (m1.comp hf) hA] at h1
      rw [Measure.map_apply hf (m1 hA)]
      exact a2 i h1

end CriticalFK.P1995
