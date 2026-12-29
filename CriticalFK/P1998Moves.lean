import CriticalFK.P1998Rel
import CriticalFK.P1622Plan

/-! P1998: from the general pieces to `P1622.TwinBalls`. Unlike `TwinWeyl` only the inputs of x have to be reached, not the partners of their fields; so "reached" is just absolute continuity against
the sum of the family (`reach_lift` for finer samples, from `P1622.covers_lift` over a one-point space of fields). -/
noncomputable section
open Set MeasureTheory ProbabilityTheory Filter Topology IGBlueprint
open scoped ENNReal NNReal Classical
namespace CriticalFK.P1998
open I01 P701 P1621 P1622 P598

/-- A change on balls is a change with a constant function. -/
theorem moved_of_ball {S : Finset ℂ} {ρ : ℝ} {z a : ℂ} {t : ℝ} {U : Window} {p : Fields × Fields} (h : BallChange S ρ z a t p.1 p.2) : MovedFields t z a U S ρ p := by
  refine ⟨h.1,fun _ => -Real.log t,⟨contDiff_const,⟨-Real.log t,?_⟩,fun _ _ => rfl⟩,fun W hW => ?_⟩
  · have : (fun _ : ℂ => -Real.log t - -Real.log t) = 0 := by funext; simp
    rw [this]; exact HasCompactSupport.zero
  · rw [h.2 W hW]
    congr 1
    ext φ
    let H := MoT.S03F1.comp ⊤ (fun w => z + a * w) p.1.1
    change H φ + regular ⊤ (fun _ => 2 * Real.log ‖a‖ + -Real.log t) φ = H φ + regular ⊤ (fun _ => 2 * Real.log ‖a‖ + 0) φ + regular ⊤ (fun _ => -Real.log t) φ
    have e : ∀ c : ℝ, regular ⊤ (fun _ : ℂ => c) φ = c * ∫ w, φ w := fun c => by
      rw [Lib.N25_2.regular_apply (locallyIntegrable_const c |>.locallyIntegrableOn _), ← integral_const_mul]
    rw [e, e, e]; ring

theorem reach_lift {X Y X' Y' : Type} [MeasurableSpace X] [MeasurableSpace Y] [MeasurableSpace X'] [MeasurableSpace Y'] [StandardBorelSpace X] [Nonempty X] [StandardBorelSpace Y] [Nonempty Y]
    [MeasurableEq Y'] {ι : Type} {μ : Measure X} {ν : Measure Y} [IsFiniteMeasure μ] [NeZero μ] [IsFiniteMeasure ν] {T : X → X'} {S : Y → Y'} (hT : Measurable T) (hS : Measurable S)
    {Γ : ι → Measure (X' × Y')} [∀ i, IsFiniteMeasure (Γ i)] (h2 : ∀ i, (Γ i).map Prod.snd ≪ ν.map S) (h : μ.map T ≪ Measure.sum fun i => (Γ i).map Prod.fst) :
    μ ≪ Measure.sum fun i => (lift μ ν T S (Γ i)).map Prod.fst := by
  let P : Measure (Unit × Unit) := Measure.dirac ((),())
  have cov : Covers P (μ.map T) (fun _ => ()) (fun _ => ()) Γ := by
    intro N hN hn
    have hs : MeasurableSet {x : X' | (x,()) ∈ N} := (measurable_id.prodMk measurable_const) hN
    have h0 : (μ.map T) {x : X' | (x,()) ∈ N} = 0 := h (by
      rw [Measure.sum_apply_eq_zero' hs]
      intro i
      rw [Measure.map_apply measurable_fst hs]
      exact measure_eq_zero_iff_ae_notMem.2 (hn i))
    filter_upwards [measure_eq_zero_iff_ae_notMem.1 h0] with x hx _
    have : {f : Unit | (x,f) ∈ N} = ∅ := eq_empty_of_forall_notMem fun f hf => hx hf
    rw [this, measure_empty]
  have c2 := covers_lift hT hS (measurable_const (a := ())) (measurable_const (a := ())) h2 cov
  have hm : ∀ m : Measure Unit, m ≠ 0 → ∀ m' : Measure Unit, m' ≪ m := fun m hm m' => Measure.AbsolutelyContinuous.mk fun A _ hA => by
    rcases A.eq_empty_or_nonempty with rfl | ⟨u,hu⟩
    · simp
    · have : A = univ := eq_univ_of_forall fun v => hu
      rw [this, Measure.measure_univ_eq_zero] at hA; exact absurd hA hm
  have e : P.fst = Measure.dirac () := by change P.map Prod.fst = _; exact Measure.map_dirac _
  refine covers_first (P := P) (φ := fun _ : X => ()) measurable_const ?_ ?_ c2
  · exact hm _ (by rw [e]; exact Measure.dirac_ne_zero) _
  · exact hm _ (by rw [Ne, Measure.map_eq_zero_iff measurable_const.aemeasurable]; exact NeZero.ne μ) _

/-- Almost every sample of x in B is reached. -/
theorem Reaches.first {F X Y : Type} [MeasurableSpace F] [StandardBorelSpace F] [Nonempty F] [MeasurableSpace X] [MeasurableSpace Y] {P : Measure (F × F)} [IsProbabilityMeasure P]
    {μ : Measure X} [IsFiniteMeasure μ] {φ : X → F} {ψ : Y → F} {B : Set X} {Γ : Measure (X × Y)} (h : Reaches P μ φ ψ B Γ) (hφ : Measurable φ) (h1 : μ.map φ ≪ P.fst) (h2 : P.fst ≪ μ.map φ)
    {A : Set X} (hA : MeasurableSet A) (h0 : ∀ᵐ r ∂Γ, r.1 ∉ A) : ∀ᵐ x ∂μ, x ∈ B → x ∉ A := by
  have h3 : ∀ᵐ f ∂μ.map φ, P.fst.rnDeriv (μ.map φ) f ≠ 0 := h1.ae_le ((Measure.rnDeriv_pos h2).mono fun f hf => hf.ne')
  filter_upwards [h (Prod.fst ⁻¹' A) (measurable_fst hA) h0,ae_of_ae_map hφ.aemeasurable h3] with x a b hB hx
  have h4 := a hB b
  have e : {f : F | (x,f) ∈ (Prod.fst ⁻¹' A : Set (X × F))} = univ := eq_univ_of_forall fun f => hx
  rw [e, measure_univ] at h4
  exact one_ne_zero h4

theorem seen_compact {z a : ℂ} (ha : a ≠ 0) {W : Window} (h : IsCompact (closure (points W))) : IsCompact (closure (points (seen z a W))) := by
  refine (h.image (f := fun w : ℂ => z + a * w) (by fun_prop)).closure_of_subset fun w hw => ⟨a⁻¹ * (w - z),subset_closure hw,?_⟩
  change z + a * (a⁻¹ * (w - z)) = w
  rw [mul_inv_cancel_left₀ ha]; ring

theorem image_seen {z a : ℂ} (ha : a ≠ 0) {K : Set ℂ} {W : Window} (h : K ⊆ points W) : (fun w : ℂ => z + a * w) '' K ⊆ points (seen z a W) := by
  rintro _ ⟨w,hw,rfl⟩
  change a⁻¹ * (z + a * w - z) ∈ (W : Set ℂ)
  rw [add_sub_cancel_left, inv_mul_cancel_left₀ ha]; exact h hw

section Pair
variable {κ κ' : SurfaceKind} {Ω Ω' : Type} [MeasurableSpace Ω] [MeasurableSpace Ω'] [StandardBorelSpace Ω] [StandardBorelSpace Ω']
  {x : RawSurfaceData Ω} {y : RawSurfaceData Ω'} {T T' : CostUnits} {F F' : LocalReaders} {L : BlockLimits Ω} {N : BlockLimits Ω'} {t : ℝ}

/-- Couplings of inputs with linked trees, which reach almost every input of x. -/
theorem link_family (hi : FieldInputMeasurable) (g1 : SharedMoves) (g2 : ∀ m : ℕ, FromMoved fun _ _ => Skeleton m) (g3 : FromMoved fun t W => RoutesAgree t (points W))
    (g4 : FromMoved fun t W => EndsAgree t (points W)) (hx : IsSurfaceBlocks κ x T F L) (hy : IsSurfaceBlocks κ' y T' F' N)
    (ex : K13.HasExploration (inputLaw x)) (ey : K13.HasExploration (inputLaw y)) (hv : ∃ V : ViewReaders, V.IsBorel ∧ V.Reads x L ∧ V.Reads y N)
    (ht : 0 < t) (hr : Tendsto (fun j => y.primary.scale j / x.primary.scale j) atTop (𝓝 t)) {z a : ℂ} {S : Finset ℂ} (ha : a ≠ 0) {U O V W : Window} (hO : Inside O U) (hV : Inside V O) (hW : Inside W V)
    {ρ : ℕ → ℝ} {P : ℕ → Measure (Fields × Fields)} [∀ j, IsProbabilityMeasure (P j)] (hP : Shrinking x y t z a U S ρ P) (full : ∀ j, fieldsLaw x ≪ (P j).map Prod.fst) (m : ℕ) :
    ∃ Δ : ℕ × ℕ → Measure (FieldInput × FieldInput), (∀ p, Couples (fieldInputLaw .marks x) (fieldInputLaw .marks y) (Δ p) ∧ (Δ p).map (Prod.map readFields readFields) ≪ P p.1 ∧
      ∀ᵐ v ∂Δ p, MovedLink t z a U W S (ρ p.1) m v.1 v.2) ∧ fieldInputLaw .marks x ≪ Measure.sum fun p => (Δ p).map Prod.fst := by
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
  have link : ∀ p, ∀ᵐ r ∂Γ' p, MovedLink t z a U W S (ρ p.1) m r.1.1 r.2.1 := fun p => by
    have a1 : ∀ᵐ r ∂Γ p.2 p.1, MovedFields t z a U S (ρ p.1) (fieldsAt r.1,fieldsAt r.2) :=
      ae_of_ae_map (hF.prodMap hF).aemeasurable ((hΓ p.2 p.1).2.1.ae_le (hP.moved p.1))
    have a2 := ae_restrict_mem (μ := Γ p.2 p.1) (measurable_fst (β := Explored) (hC p.2))
    filter_upwards [ae_restrict_of_ae a1,ae_restrict_of_ae (hΓ p.2 p.1).2.2.1,a2,(hΓ' p).snd_ae s2,(hΓ' p).snd_ae s3,(hΓ' p).snd_ae s4] with r h1 h2 h3 h5 h6 h7
    obtain ⟨⟨m2,m3⟩,m4⟩ := h3
    obtain ⟨j2,l2,m2⟩ := mem_iUnion₂.1 m2
    obtain ⟨j3,l3,m3⟩ := mem_iUnion₂.1 m3
    obtain ⟨j4,l4,m4⟩ := mem_iUnion₂.1 m4
    have mono : ∀ {j}, j ≤ p.2 → MovedEnds z a V O j r.1.2 r.2.2 := fun hj => ⟨h2.field,h2.root,h2.spot,fun k hk k' hm hp =>
      ⟨(h2.first k (hk.trans_le hj) k' hm hp).1,fun i hi => (h2.first k (hk.trans_le hj) k' hm hp).2 i (hi.trans_le hj)⟩,h2.inner,h2.crossing⟩
    have pj := hP.positive p.1
    have aw := hP.away p.1
    exact ⟨h1,r2 _ pj aw j2 _ m2 _ h5 h1 (mono l2),r3 _ pj aw j3 _ m3 _ h6 h1 (mono l3),r4 _ pj aw j4 _ m4 _ h7 h1 (mono l4)⟩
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
    exact P192.ae_map_push (P := fun v : FieldInput × FieldInput => MovedLink t z a U W S (ρ p.1) m v.1 v.2) (measurable_fst.prodMap measurable_fst) (link p)
  · rw [← e1]
    refine (reach.map measurable_fst).trans ?_
    rw [Measure.map_sum measurable_fst.aemeasurable]
    refine Measure.absolutelyContinuous_of_le (Measure.le_iff.2 fun A hA => le_of_eq ?_)
    rw [Measure.sum_apply _ hA, Measure.sum_apply _ hA]
    refine tsum_congr fun p => ?_
    rw [Measure.map_map measurable_fst measurable_fst, Measure.map_map measurable_fst (measurable_fst.prodMap measurable_fst)]
    rfl

end Pair
end CriticalFK.P1998
