import CriticalFK.P1896
import CriticalFK.P2006Plan

/-! P2076: **`P2006.Gap5`** (bases). The copies of one class of `K13.Knows` are together a base of P227 for a given finite cover by small balls. The lists of `P1896.Data`
do not use that the balls cover a window, so they are applied with empty windows V and W (`geo`). The scale of the central loops comes from a connected window O₁ around O. -/
set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped ENNReal NNReal Classical
namespace CriticalFK.P2076
open CriticalFK.I01
open P1552 P1553
open P1896 (Geo Fit RootK Wide)

/-- The given balls with empty inner windows. -/
def geo {O U : Window} (h : P598.Inside O U) {K₂ : Set ℂ} {δ : ℝ} {m : ℕ} (A : P227.Balls K₂ O δ m) : Geo U ⊥ where
  W := ⊥
  W₂ := O
  vw := by simp [points]
  ww := by simp [points]
  cV := by simp [points]
  cW := by simp [points]
  inside := h
  δ := δ
  near := by simp [points]
  m := m
  A := ⟨A.B, A.B', A.conn, A.comp, A.sub, A.le, A.small, by simp [points]⟩

/-- What is used of one exploration. -/
structure Ok (D : K13.Data) : Prop where
  central : ∃ R, S11.comparisonWalls D.1.1.1 D.1.1.2.2.1 = some R ∧ S10.WallParity false R
  fair : P231.Fair D.1.1.1

theorem ok_ae (h0 : S02.CLE4SphereLaw) (h1 : S10.P6_1) (hF : I01.FieldInputMeasurable) {Ω : Type} [MeasurableSpace Ω] {x : RawSurfaceData Ω} (hx : IsSurface .free x)
    {q : Kernel SurfaceInput K13.Data} (hq : K13.IsExploration q (I01.inputLaw x)) {R : S10.AuxiliaryField → Prop} (hR : ∀ᵐ J ∂S10.auxiliaryLaw, R J) :
    ∀ᵐ w ∂K13.jointInput x q, Ok w.2 ∧ R w.2.1.1.1 := by
  have iq := hq.markov
  have hin := hF .free Ω x hx .marks P1602.marks_ok
  have i0 := hin.1
  have ip : IsProbabilityMeasure (fieldInputLaw .marks x) := (Measure.isProbabilityMeasure_map_iff hin.2.2.1).2 i0
  have i2 := K13.surface_finite hx
  have e := P599.map_compProd_pull (fieldInputLaw .marks x) (q.comap Prod.fst measurable_fst) q measurable_fst.aemeasurable
    (ae_of_all _ fun u => rfl)
  have h : ∀ᵐ r ∂(I01.inputLaw x ⊗ₘ q), Ok r.2 ∧ R r.2.1.1.1 := by
    filter_upwards [hq.shown, P1853.field_ae h0 h1 ((P231.ae_fair P201.U6_1a_new h1.1 h1.2.1).and hR) (K13.surface_onSphere hx) hq] with r a ⟨b1,b2⟩
    obtain ⟨R,c1,c2,-⟩ := a.central
    exact ⟨⟨⟨R,c1,c2⟩,b1⟩,b2⟩
  rw [← P1868.inputLaw_fst hF hx, ← e] at h
  exact ae_of_ae_map (f := fun s : Full => (s.1.1,s.2)) (p := fun r => Ok r.2 ∧ R r.2.1.1.1) (by fun_prop) h

/-- One scale for the central loops of all copies (`P1896.exists_scale` for traces). -/
theorem exists_scale {O U : Window} {ω : ℕ → Full} (hT : ∀ s, Ok (ω s).2) (hK : Classes (fun w w' : Full => P598.SameLocal O U w.2.1 w'.2.1) ω) :
    ∃ k, ∀ s, RootK U k (ω s).2.1.1.1 (ω s).2.1.1.2.2.1 := by
  obtain ⟨M,c,hc⟩ := hK
  choose R r1 r2 using fun s => (hT s).central
  have tr : ∀ s, S11.wallTrace (S11.comparisonWalls (ω s).2.1.1.1) (ω s).2.1.1.2.2.1 = (R s).loop.trace := fun s => by
    unfold S11.wallTrace; rw [r1]
  have one : ∀ s, ∃ k₀, ∀ k, k₀ ≤ k → ∀ U', Wide U' k (R s).loop := fun s => by
    have ho := P231.occurs_of (hT s).fair (r1 s) (r2 s)
    have hv := P202.valid_of ((hT s).fair.good.valid false) ho
    have hpole := ((hT s).fair.good.ok _ ho).1
    obtain ⟨x,hx,y,hy,hxy⟩ := P209.simple_trace_nontrivial hv.1
    cases x using OnePoint.rec with
    | infty => exact absurd hx hpole
    | coe x =>
      cases y using OnePoint.rec with
      | infty => exact absurd hy hpole
      | coe y => exact P1896.exists_wide_all ⟨x,y,fun e => hxy (by rw [e]),hx,hy⟩
  have cls : ∀ j : Fin M, ∃ k₀, ∀ k, k₀ ≤ k → ∀ s, c s = j → ∀ U' : Window, U' ≤ U → Wide U' k (R s).loop := fun j => by
    by_cases hj : ∃ s, c s = j ∧ (R s).loop.trace ⊆ onSphere U
    · obtain ⟨s,e,hs⟩ := hj
      obtain ⟨k₀,hk⟩ := one s
      refine ⟨k₀,fun k hk' t ht U' _ => P1896.wide_congr ?_ (hk k hk' U')⟩
      have h := (hc s t (e.trans ht.symm)).2.1 (by rw [tr]; exact hs)
      rwa [tr,tr] at h
    · exact ⟨0,fun k _ s hs U' hU => Or.inl fun h => hj ⟨s,hs,h.trans (image_mono hU)⟩⟩
  choose k hk using cls
  exact ⟨Finset.univ.sup k,fun s => ⟨R s,r1 s,r2 s,fun U' hU => hk (c s) _ (Finset.le_sup (Finset.mem_univ _)) s rfl U' hU⟩⟩

/-- The copies of one class are a base. -/
theorem base_of {O U : Window} (h : P598.Inside O U) {K₂ : Set ℂ} {δ : ℝ} {m : ℕ} {A : P227.Balls K₂ O δ m} (D : P1896.Data (geo h A) K13.depth)
    (hd : S11.IsGraphDepth K13.depth) {ω : ℕ → Full} (hT : ∀ s, Ok (ω s).2) (hf : ∀ s, Fit (geo h A) K13.depth (ω s).2.1.1.1) (hG : ∀ s, (ω s).2.1.1.1 ∈ D.G)
    {k : ℕ} (hk : ∀ s, RootK U k (ω s).2.1.1.1 (ω s).2.1.1.2.2.1) (hJ : ∀ s t, S10.localField O (ω s).2.1.1.1 = S10.localField O (ω t).2.1.1.1) :
    P227.Base K13.depth (K13.gather fun s => (ω s).2.1).1 O A (D.O k (ω 0).2.1.1.1) := by
  refine ⟨fun s C hC => ?_,hJ,fun i s C hC => (hf s).fine i _ C hC,D.leB k _,(D.finR k (ω 0).2.1.1.1).subset ?_⟩
  · obtain ⟨R,r1,-⟩ := (hT s).central
    exact (P221.plan_caller_readout (hf s).good.geo (hf s).good.read (hf s).good.ball hd
      (by show (S11.comparisonWalls (ω s).2.1.1.1 (ω s).2.1.1.2.2.1).isSome; rw [r1]; rfl) hC).2
  · rintro _ ⟨s,C,hC,rfl⟩
    obtain ⟨-,e2,-,e4⟩ := D.same k _ _ (hJ s 0)
    have := (D.pat _ (hG s) k _ C (hk s) hC).2
    rwa [e2,e4] at this

/-- **`P2006.Gap5`.** -/
theorem Gap5_of (h0 : CriticalFK.S02.CLE4SphereLaw) (h1 : CriticalFK.S10.P6_1) (hm : CriticalFK.S10.L6_8) (hF : CriticalFK.I01.FieldInputMeasurable) :
    CriticalFK.P2006.Gap5 := by
  have hf : S10.U6_1f_measurability := P1628.U6_1f_measurability_of h1.1
  have hd : S11.IsGraphDepth K13.depth := P598.depth_spec
  intro O K₂ δ m A _ _ hO Ω _ x T F L hb q hq U hU κ hκ hK
  by_cases hOU : P598.Inside O U
  swap
  · intro a
    exact ae_of_all _ fun l => ae_of_all _ fun ω h => absurd h hOU
  obtain ⟨O₁,o1,o2,o3⟩ := P2006.exists_room hO hOU
  obtain ⟨D⟩ := P1896.exists_data h0 h1 hm hf (geo o2 A) hd
  have iq := hq.markov
  have hin := hF .free Ω x hb.1 .marks P1602.marks_ok
  have i0 := hin.1
  have ip : IsProbabilityMeasure (fieldInputLaw .marks x) := (Measure.isProbabilityMeasure_map_iff hin.2.2.1).2 i0
  have i3 := hκ.1
  have a1 := onCopies_typical (κ := κ) (U := U) (ok_ae h0 h1 hF hb.1 hq ((P1896.fit_ae h0 h1 hm (geo o2 A) K13.depth).and D.ae))
  intro a
  filter_upwards [a1,@hK inferInstance] with l l1 l2
  filter_upwards [l1,l2] with ω b1 b2 _
  obtain ⟨M,c,hc⟩ := b2 O O₁ o2 o3 o1
  obtain ⟨k,hk⟩ := exists_scale (fun s => (b1 s).1) ⟨M,c,fun s t e => (hc s t e).1⟩
  exact ⟨M,c,fun e he => ⟨_,base_of o2 D hd (ω := fun s => ω (e s)) (fun s => (b1 _).1) (fun s => (b1 _).2.1) (fun s => (b1 _).2.2) (fun s => hk _)
    fun s t => P223.localField_le (fun z hz => o2.2 (subset_closure hz)) (hc _ _ (he s t)).1.1⟩⟩

end CriticalFK.P2076
#print axioms CriticalFK.P2076.Gap5_of
