import CriticalFK.P1964Walls
import CriticalFK.P1964Chart
import CriticalFK.P1942Plan
import CriticalFK.P781Loops
import CriticalFK.P38CollectionEvents

/-! P1964: **the walls inside a side are the nested loops of the field in its chart** (`Gap2_of : P1942.Gap2`). For one central loop and one pair of
charts everything holds for almost every J' (`point`); the set of good samples is null-measurable (`good_null`), so this holds jointly. -/
set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped ENNReal Classical
namespace CriticalFK.P1964
open S08 S10 S11 P1942
open S44 (levelLaw)
open ST3 (Loop LoopCollection)

/-! ### One sample -/

/-- Two open sets with the same finite points are equal if infinity is not on the rim. -/
theorem open_eq {A A' : Set Sph} (ho : IsOpen A) (ho' : IsOpen A') (h : pt ⁻¹' A = pt ⁻¹' A') (hp : pole ∈ closure A → pole ∈ A)
    (hp' : pole ∈ closure A' → pole ∈ A') : A = A' := by
  have key {A A' : Set Sph} (ho : IsOpen A) (h : pt ⁻¹' A = pt ⁻¹' A') (hp' : pole ∈ closure A' → pole ∈ A') (hm : pole ∈ A) : pole ∈ A' := by
    refine hp' (mem_closure_iff.2 fun O hO hO' => ?_)
    obtain ⟨y, y1, y2⟩ := (OnePoint.denseRange_coe (X := ℂ)).exists_mem_open (hO.inter ho) ⟨pole, hO', hm⟩
    exact ⟨pt y, y1, by have : y ∈ pt ⁻¹' A := y2; rwa [h] at this⟩
  ext x
  induction x using OnePoint.rec with
  | infty => exact ⟨key ho h hp', key ho' h.symm hp⟩
  | coe z => exact iff_of_eq (congrArg (z ∈ ·) h)

/-- **One sample.** -/
theorem sample {J : AuxiliaryField} (hS : Sees J) {L : Loop} {c : Bool} {e : Bool → SphereClosureMap} (he : SideCharts L c e)
    {v : Bool × (Bool → Fld dWin)} (hr : ReadsAt J L e v) (hv : ∀ b, AllFine (qc (e b)) (wn (sideDomain L (xor c b))) (v.2 b))
    (hn : ∀ b, S43.IsNestedReadout dWin 0 (v.2 b) (P650.nst (v.2 b)) ∧ (P650.nst (v.2 b)).IsSimpleDisjoint) (b : Bool) :
    InteriorDecoration (loopsOf J) (P650.nst (v.2 b)) (sideDomain L (xor c b)) (e b) := by
  obtain ⟨W, w1, w2, w3⟩ := hr.wall
  have hW : Occurs (Wl J) W := by
    unfold comparisonWalls at w1
    split_ifs at w1
    · have h1 := ((hS.nice.valid true).1 W ⟨_, w1⟩).2.1
      unfold WallParity at h1 w2
      simp at h1 w2
      omega
    · exact ⟨_, w1⟩
  have hWv := ((hS.nice.valid false).1 W hW).1
  have hWp := hS.nice.noPole false W hW
  have hLs : L.IsSimple := w3 ▸ hWv.1
  have hLp : pole ∉ L.trace := w3 ▸ hWp
  obtain ⟨him, hT⟩ := tame_of he hLs hLp b
  obtain ⟨-, r2, r3, -⟩ := hr.roots b
  -- the root caller is the side t of W
  let n := rootAt J L (e b) b
  let t : Side := if (callerIndex n).2.1 then .left else .right
  have hcal : K13.caller (sliceOf J L (e b)) n = callerFrom K13.depth J (central J L) (callerIndex n).1 t (callerIndex n).2.2 := rfl
  have ha : (callerIndex n).2.2 = [] := by
    by_contra h0
    have r2' : (callerFrom K13.depth J (central J L) (callerIndex n).1 t (callerIndex n).2.2).kind = 0 := r2
    simp only [callerFrom, h0, ite_false] at r2'
    split_ifs at r2' <;> simp at r2'
  have r3' : (callerIndex n).1 = central J L := r3
  have hsel : selectedWall (comparisonWalls J) (callerIndex n).1 = W := by rw [r3']; simp [selectedWall, w1]
  have hnode : (K13.caller (sliceOf J L (e b)) n).node = rootNode (sideWindow W t) (W.datum t / heightGap) (sideField J W t) := by
    rw [hcal]; unfold callerFrom sideField; dsimp only; rw [hsel, ha]; rfl
  have hreg : pt ⁻¹' W.side t = pt ⁻¹' sideDomain L (xor c b) := by
    have h1 := hr.region b
    change points (K13.caller (sliceOf J L (e b)) n).node.domain = _ at h1
    rw [hnode] at h1
    change points (sideWindow W t) = _ at h1
    rw [P209.points_sideWindow hWv t] at h1
    rw [h1, ← him]
    refine congrArg (pt ⁻¹' ·) (image_congr fun z hz => ?_)
    exact (qc_embed (e b) (mem_ball_zero_iff.1 hz).le).symm
  have hU : P209.TwoSides L.trace (sideDomain L (xor c b)) (sideDomain L (!(xor c b))) := by
    cases xor c b
    exacts [P495.sideDomains_twoSides hLs hLp, (P495.sideDomains_twoSides hLs hLp).symm]
  have hT0 := P209.sides hWv t
  have off {T A B : Set Sph} (h : P209.TwoSides T A B) (hp : pole ∉ T) : pole ∈ closure A → pole ∈ A := fun hc => by
    rcases h.union.ge (show pole ∈ Tᶜ from hp) with k | k
    · exact k
    · exact absurd hc fun hc => (h.disj.symm.closure_right h.openB).le_bot ⟨k, hc⟩
  have hside : W.side t = sideDomain L (xor c b) := open_eq hT0.openA hU.openA hreg (off hT0 hWp) (off hU hLp)
  have hwin : sideWindow W t = wn (sideDomain L (xor c b)) := by unfold sideWindow wn; rw [hside]
  have hF : Fine (qc (e b)) (sideWindow W t) (W.datum t) (v.2 b) := by rw [hwin]; exact hv b W.level t
  have hsc : (qc (e b)).pull 0 (sideField J W t) = shift (v.2 b) (W.datum t) := by
    have h1 := hr.scalar b
    change (qc (e b)).pull 0 (K13.caller (sliceOf J L (e b)) n).node.field = shift (v.2 b) ((K13.caller (sliceOf J L (e b)) n).node.mean * heightGap) at h1
    rw [hnode] at h1
    change (qc (e b)).pull 0 (sideField J W t) = shift (v.2 b) (W.datum t / heightGap * heightGap) at h1
    rwa [div_mul_cancel₀ _ heightGap_pos.ne'] at h1
  have hP : (qc (e b)).Pulls 0 (sideField J W t) (shift (v.2 b) (W.datum t)) := by
    rw [← hsc]
    refine Classical.epsilon_spec (p := (qc (e b)).Pulls 0 (sideField J W t)) ?_
    by_contra h0
    exact hF.real (hsc.symm.trans (P231.eps_default h0))
  rw [← hside]
  exact decoration hS hW (qc_inj (he b).1) (him.trans hside.symm) (hF.corr _ hP) hF.inside rfl hF.moved (hn b).1 (hn b).2

/-! ### One pair of charts -/

abbrev Key := (Loop × Bool) × (Bool → SphereClosureMap)

/-- What is to be proved, for v = F. -/
def Goal (κ : Key) (J : AuxiliaryField) (v : Bool × (Bool → Fld dWin)) : Prop :=
  ∀ b, InteriorDecoration (loopsOf J) (P650.nst (v.2 b)) (sideDomain κ.1.1 (xor κ.1.2 b)) (κ.2 b) ∧ (P650.nst (v.2 b)).IsSimpleDisjoint

theorem half_prob : IsProbabilityMeasure halfLaw := by
  have : IsProbabilityMeasure S48.fairBit := P659.fairBit_probability
  have : IsProbabilityMeasure (levelLaw 0) := P202.isProbability_gff P214.adm_disk 0
  unfold halfLaw; infer_instance

theorem half_fields {p : Bool → Fld dWin → Prop} (h : ∀ b, ∀ᵐ v ∂levelLaw 0, p b v) : ∀ᵐ v ∂halfLaw, ∀ b, p b (v.2 b) := by
  have : IsProbabilityMeasure S48.fairBit := P659.fairBit_probability
  have : IsProbabilityMeasure (levelLaw 0) := P202.isProbability_gff P214.adm_disk 0
  refine ae_all_iff.2 fun b => ?_
  have h1 : ∀ᵐ w ∂(Measure.pi fun _ : Bool => levelLaw 0), p b (w b) := (Measure.quasiMeasurePreserving_eval (μ := fun _ : Bool => levelLaw 0) b).ae (h b)
  exact Measure.quasiMeasurePreserving_snd.ae h1

theorem point {ρ : Measure AuxiliaryField} [IsProbabilityMeasure ρ] {κ : Key} (hκ : SideCharts κ.1.1 κ.1.2 κ.2) {f : AuxiliaryField → Bool × (Bool → Fld dWin)}
    (mf : Measurable f) (hf : ρ.map f = halfLaw) (h1 : ∀ᵐ J ∂ρ, Sees J) (h2 : ∀ᵐ J ∂ρ, ReadsAt J κ.1.1 κ.2 (f J)) : ∀ᵐ J ∂ρ, Goal κ J (f J) := by
  obtain ⟨J, j1, j2⟩ := (h1.and h2).exists
  obtain ⟨W, w1, w2, w3⟩ := j2.wall
  have hW : Occurs (Wl J) W := by
    unfold comparisonWalls at w1
    split_ifs at w1
    · have h1 := ((j1.nice.valid true).1 W ⟨_, w1⟩).2.1
      unfold WallParity at h1 w2
      simp at h1 w2
      omega
    · exact ⟨_, w1⟩
  have hLs : κ.1.1.IsSimple := w3 ▸ ((j1.nice.valid false).1 W hW).1.1
  have hLp : pole ∉ κ.1.1.trace := w3 ▸ j1.nice.noPole false W hW
  have a := half_fields fun b => (allFine_ae (tame_of hκ hLs hLp b).2).and P650.nst_spec.2.2
  rw [← hf] at a
  filter_upwards [h1, h2, ae_of_ae_map mf.aemeasurable a] with J k1 k2 k3 b
  exact ⟨sample k1 hκ k2 (fun b => (k3 b).1) (fun b => (k3 b).2) b, (k3 b).2.2⟩

/-! ### All together -/

/-- A property which holds slice by slice holds jointly if it is null-measurable. -/
theorem joint_of {A B : Type*} [MeasurableSpace A] [MeasurableSpace B] {μ : Measure A} [SFinite μ] {K : Kernel A B} [IsSFiniteKernel K] {p : A × B → Prop}
    (hp : NullMeasurableSet {y | p y} (μ ⊗ₘ K)) (h : ∀ᵐ a ∂μ, ∀ᵐ b ∂K a, p (a, b)) : ∀ᵐ y ∂μ ⊗ₘ K, p y := by
  obtain ⟨t, mt, et⟩ := hp
  have h1 : ∀ᵐ y ∂μ ⊗ₘ K, (p y ↔ y ∈ t) := et.mono fun y hy => iff_of_eq hy
  have h2 : ∀ᵐ y ∂μ ⊗ₘ K, y ∈ t := (Measure.ae_compProd_iff mt).2 (by
    filter_upwards [h, Measure.ae_ae_of_ae_compProd h1] with a a1 a2
    filter_upwards [a1, a2] with b b1 b2 using b2.1 b1)
  filter_upwards [h1, h2] with y y1 y2 using y1.2 y2

theorem loopsOf_measurable (h6 : P6_1) : Measurable loopsOf := P203.measurable_unmarked.comp (h6.2.1 false).1.1

theorem cod_null {X : Type} [MeasurableSpace X] {A : Set X} (h : P781.Cod A) {μ : Measure X} [IsFiniteMeasure μ] [StandardBorelSpace X] : NullMeasurableSet A μ := by
  let _ := upgradeStandardBorel X
  obtain ⟨Q, hQ, hA⟩ := h
  have e : A = Prod.fst '' Q := by
    ext x
    rw [hA]
    exact ⟨fun ⟨w, hw⟩ => ⟨_, hw, rfl⟩, by rintro ⟨⟨y, w⟩, hw, rfl⟩; exact ⟨w, hw⟩⟩
  rw [e]
  exact Lib.N36_3.nullMeasurableSet_of_analytic μ (hQ.analyticSet.image_of_continuous continuous_fst)

theorem good_null (h6 : P6_1) {F : Key × AuxiliaryField → Bool × (Bool → Fld dWin)} (mF : Measurable F) (μ : Measure (Key × AuxiliaryField)) [IsFiniteMeasure μ] :
    NullMeasurableSet {y | Goal y.1 y.2 (F y)} μ := by
  have hn (b : Bool) : Measurable fun y : Key × AuxiliaryField => P650.nst ((F y).2 b) :=
    P650.nst_spec.1.comp ((measurable_pi_apply b).comp mF.snd)
  have hx (b : Bool) : Measurable fun y : Key × AuxiliaryField => xor y.1.1.2 b :=
    (measurable_of_countable (fun c : Bool => xor c b)).comp measurable_fst.fst.snd
  let g (b : Bool) : Key × AuxiliaryField → P781.DecInput := fun y =>
    ((loopsOf y.2, P650.nst ((F y).2 b)), (y.1.2 b, (y.1.1.1, xor y.1.1.2 b)))
  have mg (b : Bool) : Measurable (g b) :=
    (((loopsOf_measurable h6).comp measurable_snd).prodMk (hn b)).prodMk
      (((measurable_pi_apply b).comp measurable_fst.snd).prodMk (measurable_fst.fst.fst.prodMk (hx b)))
  have e : {y : Key × AuxiliaryField | Goal y.1 y.2 (F y)} = ⋂ b : Bool,
      (g b ⁻¹' {q : P781.DecInput | InteriorDecoration q.1.1 q.1.2 (sideDomain q.2.2.1 q.2.2.2) q.2.1} ∩
        (fun y => P650.nst ((F y).2 b)) ⁻¹' {Γ : LoopCollection | Γ.IsSimpleDisjoint}) := by
    ext y; simp only [Goal, mem_iInter]; rfl
  rw [e]
  refine NullMeasurableSet.iInter fun b => NullMeasurableSet.inter ?_ ?_
  · exact (cod_null P781.cod_decoration (μ := μ.map (g b))).preimage ⟨mg b, Measure.AbsolutelyContinuous.rfl⟩
  · have h1 : IsFiniteMeasure (μ.map fun y => P650.nst ((F y).2 b)) := inferInstance
    exact (P38.null_simpleDisjoint _ h1).preimage ⟨hn b, Measure.AbsolutelyContinuous.rfl⟩

/-- **Gap2 of P1942.** -/
theorem Gap2_of (hC : CriticalFK.S02.CLE4SphereLaw) (hs : CriticalFK.S43.U6_1a_signs) (h6 : CriticalFK.S10.P6_1) : CriticalFK.P1942.Gap2 := by
  intro Q hQ ν hν hac hch
  have := hQ.markov
  have := half_prob
  have sf : StandardBorelSpace (Fld dWin) := P650.standard_fld
  have c1 : ν.toFinite ≪ ν := toFinite_absolutelyContinuous ν
  have c2 : ν ≪ ν.toFinite := absolutelyContinuous_toFinite ν
  have hac' : ν.toFinite.map Prod.fst ≪ criticalDecoratedPalm.map (fun d => d.2.2) := (c1.map measurable_fst).trans hac
  have hch' := c1.ae_le hch
  obtain ⟨F, mF, eF, rF⟩ := hQ.free ν.toFinite inferInstance hac' hch'
  obtain ⟨N, n1, n2, n3⟩ := signed_ae hC h6 (sees_ae hs hC h6)
  have a1 : ∀ᵐ κ ∂ν.toFinite, ∀ᵐ J ∂Q κ.1, J ∉ N := ae_of_ae_map measurable_fst.aemeasurable (hac'.ae_le (half_ae hQ n2 n3))
  have a2 := Measure.ae_ae_of_ae_compProd rF
  let K : Kernel Key AuxiliaryField := Q.comap Prod.fst measurable_fst
  have mj : ∀ κ : Key, Measurable fun J => F (κ, J) := fun κ => mF.comp measurable_prodMk_left
  have a3 : ∀ᵐ κ ∂ν.toFinite, (Q κ.1).map (fun J => F (κ, J)) = halfLaw := by
    let M : Kernel Key (Bool × (Bool → Fld dWin)) := (Kernel.id ×ₖ K).map F
    have hM : ∀ κ, M κ = (Q κ.1).map fun J => F (κ, J) := fun κ => by
      rw [Kernel.map_apply _ mF, Kernel.prod_apply, Kernel.id_apply, Measure.dirac_prod, Measure.map_map mF measurable_prodMk_left]
      rfl
    have : IsMarkovKernel M := Kernel.IsMarkovKernel.map _ mF
    have e1 : ν.toFinite ⊗ₘ M = ν.toFinite ⊗ₘ Kernel.const Key halfLaw := by
      rw [Measure.compProd_const, ← eF]
      ext s hs
      rw [Measure.map_apply (measurable_fst.prodMk mF) hs, Measure.compProd_apply hs, Measure.compProd_apply ((measurable_fst.prodMk mF) hs)]
      refine lintegral_congr fun κ => ?_
      rw [hM, Measure.map_apply (mj _) (measurable_prodMk_left hs)]
      rfl
    filter_upwards [Kernel.ae_eq_of_compProd_eq e1] with κ hκ
    rw [← hM, hκ, Kernel.const_apply]
  have a4 : ∀ᵐ κ ∂ν.toFinite, ∀ᵐ J ∂K κ, Goal κ J (F (κ, J)) := by
    filter_upwards [hch', a1, a2, a3] with κ b0 b1 b2 b3
    exact point b0 (mj κ) b3 (b1.mono fun J hJ => by by_contra h; exact hJ (n1 h)) b2
  have a5 := joint_of (p := fun y : Key × AuxiliaryField => Goal y.1 y.2 (F y)) (good_null h6 mF (ν.toFinite ⊗ₘ K)) a4
  have c3 : ν ⊗ₘ K ≪ ν.toFinite ⊗ₘ K := c2.compProd_left K
  filter_upwards [c3.ae_le a5, c3.ae_le rF] with y y1 y2 v hv
  have ev : ∀ b, v.2 b = (F y).2 b := fun b => by
    have h1 := (hv.scalar b).symm.trans (y2.scalar b)
    exact add_right_cancel h1
  intro b
  rw [ev b]
  exact y1 b

end CriticalFK.P1964
#print axioms CriticalFK.P1964.Gap2_of
