import CriticalFK.P463Cut
import CriticalFK.P463Null
import CriticalFK.P463Trunk

/-! P463: the side of a cut and the incoming access of a cut, up to null sets. -/
noncomputable section
open Set Filter Topology MeasureTheory MoT
open IGBlueprint hiding H
open scoped ENNReal NNReal Classical
namespace CriticalFK.P463
open CriticalFK.S05
open QuantumZipper (H fwdMap)
open P106 (Fn Wn Wr has ends)

variable {X : Type} [MeasurableSpace X]
namespace Smp
variable (R : Smp X)

/-- the probe seen in the half-plane -/
def zq (x : X) (q : ℂ) : ℂ := value (IGBlueprint.InverseOn (parentChart (R.D x)) half (pt q))

/-- the inverse of the parent chart, explicitly -/
def back (x m q : ℂ) : ℂ := (q * m - x * m) / (x * m ^ 2 - q)

theorem back_eq {x m z : ℂ} (hx : ‖x‖ = 1) (hm1 : ‖m‖ = 1) (hm : 0 < m.im) (hz : 0 ≤ z.im) : back x m (P110.Mo x m z) = z := by
  have h1 := P110.mo_den hm hz
  have h2 : x * m ^ 2 - P110.Mo x m z ≠ 0 := sub_ne_zero.2 (P110.mo_ne hx hm1 hm hz).symm
  unfold back
  rw [div_eq_iff h2]
  unfold P110.Mo
  field_simp
  ring

theorem zq_eq (x : X) {q : ℂ} (hq : q ∈ IGBlueprint.D) :
    R.zq x q = back (R.D x).1.2 (P101.mid (R.D x).1.2 (R.D x).2) q := by
  have hd := R.marks x
  have hm := P101.mid_im hd.1 hd.2.1 hd.2.2
  have hm1 := P101.mid_norm (R.D x).1.2 (R.D x).2
  obtain ⟨w, hw, e⟩ := (P110.mo_bij hd.1 hm1 hm).surjOn hq
  have hw' : 0 ≤ w.im := le_of_lt (show 0 < w.im from hw)
  have hval : ∀ z : ℂ, 0 ≤ z.im → parentChart (R.D x) (pt z) = pt (P110.Mo (R.D x).1.2 (P101.mid (R.D x).1.2 (R.D x).2) z) := fun z hz => by
    have k : EqOn (parentChart (R.D x)) (P110.MoS (R.D x).1.2 (P101.mid (R.D x).1.2 (R.D x).2)) (closure half) := parent_eqOn hd
    rw [k (IGBlueprint.Lib.N11_4Tfc.pt_cl.2 hz : pt z ∈ closure half), P110.moS_pt]
  have hs := Classical.epsilon_spec (p := fun p => p ∈ half ∧ parentChart (R.D x) p = pt q) ⟨pt w, ⟨w, hw, rfl⟩, by rw [hval w hw', e]⟩
  have h1 : IGBlueprint.InverseOn (parentChart (R.D x)) half (pt q) = pt w := by
    show Classical.epsilon (fun p => p ∈ half ∧ parentChart (R.D x) p = pt q) = pt w
    obtain ⟨⟨w', hw2, e2⟩, e3⟩ := hs
    rw [← e2] at e3 ⊢
    have hw3 : 0 ≤ w'.im := le_of_lt (show 0 < w'.im from hw2)
    rw [hval w' hw3] at e3
    exact congrArg pt ((P110.mo_bij hd.1 hm1 hm).injOn hw2 hw ((congrArg value e3).trans e.symm))
  unfold zq
  rw [h1, ← e, back_eq hd.1 hm1 hm hw']
  rfl

theorem zq_meas {q : ℂ} (hq : q ∈ IGBlueprint.D) : Measurable fun x => R.zq x q := by
  have e : (fun x => R.zq x q) = fun x => back (R.D x).1.2 (P101.mid (R.D x).1.2 (R.D x).2) q := funext fun x => R.zq_eq x hq
  have h : Measurable fun p : ℂ × ℂ => back p.1 p.2 q := by unfold back; fun_prop
  rw [e]; exact h.comp (f := fun x => ((R.D x).1.2, P101.mid (R.D x).1.2 (R.D x).2)) (R.src_meas.prodMk R.mid_meas)

theorem ct_pos {n : ℕ} {x : X} (h : R.Vd n x) : 0 < R.ct n x :=
  (P112.birth_cut (R.marks x) (R.gen x).tame (R.gen x).full0 h.1 h.2.2.1 h.2.2.2.2).pos

theorem eval_meas {u : Geometry → ℝ≥0 → ℝ} (hc : ∀ g, Continuous (u g)) (hm : ∀ t, Measurable fun g => u g t)
    {S : X → ℝ≥0} (hS : Measurable S) : Measurable fun x => u (R.G x) (S x) := by
  have h : Measurable (Function.uncurry fun (s : ℝ≥0) (g : Geometry) => u g s) := measurable_uncurry_of_continuous_of_measurable hc hm
  exact h.comp (hS.prodMk R.mG)

/-- the side of a cut, as a set of samples -/
def SL (n : ℕ) : Set X :=
  (⋃ m, {x | has m (R.G x) ∧ (ends m (R.G x)).2 = R.ct n x ∧
    Wn (R.G x) (((ends m (R.G x)).1 + R.ct n x) / 2) - Fn (R.G x) (((ends m (R.G x)).1 + R.ct n x) / 2) < 0}) ∪
  ({x | R.Pos n x}ᶜ ∩ ⋃ k, ({x | rationalTime k < R.ct n x} ∩
    {x | ∀ u : ℝ≥0, rationalTime k < u → u < R.ct n x → (fwdMap (Wr (R.G x)) u (R.zq x (rationalPoint n))).re < 0}))

theorem SL_null {n : ℕ} (hq : rationalPoint n ∈ IGBlueprint.D) (μ : Measure X) [SFinite μ] : NullMeasurableSet (R.SL n) μ := by
  have hS := R.ct_meas n
  refine NullMeasurableSet.union ?_ ((R.Pos_meas n).compl.nullMeasurableSet.inter (NullMeasurableSet.iUnion fun k => ?_))
  · have he : ∀ m, Measurable fun x => ends m (R.G x) := fun m => (P106.ends_meas m).comp R.mG
    refine (MeasurableSet.iUnion fun m => (R.mG (P106.has_meas m)).inter
      ((measurableSet_eq_fun (measurable_snd.comp (he m)) hS).inter ?_)).nullMeasurableSet
    have hT : Measurable fun x => ((ends m (R.G x)).1 + R.ct n x) / 2 := ((measurable_fst.comp (he m)).add hS).div_const 2
    exact measurableSet_lt ((R.eval_meas P106.Wn_cont P106.Wn_meas hT).sub (R.eval_meas P106.Fn_cont P106.Fn_fixed hT)) measurable_const
  · refine (measurableSet_lt measurable_const hS).nullMeasurableSet.inter ?_
    refine P106.null_forall μ (E := fun x u => rationalTime k < u → u < R.ct n x → (fwdMap (Wr (R.G x)) u (R.zq x (rationalPoint n))).re < 0) ?_
    have hf : Measurable fun p : X × ℝ≥0 => fwdMap (Wr (R.G p.1)) p.2 (R.zq p.1 (rationalPoint n)) :=
      (InteractingSLE.Exist.StagedLaw.measurable_fwdMap_param (W := fun p : X × ℝ≥0 => Wr (R.G p.1))
        (fun p => P106.Wr_cont _) (fun t => (P106.Wn_meas t.toNNReal).comp (R.mG.comp measurable_fst)) (fun p => P106.Wr_zero _)
        (τ := fun p : X × ℝ≥0 => (p.2 : ℝ)) (measurable_coe_nnreal_real.comp measurable_snd) (fun p => p.2.coe_nonneg)
        (y := fun p => R.zq p.1 (rationalPoint n)) ((R.zq_meas hq).comp measurable_fst)).1
    have h1 : MeasurableSet {p : X × ℝ≥0 | rationalTime k < p.2} := measurableSet_lt measurable_const measurable_snd
    have h2 : MeasurableSet {p : X × ℝ≥0 | p.2 < R.ct n p.1} := measurableSet_lt measurable_snd (hS.comp measurable_fst)
    have h3 : MeasurableSet {p : X × ℝ≥0 | (fwdMap (Wr (R.G p.1)) p.2 (R.zq p.1 (rationalPoint n))).re < 0} :=
      measurableSet_lt (Complex.measurable_re.comp hf) measurable_const
    exact h1.imp (h2.imp h3)

theorem side_iff {n : ℕ} {x : X} (hF : Continuous (R.G x).force) (hU : P106.Uq (R.G x)) (hs : 0 < R.ct n x) :
    birthSide (R.D x) (R.G x) (rationalPoint n) = true ↔ x ∈ R.SL n := by
  have hW : Wn (R.G x) = (R.G x).driver := P106.Wn_eq (R.gen x).ok
  have hW' : (fun t : ℝ => (R.G x).driver t.toNNReal) = Wr (R.G x) := by unfold Wr; rw [hW]
  unfold birthSide
  simp only
  have e1 : (birthTime (R.D x) (R.G x) (rationalPoint n)).toNNReal = R.ct n x := rfl
  simp only [e1]
  by_cases hp : R.Pos n x
  · have hx : ∃ n' a, (R.G x).excursion n' = some (a, R.ct n x) := by
      obtain ⟨n', a, b, h, h'⟩ := hp
      exact ⟨n', a, h' ▸ h⟩
    rw [dite_eq_left hx, decide_eq_true_eq]
    have k := P106.exc_iff.1 (S05.startOf_spec (R.G x) hx)
    set a := S05.startOf (R.G x) hx
    constructor
    · intro h
      refine Or.inl (mem_iUnion.2 ⟨Nat.find hx, k.1, k.2.2, ?_⟩)
      rw [hW, P106.Fn_eq hF, k.2.1]; exact h
    · rintro (h | h)
      · obtain ⟨m, h1, h2, h3⟩ := mem_iUnion.1 h
        rw [hW, P106.Fn_eq hF] at h3
        have : (ends (Nat.find hx) (R.G x)).1 = (ends m (R.G x)).1 := hU _ _ k.1 h1 (by rw [k.2.2]; exact hs) (by rw [k.2.2, h2])
        rw [← this, k.2.1] at h3; exact h3
      · exact absurd hp h.1
  · have hx : ¬ ∃ n' a, (R.G x).excursion n' = some (a, R.ct n x) := fun ⟨n', a, h⟩ => hp ⟨n', a, _, h, rfl⟩
    rw [dite_eq_right hx, decide_eq_true_eq, hW']
    have e : (∀ᶠ u : ℝ in 𝓝[<] (R.ct n x : ℝ), (fwdMap (Wr (R.G x)) u (R.zq x (rationalPoint n))).re < 0) ↔
        ∃ k, rationalTime k < R.ct n x ∧ ∀ u : ℝ≥0, rationalTime k < u → u < R.ct n x → (fwdMap (Wr (R.G x)) u (R.zq x (rationalPoint n))).re < 0 := by
      constructor
      · intro h
        obtain ⟨l, hl, hl'⟩ := (mem_nhdsLT_iff_exists_Ioo_subset' (NNReal.coe_pos.2 hs)).1 h
        obtain ⟨k, h1, h2⟩ := rat_btw (a := max l 0) (b := R.ct n x) (le_max_right _ _) (max_lt hl (NNReal.coe_pos.2 hs))
        exact ⟨k, NNReal.coe_lt_coe.1 h2, fun u h3 h4 => hl' ⟨((le_max_left _ _).trans_lt h1).trans (NNReal.coe_lt_coe.2 h3), NNReal.coe_lt_coe.2 h4⟩⟩
      · rintro ⟨k, h1, h2⟩
        refine mem_of_superset (Ioo_mem_nhdsLT (NNReal.coe_lt_coe.2 h1)) fun u hu => ?_
        have hu0 : 0 ≤ u := (NNReal.coe_nonneg _).trans hu.1.le
        exact h2 ⟨u, hu0⟩ hu.1 hu.2
    refine e.trans ?_
    constructor
    · rintro ⟨k, h1, h2⟩
      exact Or.inr ⟨hp, mem_iUnion.2 ⟨k, h1, h2⟩⟩
    · rintro (h | h)
      · obtain ⟨m, h1, h2, -⟩ := mem_iUnion.1 h
        exact absurd ((P106.positive_iff _ _).2 ⟨m, h1, h2⟩) hp
      · obtain ⟨k, h1, h2⟩ := mem_iUnion.1 h.2
        exact ⟨k, h1, h2⟩

/-- the incoming access of a cut -/
def PN (γ : ℝ) (n : ℕ) (x : X) : ℂ := incomingPrime (R.D x) (R.G x) (R.cutOf γ n x)

theorem PN_meas (γ : ℝ) (n : ℕ) (μ : Measure {x // R.Vd n x}) [SFinite μ] : AEMeasurable (fun x : {x // R.Vd n x} => R.PN γ n x) μ := by
  have hS : Measurable fun x : {x // R.Vd n x} => R.ct n x := (R.ct_meas n).comp measurable_subtype_coe
  have h := (R.rgnU n).comp (f := (Prod.fst : {x // R.Vd n x} × ℝ≥0 → {x // R.Vd n x})) measurable_fst
  have hv : Measurable fun p : {x // R.Vd n x} × ℝ≥0 => R.T p.1 p.2 :=
    (R.comp (measurable_subtype_coe.comp (measurable_fst (α := {x // R.Vd n x}) (β := ℝ≥0)))).T_meas measurable_snd
  have hr : Measurable fun p : {x // R.Vd n x} × ℝ≥0 => R.T p.1 (R.ct n p.1) :=
    (R.comp (measurable_subtype_coe.comp (measurable_fst (α := {x // R.Vd n x}) (β := ℝ≥0)))).T_meas (hS.comp measurable_fst)
  have mI : MeasurableSet {p : {x // R.Vd n x} × ℝ≥0 | p.2 ∈ incomingTimes (R.D p.1) (R.G p.1) (R.cutOf γ n p.1)} := by
    have h1 : MeasurableSet {p : {x // R.Vd n x} × ℝ≥0 | p.2 < R.ct n p.1} := measurableSet_lt measurable_snd (hS.comp measurable_fst)
    exact h1.inter ((measurableSet_eq_fun hv hr).compl.inter (h.one_meas hv))
  have mF := h.prime_meas hv
  have hp : ∀ x : {x // R.Vd n x}, _ := fun x =>
    P112.pinch_run (γ := γ) (R.marks x.1) (R.gen x.1).tame (R.gen x.1).full0 (n := n) (c := R.cutOf γ n x.1) (by rw [raw_eq, ite_eq_left x.2])
  have h1 : AEMeasurable (fun x : {x // R.Vd n x} => (R.PN γ n x).re) μ :=
    P106.limit_meas μ (I := fun x s => s ∈ incomingTimes (R.D x.1) (R.G x.1) (R.cutOf γ n x.1)) mI hS (Complex.measurable_re.comp mF)
      (fun x s h => h.1) (fun x => (hp x).1) fun x => (Complex.continuous_re.tendsto _).comp (hp x).2.1
  have h2 : AEMeasurable (fun x : {x // R.Vd n x} => (R.PN γ n x).im) μ :=
    P106.limit_meas μ (I := fun x s => s ∈ incomingTimes (R.D x.1) (R.G x.1) (R.cutOf γ n x.1)) mI hS (Complex.measurable_im.comp mF)
      (fun x s h => h.1) (fun x => (hp x).1) fun x => (Complex.continuous_im.tendsto _).comp (hp x).2.1
  have h3 := (Complex.measurable_ofReal.comp_aemeasurable h1).add ((Complex.measurable_ofReal.comp_aemeasurable h2).mul_const Complex.I)
  refine h3.congr (ae_of_all _ fun x => ?_)
  exact Complex.re_add_im _

end Smp
end CriticalFK.P463
