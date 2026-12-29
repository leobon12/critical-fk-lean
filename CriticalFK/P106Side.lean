import CriticalFK.P106Exc
import CriticalFK.P106Region
import CriticalFK.P106Null

/-! P106: the side and the sign of a cut are measurable functions of the branch, up to null sets. -/
noncomputable section
open Set Filter Topology MeasureTheory MoT
open IGBlueprint hiding H
open scoped ENNReal NNReal Classical
namespace CriticalFK.P106
open CriticalFK.S05
open QuantumZipper (H fwdMap fwdMapInv fwdHull)

theorem positive_iff (g : Geometry) (s : ℝ≥0) : isPositiveBirth g s ↔ ∃ m, has m g ∧ (ends m g).2 = s := by
  constructor
  · rintro ⟨m, a, b, h, rfl⟩
    have := exc_iff.1 h
    exact ⟨m, this.1, this.2.2⟩
  · rintro ⟨m, h1, h2⟩
    exact ⟨m, _, _, exc_iff.2 ⟨h1, rfl, h2⟩, rfl⟩

theorem positive_meas {S : Geometry → ℝ≥0} (hS : Measurable S) : MeasurableSet {g | isPositiveBirth g (S g)} := by
  have : {g | isPositiveBirth g (S g)} = ⋃ m, ({g | has m g} ∩ {g | (ends m g).2 = S g}) := by
    ext g
    simp only [mem_ofPred_eq, mem_iUnion, mem_inter_iff]
    exact positive_iff g _
  rw [this]
  exact MeasurableSet.iUnion fun m => (has_meas m).inter (measurableSet_eq_fun (ends_meas m).snd hS)

/-- The force point, zero off the set where it moves continuously. -/
def Fn (g : Geometry) : ℝ≥0 → ℝ := if Continuous g.force then g.force else 0
theorem Fn_eq {g : Geometry} (h : Continuous g.force) : Fn g = g.force := ite_eq_left h
theorem Fn_cont (g : Geometry) : Continuous (Fn g) := by
  by_cases h : Continuous g.force
  · rw [Fn_eq h]; exact h
  · rw [Fn, ite_eq_right h]; exact continuous_zero
theorem Fn_fixed (t : ℝ≥0) : Measurable fun g => Fn g t := by
  have : (fun g => Fn g t) = fun g => if Continuous g.force then g.force t else 0 := by
    ext g; unfold Fn; split_ifs <;> rfl
  rw [this]
  exact Measurable.ite measurableSet_force (measurable_force t) measurable_const

theorem eval_meas {u : Geometry → ℝ≥0 → ℝ} (hc : ∀ g, Continuous (u g)) (hm : ∀ t, Measurable fun g => u g t)
    {S : Geometry → ℝ≥0} (hS : Measurable S) : Measurable fun g => u g (S g) := by
  have h : Measurable (Function.uncurry fun (s : ℝ≥0) (g : Geometry) => u g s) :=
    measurable_uncurry_of_continuous_of_measurable hc hm
  exact h.comp (hS.prodMk measurable_id)

/-- The probe seen in the half-plane. -/
def zq (q : ℂ) : ℂ := value (IGBlueprint.InverseOn (parentChart d0) half (pt q))

/-- The side of the cut, as a set of branches. -/
def SL (q : ℂ) : Set Geometry :=
  (⋃ m, {g | has m g ∧ (ends m g).2 = ct q g ∧
    Wn g (((ends m g).1 + ct q g) / 2) - Fn g (((ends m g).1 + ct q g) / 2) < 0}) ∪
  ({g | isPositiveBirth g (ct q g)}ᶜ ∩ ⋃ n, ({g | rationalTime n < ct q g} ∩
    {g | ∀ u : ℝ≥0, rationalTime n < u → u < ct q g → (fwdMap (Wr g) u (zq q)).re < 0}))

theorem SL_null (q : ℂ) (μ : Measure Geometry) [SFinite μ] : NullMeasurableSet (SL q) μ := by
  have hS := ct_meas q
  refine NullMeasurableSet.union ?_ ((positive_meas hS).compl.nullMeasurableSet.inter
    (NullMeasurableSet.iUnion fun n => ?_))
  · refine (MeasurableSet.iUnion fun m => (has_meas m).inter
      ((measurableSet_eq_fun (ends_meas m).snd hS).inter ?_)).nullMeasurableSet
    have hT : Measurable fun g => ((ends m g).1 + ct q g) / 2 := ((ends_meas m).fst.add hS).div_const 2
    exact measurableSet_lt ((eval_meas Wn_cont Wn_meas hT).sub (eval_meas Fn_cont Fn_fixed hT)) measurable_const
  · refine (measurableSet_lt measurable_const hS).nullMeasurableSet.inter ?_
    refine null_forall μ (E := fun g u => rationalTime n < u → u < ct q g → (fwdMap (Wr g) u (zq q)).re < 0) ?_
    have hf : Measurable fun p : Geometry × ℝ≥0 => fwdMap (Wr p.1) p.2 (zq q) :=
      (InteractingSLE.Exist.StagedLaw.measurable_fwdMap_param (W := fun p : Geometry × ℝ≥0 => Wr p.1)
        (fun p => Wr_cont p.1) (fun t => (Wn_meas t.toNNReal).comp measurable_fst) (fun p => Wr_zero p.1)
        (τ := fun p : Geometry × ℝ≥0 => (p.2 : ℝ)) (measurable_coe_nnreal_real.comp measurable_snd) (fun p => p.2.coe_nonneg)
        (y := fun _ => zq q) measurable_const).1
    have h1 : MeasurableSet {p : Geometry × ℝ≥0 | rationalTime n < p.2} := measurableSet_lt measurable_const measurable_snd
    have h2 : MeasurableSet {p : Geometry × ℝ≥0 | p.2 < ct q p.1} := measurableSet_lt measurable_snd (hS.comp measurable_fst)
    have h3 : MeasurableSet {p : Geometry × ℝ≥0 | (fwdMap (Wr p.1) p.2 (zq q)).re < 0} :=
      measurableSet_lt (Complex.measurable_re.comp hf) measurable_const
    exact h1.imp (h2.imp h3)

theorem side_iff {g : Geometry} (hg : Gen g) (hF : Continuous g.force) (hU : Uq g) {q : ℂ}
    (hq : q ∈ IGBlueprint.D) (hs : 0 < ct q g) : birthSide d0 g q = true ↔ g ∈ SL q := by
  have e1 : (birthTime d0 g q).toNNReal = ct q g := by unfold ct; rw [BT_eq hg hq]
  have hW : Wn g = g.driver := Wn_eq hg.ok
  have hW' : (fun t : ℝ => g.driver t.toNNReal) = Wr g := by unfold Wr; rw [hW]
  unfold birthSide
  simp only [e1]
  by_cases hp : isPositiveBirth g (ct q g)
  · have hx : ∃ n a, g.excursion n = some (a, ct q g) := by
      obtain ⟨n, a, b, h, h'⟩ := hp
      exact ⟨n, a, h' ▸ h⟩
    rw [dite_eq_left hx, decide_eq_true_eq]
    have k := exc_iff.1 (S05.startOf_spec g hx)
    set a := S05.startOf g hx
    constructor
    · intro h
      refine Or.inl (mem_iUnion.2 ⟨Nat.find hx, k.1, k.2.2, ?_⟩)
      rw [hW, Fn_eq hF, k.2.1]; exact h
    · rintro (h | h)
      · obtain ⟨m, h1, h2, h3⟩ := mem_iUnion.1 h
        rw [hW, Fn_eq hF] at h3
        have : (ends (Nat.find hx) g).1 = (ends m g).1 :=
          hU _ _ k.1 h1 (by rw [k.2.2]; exact hs) (by rw [k.2.2, h2])
        rw [← this, k.2.1] at h3; exact h3
      · exact absurd hp h.1
  · have hx : ¬ ∃ n a, g.excursion n = some (a, ct q g) := fun ⟨n, a, h⟩ => hp ⟨n, a, _, h, rfl⟩
    rw [dite_eq_right hx, decide_eq_true_eq, hW']
    have e : (∀ᶠ u : ℝ in 𝓝[<] (ct q g : ℝ), (fwdMap (Wr g) u (zq q)).re < 0) ↔
        ∃ n, rationalTime n < ct q g ∧ ∀ u : ℝ≥0, rationalTime n < u → u < ct q g → (fwdMap (Wr g) u (zq q)).re < 0 := by
      constructor
      · intro h
        obtain ⟨l, hl, hl'⟩ := (mem_nhdsLT_iff_exists_Ioo_subset' (NNReal.coe_pos.2 hs)).1 h
        have hl2 : l.toNNReal < ct q g := by
          rw [← NNReal.coe_lt_coe, Real.coe_toNNReal']; exact max_lt hl (NNReal.coe_pos.2 hs)
        obtain ⟨n, hn⟩ := P105.rational_dense.exists_mem_open isOpen_Ioo (nonempty_Ioo.2 hl2)
        exact ⟨n, hn.2, fun u h1 h2 => hl' ⟨(Real.le_coe_toNNReal l).trans_lt
          (NNReal.coe_lt_coe.2 (hn.1.trans h1)), NNReal.coe_lt_coe.2 h2⟩⟩
      · rintro ⟨n, h1, h2⟩
        refine mem_of_superset (Ioo_mem_nhdsLT (NNReal.coe_lt_coe.2 h1)) fun u hu => ?_
        have hu0 : 0 ≤ u := (NNReal.coe_nonneg _).trans hu.1.le
        exact h2 ⟨u, hu0⟩ hu.1 hu.2
    refine e.trans ?_
    constructor
    · rintro ⟨n, h1, h2⟩
      exact Or.inr ⟨hp, mem_iUnion.2 ⟨n, h1, h2⟩⟩
    · rintro (h | h)
      · obtain ⟨m, h1, h2, -⟩ := mem_iUnion.1 h
        exact absurd ((positive_iff g _).2 ⟨m, h1, h2⟩) hp
      · obtain ⟨n, h1, h2⟩ := mem_iUnion.1 h.2
        exact ⟨n, h1, h2⟩

end CriticalFK.P106
