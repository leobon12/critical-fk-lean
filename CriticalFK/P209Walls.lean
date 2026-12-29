import CriticalFK.P209Piece
import CriticalFK.P209Same
import CriticalFK.P209Exhaust
import CriticalFK.P209LiftLoc

/-! P209: the exhaustion principle summed over the walls. The outside of the window `q k x` sees the
wall, the sets `A₀`, `A` and the value `L`; then the self pairing over `A₀` gives the mean over `A`. -/
set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology
open IGBlueprint hiding Wall
open LQGMetric
open scoped ENNReal ComplexConjugate Classical

namespace CriticalFK.P209
open S10

/-- The lift at the `n`th wall. -/
def lf (p : Bool) (x : AuxiliaryField × ℕ) : PlaneField := liftAtWall x.1 (wl p x)

theorem lf_aem (hb : U6_1b) (hh : U6_1h) (p : Bool) : AEMeasurable (lf p) (ct.restrict (On p)) :=
  (transfer hb hh p (f := liftAtWall) (fun J _ _ h => P208.sameWall_liftAtWall h J) (P205.wall_lift_aem hb p)).1

/-- What the outside of the windows sees. -/
structure Stay {ι : Type} (p : Bool) (U : ι → Window) (G : Set AuxiliaryField)
    (A₀ A : Set (AuxiliaryField × ℕ)) (L : AuxiliaryField × ℕ → ℂ) (q : ℕ → AuxiliaryField × ℕ → ι) : Prop where
  inside : ∀ k, ∀ x ∈ A₀, x.1 ∈ G → (wl p x).loop.trace ⊆ onSphere (U (q k x))
  stay : ∀ k, ∀ J ∈ G, ∀ J' ∈ G, ∀ n n', (J, n) ∈ A₀ → (J', n') ∈ On p →
    SameWall (wl p (J, n)) (wl p (J', n')) →
    localField (U (q k (J, n))) J = localField (U (q k (J, n))) J' →
      (J', n') ∈ A₀ ∧ q k (J', n') = q k (J, n) ∧ L (J', n') = L (J, n) ∧ ((J', n') ∈ A ↔ (J, n) ∈ A)

variable {ι : Type} [Countable ι] {p : Bool} {B U : ι → Window}

theorem walls_exhaustion (hb : U6_1b) (hh : U6_1h) (hB : ∀ i, ZBAdmissible (B i))
    (hBU : ∀ i, Disjoint (closure (points (B i))) (points (U i))) (hU : ∀ i, (points (U i)).Nonempty)
    {G : Set AuxiliaryField} (hG : ∀ᵐ J ∂auxiliaryLaw, J ∈ G) (hval : ∀ J ∈ G, ValidSystem p (walls p J))
    (hlift : ∀ J ∈ G, ∀ W, Occurs (walls p J) W → LiftAtWall J W (liftAtWall J W))
    (hsame : ∀ i, ∀ J ∈ G, ∀ J' ∈ G, localField (U i) J = localField (U i) J' →
      SameIn (onSphere (U i)) (walls p J) (walls p J'))
    {A₀ A : Set (AuxiliaryField × ℕ)} (hA₀ : NullMeasurableSet A₀ ct) (hA : NullMeasurableSet A ct)
    (hsub : A ⊆ A₀) (hon : A₀ ⊆ On p) (hfin : ct A₀ < ∞)
    {L : AuxiliaryField × ℕ → ℂ} (hL : AEMeasurable L (ct.restrict A₀)) (hL1 : ∀ x, ‖L x‖ ≤ 1)
    {q : ℕ → AuxiliaryField × ℕ → ι} (hq : ∀ k i, NullMeasurableSet {x | x ∈ A₀ ∧ q k x = i} ct)
    (hst : Stay p U G A₀ A L q) (φ : PlaneTest)
    (hvar : ∀ᵐ x ∂ct, x ∈ A₀ →
      Tendsto (fun k => Real.exp (-(cutVar (B (q k x)) φ) / 2)) atTop (𝓝 ‖L x‖))
    (hself : ∫ x in A₀, cis (lf p x φ) * conj (L x) ∂ct = ((∫ x in A₀, ‖L x‖ ^ 2 ∂ct : ℝ) : ℂ)) :
    ∫ x in A, cis (lf p x φ) ∂ct = ∫ x in A, L x ∂ct := by
  set μ := ct.restrict A₀ with hμ
  have hfinμ : IsFiniteMeasure μ := ⟨by rwa [hμ, Measure.restrict_apply_univ]⟩
  have hℓ : AEMeasurable (lf p) μ := (lf_aem hb hh p).mono_measure (Measure.restrict_mono_set _ hon)
  have mφ : Measurable fun h : PlaneField => cis (h φ) := measurable_cis.comp (GFFInv.measurable_pair φ)
  have hZ : AEMeasurable (fun x => cis (lf p x φ)) μ := mφ.comp_aemeasurable hℓ
  have hAμ : NullMeasurableSet A μ := hA.mono_ac Measure.restrict_le_self.absolutelyContinuous
  have hmem : ∀ᵐ x ∂μ, x ∈ A₀ := (ae_restrict_iff'₀ hA₀).2 (ae_of_all _ fun _ h => h)
  have hqμ : ∀ k i, NullMeasurableSet {x | q k x = i} μ := fun k i => by
    refine ((hq k i).mono_ac Measure.restrict_le_self.absolutelyContinuous).congr ?_
    exact eventuallyEqSet_iff.2 (hmem.mono fun x hx => ⟨fun h => h.2, fun h => ⟨hx, h⟩⟩)
  have hem : ∀ k, AEMeasurable (fun x => Real.exp (-(cutVar (B (q k x)) φ) / 2)) μ := by
    intro k
    let : MeasurableSpace ι := ⊤
    have : AEMeasurable (q k) μ := by
      have : Nonempty ι := ⟨q 0 (Classical.choice (by infer_instance), 0)⟩
      refine NullMeasurable.aemeasurable fun S _ => ?_
      rw [← biUnion_of_singleton S, preimage_iUnion₂]
      exact NullMeasurableSet.biUnion S.to_countable fun i _ => hqμ k i
    exact (measurable_from_top (f := fun i => Real.exp (-(cutVar (B i) φ) / 2))).comp_aemeasurable this
  have hv0 : ∀ i, Real.exp (-(cutVar (B i) φ) / 2) ≤ 1 := fun i => by
    rw [Real.exp_le_one_iff]
    have := cutVar_nonneg (hB i) (hBU i) (hU i) φ
    linarith
  have hAA : μ.restrict A = ct.restrict A := by
    rw [hμ, Measure.restrict_restrict₀ hAμ, inter_eq_left.2 hsub]
  have main := exhaustion (μ := μ) (Z := fun x => cis (lf p x φ)) (L := L) (A₀ := univ) (A := A)
    (e := fun k x => Real.exp (-(cutVar (B (q k x)) φ) / 2)) hZ.aestronglyMeasurable hL.aestronglyMeasurable
    (ae_of_all _ fun x => (norm_cis _).le) (ae_of_all _ hL1) nullMeasurableSet_univ hAμ (subset_univ _)
    (fun k => (hem k).aestronglyMeasurable) (fun k => ae_of_all _ fun x => by
      rw [abs_of_nonneg (Real.exp_nonneg _)]; exact hv0 _)
    ((ae_restrict_iff'₀ hA₀).2 (hvar.mono fun x hx h _ => hx h))
    (by rw [Measure.restrict_univ]; exact hself) ?_
  · rwa [hAA] at main
  intro k z
  rw [Measure.restrict_univ]
  let F : AuxiliaryField × ℕ → ℂ := fun x => conj (L x) + z * A.indicator 1 x
  have hF : AEMeasurable F μ :=
    ((Complex.continuous_conj.comp_aestronglyMeasurable hL.aestronglyMeasurable).add
      (((aestronglyMeasurable_const (b := (1 : ℂ))).indicator₀ hAμ).const_mul z)).aemeasurable
  have hFb : ∀ x, ‖F x‖ ≤ 1 + ‖z‖ := fun x => by
    refine (norm_add_le _ _).trans (add_le_add (by rw [RCLike.norm_conj]; exact hL1 x) ?_)
    rw [norm_mul]
    refine mul_le_of_le_one_right (norm_nonneg _) ?_
    by_cases h : x ∈ A <;> simp [h]
  -- the pieces: the window and the name of the wall
  let s : ι × ℕ → Set (AuxiliaryField × ℕ) := fun i => {x | x ∈ A₀ ∧ q k x = i.1} ∩ {x | Nf p (U i.1) i.2 x}
  have hs : ∀ i, NullMeasurableSet (s i) ct := fun i =>
    (hq k i.1).inter (measurableSet_nf hh p _ _).nullMeasurableSet
  have hsμ : ∀ i, NullMeasurableSet (s i) μ := fun i =>
    (hs i).mono_ac Measure.restrict_le_self.absolutelyContinuous
  have hsr : ∀ i, μ.restrict (s i) = ct.restrict (s i) := fun i => by
    rw [hμ, Measure.restrict_restrict₀ (hsμ i), inter_eq_left.2 (fun x hx => hx.1.1)]
  have hGx : ∀ᵐ x ∂ct, x.1 ∈ G := ae_ct.2 (hG.mono fun J h _ => h)
  have hsU : ∀ᵐ x ∂μ, x ∈ ⋃ i, s i := by
    refine (ae_restrict_iff'₀ hA₀).2 ?_
    filter_upwards [hGx] with x hx h0
    obtain ⟨a, ha⟩ := exists_nf (hval _ hx) (hon h0) (hst.inside k x h0 hx)
    exact mem_iUnion.2 ⟨(q k x, a), ⟨h0, rfl⟩, ha⟩
  have hsd : Pairwise (Function.onFun (AEDisjoint μ) s) := fun i j hij =>
    (disjoint_left.2 fun x h1 h2 => hij (by
      have e1 : i.1 = j.1 := h1.1.2.symm.trans h2.1.2
      have h1' : Nf p (U i.1) i.2 x := h1.2
      have h2' : Nf p (U j.1) j.2 x := h2.2
      rw [← e1] at h2'
      refine Prod.ext e1 ?_
      rcases lt_trichotomy i.2 j.2 with h | h | h
      · exact (h2'.2 _ h h1'.1).elim
      · exact h
      · exact (h1'.2 _ h h2'.1).elim)).aedisjoint
  have iZF : Integrable (fun x => cis (lf p x φ) * F x) μ :=
    Integrable.of_bound (hZ.mul hF).aestronglyMeasurable (1 + ‖z‖) (ae_of_all _ fun x => by
      rw [norm_mul, norm_cis, one_mul]; exact hFb x)
  have ieF : Integrable (fun x => Real.exp (-(cutVar (B (q k x)) φ) / 2) * ‖F x‖) μ :=
    Integrable.of_bound ((hem k).mul hF.norm).aestronglyMeasurable (1 + ‖z‖)
      (ae_of_all _ fun x => by
        rw [norm_mul, norm_norm, Real.norm_of_nonneg (Real.exp_nonneg _)]
        exact (mul_le_of_le_one_left (norm_nonneg _) (hv0 _)).trans (hFb x))
  have h1 := hasSum_integral_iUnion_ae hsμ hsd (f := fun x => cis (lf p x φ) * F x) iZF.integrableOn
  have h2 := hasSum_integral_iUnion_ae hsμ hsd
    (f := fun x => Real.exp (-(cutVar (B (q k x)) φ) / 2) * ‖F x‖) ieF.integrableOn
  rw [Measure.restrict_eq_self_of_ae_mem hsU] at h1 h2
  have hterm : ∀ i, ‖∫ x in s i, cis (lf p x φ) * F x ∂μ‖ ≤
      ∫ x in s i, Real.exp (-(cutVar (B (q k x)) φ) / 2) * ‖F x‖ ∂μ := by
    intro i
    have hsA : s i ⊆ A₀ := fun x hx => hx.1.1
    have key := piece_bound (hs i) (hB i.1) (hBU i.1) (hU i.1) ((measure_mono hsA).trans_lt hfin) hG
      (fun J _ n n' h h' => h'.2.1.2.2.2 n h.2.1.1 h.2.1.2.1 h.2.1.2.2.1)
      (F := F) (hF.mono_measure (Measure.restrict_mono_set _ hsA)) hFb
      (ℓ := lf p) (hℓ.mono_measure (Measure.restrict_mono_set _ hsA))
      (fun J hJ n hn => (hlift J hJ _ ⟨n, on_occurs (hon (hsA hn))⟩).1)
      (fun J hJ J' hJ' he n hn => by
        have hnA := hsA hn
        have hqi : q k (J, n) = i.1 := hn.1.2
        have h3 := hsame i.1 J hJ J' hJ' he
        obtain ⟨V, hV, hWV⟩ := h3.1 _ ⟨n, on_occurs (hon hnA)⟩ hn.2.1.2.1
        obtain ⟨n', hn', rfl⟩ := occurs_iff.1 hV
        obtain ⟨a1, a2, a3, a4⟩ := hst.stay k J hJ J' hJ' n n' hnA hn' hWV (by rw [hqi]; exact he)
        refine ⟨n', ⟨⟨a1, a2.trans hqi⟩, nf_keep (hval J hJ) (hval J' hJ') h3 hn' hWV hn.2⟩, ?_, ?_⟩
        · simp only [F]
          rw [a3]
          congr 2
          by_cases h : (J, n) ∈ A
          · rw [indicator_of_mem h, indicator_of_mem (a4.2 h)]; rfl
          · rw [indicator_of_notMem h, indicator_of_notMem (fun h' => h (a4.1 h'))]
        · have hWv : (wl p (J, n)).Valid := ((hval J hJ).1 _ ⟨n, on_occurs (hon hnA)⟩).1
          have l1 := hlift J hJ _ ⟨n, on_occurs (hon hnA)⟩
          have l2 := hlift J' hJ' _ ⟨n', on_occurs hn'⟩
          rw [← P208.sameWall_liftAtWall hWV] at l2
          have l3 : LiftAtWall J' (wl p (J, n)) (liftAtWall J' (wl p (J, n))) := by
            refine ⟨l2.1, fun s => ?_⟩
            rw [P208.sameWall_sideChart hWV, P208.sameWall_datum hWV]
            exact l2.2 s
          have l4 := lift_local hWv l1 l3 hn.2.1.2.1 he
          exact fun χ hχ => (l4 χ hχ).trans
            (congrArg (fun h : PlaneField => h χ) (P208.sameWall_liftAtWall hWV J'))) φ
    rw [hsr i]
    have e1 : ∫ x in s i, cis (lf p x φ) * F x ∂ct = ∫ x in s i, F x * cis (lf p x φ) ∂ct :=
      integral_congr_ae (ae_of_all _ fun x => mul_comm _ _)
    rw [e1]
    refine key.trans (le_of_eq ?_)
    rw [← integral_const_mul]
    refine setIntegral_congr_ae₀ (hs i) (ae_of_all _ fun x hx => ?_)
    rw [show q k x = i.1 from hx.1.2]
  rw [← h1.tsum_eq]
  refine (norm_tsum_le_tsum_norm (h2.summable.of_nonneg_of_le (fun _ => norm_nonneg _) hterm)).trans ?_
  rw [← h2.tsum_eq]
  exact (h2.summable.of_nonneg_of_le (fun _ => norm_nonneg _) hterm).tsum_le_tsum hterm h2.summable

end CriticalFK.P209
