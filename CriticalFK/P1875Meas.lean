import CriticalFK.P1875Fit

/-! P1875: the relation `Good` is Borel in the local field, the profiles and the datum. -/
noncomputable section
open Set MeasureTheory ProbabilityTheory Filter Topology IGBlueprint
open scoped ENNReal NNReal Classical
namespace CriticalFK.P1875
open I01 P567 P1465

theorem imp_meas {α : Type*} [MeasurableSpace α] {A B : α → Prop} (hA : MeasurableSet {x | A x})
    (hB : MeasurableSet {x | B x}) : MeasurableSet {x | A x → B x} := by
  have h : {x | A x → B x} = {x | A x}ᶜ ∪ {x | B x} := by ext x; exact imp_iff_not_or
  rw [h]; exact hA.compl.union hB

variable {X : Type*} [MeasurableSpace X]

attribute [local irreducible] ld mv plc cellWin

theorem region_meas (t : ℝ) (c : RegionCode) {g : X → ℂ} (hg : Measurable g) :
    MeasurableSet {q | pt (mv 10 t (g q)) ∈ region c 0} :=
  ((mv_continuous 10 t).measurable.comp hg) ((P571.region_open c 0).preimage OnePoint.continuous_coe).measurableSet

theorem cert_meas (t : ℝ) (C : Set ℂ) {y : X → ℕ → ℝ≥0∞} {P Q : X → ℂ} {T : X → ℝ≥0} (hy : Measurable y) (hP : Measurable P)
    (hQ : Measurable Q) (hT : Measurable T) : MeasurableSet {q | Cert 10 t (y q) C (P q) (Q q) (T q)} := by
  unfold Cert
  rw [ofPred_forall]
  refine .iInter fun c => imp_meas (.const _) (imp_meas (region_meas t _ hP) (imp_meas (region_meas t _ hQ)
    (imp_meas (.const _) ?_)))
  exact measurableSet_le ((measurable_pi_apply _).comp hy) hT.coe_nnreal_ennreal

theorem fits_meas {r : CapShape} {C : Fin r.bins → Set ℂ} (hC : ∀ k, IsCompact (C k)) {S : Fin r.bins → Fin 2 → Set ℂ}
    (hS : ∀ k j, (S k j).Countable) (c₁ : ℝ≥0) (a A e : ℝ) {δ : X → Piece r.bins → ℂ → ℂ → ℝ≥0∞}
    (hδ : ∀ i {g h : X → ℂ}, Measurable g → Measurable h → Measurable fun q => δ q i (g q) (h q)) (k : Fin r.bins)
    {P Q : X → ℂ} {T : X → ℝ≥0} (hP : Measurable P) (hQ : Measurable Q) (hT : Measurable T) :
    MeasurableSet {q | Fits r C S c₁ a A e (δ q) k (P q) (Q q) (T q)} := by
  have hB := hδ (.inl ()) hP hQ
  have m1 : MeasurableSet {q | P q ∈ Metric.ball (r.tip k 0) r.rad ∧ Q q ∈ Metric.ball (r.tip k 1) r.rad} :=
    (hP Metric.isOpen_ball.measurableSet).inter (hQ Metric.isOpen_ball.measurableSet)
  have m2 : MeasurableSet {q | P q ∈ C k ∧ Q q ∈ C k} := (hP (hC k).measurableSet).inter (hQ (hC k).measurableSet)
  have m3 : MeasurableSet {q | ENNReal.ofReal a ≤ δ q (.inl ()) (P q) (Q q)} := measurableSet_le measurable_const hB
  have m4 : MeasurableSet {q | δ q (.inl ()) (P q) (Q q) ≤ ENNReal.ofReal A} := measurableSet_le hB measurable_const
  have m5 : MeasurableSet {q | δ q (.inr (.inl k)) (P q) (Q q) ≤ ENNReal.ofReal r.corridor} :=
    measurableSet_le (hδ _ hP hQ) measurable_const
  have m6 : MeasurableSet {q | ∀ j, ∀ w ∈ S k j, δ q (.inr (.inr (k, j))) w (![P q, Q q] j) ≤ ENNReal.ofReal e} := by
    rw [ofPred_forall]
    refine .iInter fun j => ?_
    have hv : Measurable fun q => ![P q, Q q] j := by
      fin_cases j
      · exact hP
      · exact hQ
    have h : {q | ∀ w ∈ S k j, δ q (.inr (.inr (k, j))) w (![P q, Q q] j) ≤ ENNReal.ofReal e} =
        ⋂ w ∈ S k j, {q | δ q (.inr (.inr (k, j))) w (![P q, Q q] j) ≤ ENNReal.ofReal e} := by
      ext q; simp only [mem_iInter]; rfl
    rw [h]
    exact .biInter (hS k j) fun w _ => measurableSet_le (hδ _ measurable_const hv) measurable_const
  have m7 : MeasurableSet {q | (T q : ℝ≥0∞) ≤ c₁ * δ q (.inl ()) (P q) (Q q)} :=
    measurableSet_le hT.coe_nnreal_ennreal (hB.const_mul _)
  exact m1.inter (m2.inter (m3.inter (m4.inter (m5.inter (m6.inter m7)))))

/-- One bin. -/
theorem good_bin {ξ : Ioi (0:ℝ)} {D : ST2.DGMetric} (hD : ST2.IsCriticalDG ξ D) {r : CapShape}
    {C : Fin r.bins → Set ℂ} (hC : ∀ k, IsCompact (C k)) {S : Fin r.bins → Fin 2 → Set ℂ} (hS : ∀ k j, (S k j).Countable)
    (c₁ : ℝ≥0) (a A e t : ℝ) {W : Window} (hW : ∀ i, plc 10 t (cellWin r i) ≤ W) (k : Fin r.bins) {f : X → Fld W}
    {y : X → ℕ → ℝ≥0∞} {P Q : X → ℂ} {T : X → ℝ≥0} (hf : Measurable f) (hy : Measurable y) (hP : Measurable P)
    (hQ : Measurable Q) (hT : Measurable T) :
    MeasurableSet {q | Good ξ D r C S c₁ a A e t (f q) (y q) (k, P q, Q q, T q)} := by
  have hm : Measurable (mv 10 t) := (mv_continuous 10 t).measurable
  have hδ : ∀ (i : Piece r.bins) {g h : X → ℂ}, Measurable g → Measurable h →
      Measurable fun q => ld ξ D (plc 10 t (cellWin r i)) (f q) (mv 10 t (g q)) (mv 10 t (h q)) := by
    intro i g h hg hh
    have h1 : Measurable fun q => (f q, (mv 10 t (g q), mv 10 t (h q))) := hf.prodMk ((hm.comp hg).prodMk (hm.comp hh))
    exact (ld_measurable hD (hW i)).comp h1
  have m1 := fits_meas hC hS c₁ a A e (δ := fun q i u w => ld ξ D (plc 10 t (cellWin r i)) (f q) (mv 10 t u) (mv 10 t w)) hδ k hP hQ hT
  have m2 := cert_meas t (C k) hy hP hQ hT
  exact m1.inter m2

theorem good_measurable {ξ : Ioi (0:ℝ)} {D : ST2.DGMetric} (hD : ST2.IsCriticalDG ξ D) {r : CapShape}
    {C : Fin r.bins → Set ℂ} (hC : ∀ k, IsCompact (C k)) {S : Fin r.bins → Fin 2 → Set ℂ} (hS : ∀ k j, (S k j).Countable)
    (c₁ : ℝ≥0) (a A e t : ℝ) {W : Window} (hW : ∀ i, plc 10 t (cellWin r i) ≤ W) {f : X → Fld W} {y : X → ℕ → ℝ≥0∞}
    {v : X → Datum r.bins} (hf : Measurable f) (hy : Measurable y) (hv : Measurable v) :
    MeasurableSet {q | Good ξ D r C S c₁ a A e t (f q) (y q) (v q)} := by
  have h1 (k : Fin r.bins) := good_bin hD hC hS c₁ a A e t hW k hf hy hv.snd.fst hv.snd.snd.fst hv.snd.snd.snd
  have h2 (k : Fin r.bins) : MeasurableSet {q | (v q).1 = k} := hv.fst (measurableSet_singleton k)
  refine (MeasurableSet.iUnion fun k => (h2 k).inter (h1 k)).congr ?_
  ext q
  rw [mem_iUnion]
  constructor
  · rintro ⟨k, hk, h⟩
    obtain rfl : (v q).1 = k := hk
    exact h
  · exact fun h => ⟨(v q).1, rfl, h⟩

end CriticalFK.P1875
