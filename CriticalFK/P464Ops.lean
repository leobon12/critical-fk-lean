import CriticalFK.P464Glue
import CriticalFK.P201Disj
import CriticalFK.P201RgnOps

/-! P464, `Q13_grid`, 10: **operations on splittings**: change of data by a constant and by the sign; the trivial splitting; the trees of P201 as
splittings; a splitting with constant data is a region in the sense of P25. -/
set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology Metric TopologicalSpace IGBlueprint
open IGBlueprint.Lib CriticalFK.P25
open QuantumZipper (zeroGFFTestCov)
open scoped ENNReal ComplexConjugate
namespace CriticalFK.P464

section
variable {X ι : Type} [MeasurableSpace X] [StandardBorelSpace X] [Countable ι] {μ : Measure X} {A : ι → Set X} {F : ι → X → ℂ → ℂ}
  {u : ι → ℂ → ℝ} {u0 : ℂ → ℝ} {B : ℝ}

/-- The cells fill almost all of the half-plane. -/
theorem Cut.full (h : Cut μ A F u u0 B) : ∀ᵐ x ∂μ, volume (H \ rgn A F x) = 0 := by
  have := h.prob
  have hm : MeasurableSet {q : X × ℂ | q.2 ∈ H → q.2 ∈ rgn A F q.1} := by
    have h1 : MeasurableSet {q : X × ℂ | q.2 ∈ rgn A F q.1} := by
      have e : {q : X × ℂ | q.2 ∈ rgn A F q.1} = ⋃ i, {q : X × ℂ | q.2 ∈ cel A F q.1 i} := by
        ext q; simp only [rgn, mem_ofPred_eq, mem_iUnion]
      rw [e]; exact MeasurableSet.iUnion fun i => h.toCls.mcel i
    have e : {q : X × ℂ | q.2 ∈ H → q.2 ∈ rgn A F q.1} = (Prod.snd ⁻¹' H)ᶜ ∪ {q : X × ℂ | q.2 ∈ rgn A F q.1} := by
      ext q; simp only [mem_ofPred_eq, mem_union, mem_compl_iff, mem_preimage, imp_iff_not_or]
    rw [e]
    exact (measurable_snd QuantumZipper.isOpen_H.measurableSet).compl.union h1
  have h1 : ∀ᵐ z : ℂ, ∀ᵐ x ∂μ, z ∈ H → z ∈ rgn A F x := ae_of_all _ fun z => by
    by_cases hz : z ∈ H
    · filter_upwards [h.hit z hz] with ω hω _ using hω
    · exact ae_of_all _ fun ω hz' => absurd hz' hz
  have h2 := (Measure.ae_ae_comm (μ := μ) (ν := (volume : Measure ℂ)) (p := fun x z => z ∈ H → z ∈ rgn A F x) hm).2 h1
  filter_upwards [h2] with ω hω
  rw [measure_eq_zero_iff_ae_notMem]
  filter_upwards [hω] with z hz hz' using hz'.2 (hz hz'.1)

/-- A constant which is added to the data. -/
theorem gc_add {D : Set ℂ} (hD : IsOpen D) (hDH : D ⊆ H) (hf : volume (H \ D) = 0) {m m' : ℂ → ℝ} {c : ℝ} (hm : ∀ z ∈ D, m' z = m z + c)
    (Φ : HTest) (hi : IntegrableOn (fun z => m z * Φ z) D) :
    gc D m' Φ = Complex.exp (Complex.I * ((c * ∫ z, Φ z : ℝ) : ℂ)) * gc D m Φ := by
  have hΦ : Integrable fun z => Φ z := Φ.continuous.integrable_of_hasCompactSupport Φ.hasCompactSupport
  have h1 : ∫ z in D, Φ z = ∫ z, Φ z := by
    refine setIntegral_eq_integral_of_ae_compl_eq_zero ?_
    filter_upwards [measure_eq_zero_iff_ae_notMem.1 hf] with z hz hzD
    exact image_eq_zero_of_notMem_tsupport fun h => hz ⟨Φ.tsupport_subset h, hzD⟩
  have h2 : ∫ z in D, m' z * Φ z = (∫ z in D, m z * Φ z) + c * ∫ z, Φ z := by
    rw [setIntegral_congr_fun hD.measurableSet fun z hz => show m' z * Φ z = m z * Φ z + c * Φ z by rw [hm z hz]; ring,
      integral_add hi (hΦ.integrableOn.const_mul c), integral_const_mul, h1]
  unfold gc
  rw [h2, ← Complex.exp_add]
  congr 1; push_cast; ring

/-- **Adding a constant to all data.** -/
theorem Cut.shift (h : Cut μ A F u u0 B) (c : ℝ) {u' : ι → ℂ → ℝ} {u0' : ℂ → ℝ} {B' : ℝ} (hu : ∀ i z, u' i z = u i z + c) (hu0 : ∀ z, u0' z = u0 z + c)
    (hB : ∀ i, ∀ z ∈ H, |u' i z| ≤ B') (hB0 : ∀ z ∈ H, |u0' z| ≤ B') : Cut μ A F u' u0' B' := by
  have hc : Cls A F u' B' := ⟨h.mA, h.wk, h.mF, h.dj, fun i => by rw [funext (hu i)]; exact (h.mu i).add_const c, hB,
    (abs_nonneg _).trans (hB0 Complex.I (show 0 < Complex.I.im by simp))⟩
  have hv : ∀ x, ∀ z ∈ rgn A F x, val A F u' x z = val A F u x z + c := fun x z hz => by
    obtain ⟨i, hi⟩ := mem_iUnion.1 hz
    rw [hc.val_eq hi, h.toCls.val_eq hi, hu]
  refine { hc with prob := h.prob, mu0 := by rw [funext hu0]; exact h.mu0.add_const c, bu0 := hB0, hit := h.hit, id := fun Φ => ?_ }
  have h0 : gc H u0' Φ = Complex.exp (Complex.I * ((c * ∫ z, Φ z : ℝ) : ℂ)) * gc H u0 Φ :=
    gc_add QuantumZipper.isOpen_H subset_rfl ((congrArg volume (Set.sdiff_self : H \ H = ∅)).trans measure_empty) (fun z _ => hu0 z) Φ (by
      have h1 : IntegrableOn (fun z => u0 z * Φ z) H := by
        refine Integrable.bdd_mul (c := B) (Φ.continuous.integrable_of_hasCompactSupport Φ.hasCompactSupport).integrableOn
          h.mu0.aestronglyMeasurable ?_
        filter_upwards [ae_restrict_mem QuantumZipper.isOpen_H.measurableSet] with z hz using h.bu0 z hz
      exact h1)
  rw [h0, ← h.id Φ, ← integral_const_mul]
  refine integral_congr_ae ?_
  filter_upwards [h.full] with x hx
  exact gc_add (h.op x) (h.sub x) hx (hv x) Φ (h.toCls.intg (fun x => h.toCls.mval.comp measurable_prodMk_left) x Φ _)

/-- **The other sign.** -/
theorem Cut.neg (h : Cut μ A F u u0 B) {u' : ι → ℂ → ℝ} {u0' : ℂ → ℝ} (hu : ∀ i z, u' i z = -u i z) (hu0 : ∀ z, u0' z = -u0 z) :
    Cut μ A F u' u0' B := by
  have hc : Cls A F u' B := ⟨h.mA, h.wk, h.mF, h.dj, fun i => by rw [funext (hu i)]; exact (h.mu i).neg,
    fun i z hz => by rw [hu, abs_neg]; exact h.bu i z hz, h.B0⟩
  have hv : ∀ x, ∀ z ∈ rgn A F x, val A F u' x z = -val A F u x z := fun x z hz => by
    obtain ⟨i, hi⟩ := mem_iUnion.1 hz
    rw [hc.val_eq hi, h.toCls.val_eq hi, hu]
  refine { hc with prob := h.prob, mu0 := by rw [funext hu0]; exact h.mu0.neg, bu0 := fun z hz => by rw [hu0, abs_neg]; exact h.bu0 z hz, hit := h.hit, id := fun Φ => ?_ }
  rw [funext hu0, P201.gc_neg, ← h.id Φ, ← integral_conj]
  refine integral_congr_ae (ae_of_all _ fun x => ?_)
  show _ = conj (gc (rgn A F x) (val A F u x) Φ)
  rw [← P201.gc_neg]
  exact gc_congr (h.op x) (hv x) Φ

/-- Data which agree in the half-plane. -/
theorem Cut.congr0 (h : Cut μ A F u u0 B) {u0' : ℂ → ℝ} (hm : Measurable u0') (h0 : ∀ z ∈ H, u0' z = u0 z) : Cut μ A F u u0' B :=
  { h with mu0 := hm, bu0 := fun z hz => by rw [h0 z hz]; exact h.bu0 z hz, id := fun Φ =>
      (h.id Φ).trans (gc_congr QuantumZipper.isOpen_H (fun z hz => (h0 z hz).symm) Φ) }

/-- A larger bound. -/
theorem Cut.mono (h : Cut μ A F u u0 B) {B' : ℝ} (hB : B ≤ B') : Cut μ A F u u0 B' :=
  { h with bu := fun i z hz => (h.bu i z hz).trans hB, B0 := h.B0.trans hB, bu0 := fun z hz => (h.bu0 z hz).trans hB }

/-- **A splitting with the final data `-a` and `b` is a region.** -/
theorem Cut.rgn {a b : ℝ} {t : ι → ℝ} (h : Cut μ A F (fun i _ => t i) (fun _ => 0) B) (ht : ∀ i, (∃ x, x ∈ A i) → t i = -a ∨ t i = b)
    (hni : ∀ᵐ x ∂μ, NI H (rgn A F x)) : Rgn μ a b (P464.rgn A F) (val A F fun i _ => t i) where
  op := h.op
  sub := h.sub
  comp _ hK := h.toCls.comp hK
  mm := h.toCls.mval
  bd := ⟨B, h.toCls.val_le⟩
  two x z hz := by
    obtain ⟨i, hi⟩ := mem_iUnion.1 hz
    rw [h.toCls.val_eq hi]; exact ht i ⟨x, hi.1⟩
  lc x z hz := by
    obtain ⟨i, hi⟩ := mem_iUnion.1 hz
    refine ContinuousAt.continuousWithinAt ?_
    refine (continuousAt_const (y := t i)).congr ?_
    filter_upwards [(h.toCls.cel_open x i).mem_nhds hi] with w hw using (h.toCls.val_eq hw).symm
  full := h.full
  ni := hni
  mgc := h.toCls.mgc
  id Φ := h.id Φ

end

/-- The trivial splitting. -/
theorem triv_cut {u : ℂ → ℝ} {B : ℝ} (hu : Measurable u) (hB : ∀ z ∈ H, |u z| ≤ B) :
    Cut (X := Unit) (ι := Unit) (Measure.dirac ()) (fun _ => univ) (fun _ _ z => z) (fun _ => u) u B := by
  have hc : Cls (X := Unit) (ι := Unit) (fun _ => univ) (fun _ _ z => z) (fun _ => u) B :=
    ⟨fun _ => MeasurableSet.univ, fun _ _ => wk_id, fun _ _ _ => measurable_const, fun _ i j h => absurd rfl h, fun _ => hu, fun _ => hB,
      (abs_nonneg _).trans (hB Complex.I (show 0 < Complex.I.im by simp))⟩
  have hr : ∀ x, rgn (X := Unit) (ι := Unit) (fun _ => univ) (fun _ _ z => z) x = H := fun x => by
    ext z
    constructor
    · intro hz; obtain ⟨i, hi⟩ := mem_iUnion.1 hz; exact Vw_id ▸ hi.2
    · intro hz; exact mem_iUnion.2 ⟨(), mem_univ _, Vw_id.symm ▸ hz⟩
  refine { hc with prob := inferInstance, mu0 := hu, bu0 := hB, hit := fun z hz => ae_of_all _ fun x => by rw [hr]; exact hz, id := fun Φ => ?_ }
  rw [integral_dirac, hr]
  refine gc_congr QuantumZipper.isOpen_H (fun z hz => ?_) Φ
  have hz' : z ∈ cel (X := Unit) (ι := Unit) (fun _ => univ) (fun _ _ z => z) () () := ⟨mem_univ _, Vw_id.symm ▸ hz⟩
  rw [hc.val_eq hz']
  congr 1; exact wk_id.iv_co hz

/-! ### Trees -/

section Tree
open CriticalFK.P201
variable {p : Ps} {t : Ty}

/-- The final nodes exist. -/
def tA (p : Ps) (t : Ty) (ν : Nd) : Set Om := {ω | (Ts p t).bd (Typed.Nf p (tyT p t) 0) ω ν}

/-- The charts of the nodes. -/
def tF (p : Ps) (t : Ty) (ν : Nd) (ω : Om) : ℂ → ℂ := localCoord ((Ts p t).ch ν ω)

theorem tA_leaf {ν : Nd} {ω : Om} (h : ω ∈ tA p t ν) : p.Leaf (tyT p t ν) := (not_not.1 h.1.2).2

theorem yl_leaf {τ : Ty} (h : p.Leaf τ) : p.yl τ = (τ.x, τ.x) := by
  obtain ⟨k, x⟩ := τ
  obtain rfl : k = .P := h.1
  rfl

/-- **The tree of P201 is a splitting.** -/
theorem tree_cut (ht : p.Vt t) : Cut (Ts p t).P (tA p t) (tF p t) (fun ν _ => (tyT p t ν).x) (two (p.yl t).1 (p.yl t).2) (max p.a p.b) := by
  have h := Ts_ok ht
  have hT := Ts_typed ht
  have hx : ∀ ν, |(tyT p t ν).x| ≤ max p.a p.b := fun ν => by
    have := (tyT_vt ht ν).abs
    rcases e : tyT p t ν with ⟨k, x⟩
    rw [e] at this
    rcases k
    · exact this.1
    · exact this.1
    · exact this.1
    · exact this.2
    · exact this.2
  have hc : Cls (tA p t) (tF p t) (fun ν _ => (tyT p t ν).x) (max p.a p.b) :=
    { mA := fun ν => (MeasurableSet.const _).inter (h.mex ν)
      wk := fun ν ω => wk_gd (h.gd ν ω)
      mF := fun ν z hz => Lib.N34_4.OfChordMeas.measurable_value.comp (h.mch ν z hz)
      dj := fun ω ν ν' hne h1 h2 => disjoint_left.2 fun z hz hz' => hne (h.bd_eq h1 h2 hz hz')
      mu := fun _ => measurable_const
      bu := fun ν _ _ => hx ν
      B0 := p.ha.le.trans (le_max_left _ _) }
  have hr : ∀ ω, rgn (tA p t) (tF p t) ω = (Ts p t).rg (Typed.Nf p (tyT p t) 0) ω := fun ω => by
    ext z; simp only [rgn, cel, Tr.rg, mem_iUnion, mem_ofPred_eq, exists_prop]; rfl
  refine { hc with prob := h.prob, mu0 := ?_, bu0 := ?_, hit := fun z hz => ?_, id := fun Φ => ?_ }
  · unfold two; exact ((Complex.measurable_arg.const_mul _).add_const _)
  · intro z hz
    have h1 := (tyT_vt ht []).abs
    exact abs_le.2 (two_mem hz (abs_le.1 h1.1) (abs_le.1 h1.2))
  · filter_upwards [hT.ae_rg h hz] with ω hω
    rw [hr]; exact hω
  · have hvl : ∀ {ω ν}, ω ∈ tA p t ν → (Ts p t).vl ν = ((tyT p t ν).x, (tyT p t ν).x) := fun {ω ν} hν => by
      rw [Ts_vl]; exact yl_leaf (tA_leaf hν)
    have h1 := hT.id h Φ
    have h2 : ∀ ω, Complex.exp (∑' ν, (Ts p t).term Φ (Typed.Nf p (tyT p t) 0) ω ν) =
        gc (rgn (tA p t) (tF p t) ω) (val (tA p t) (tF p t) (fun ν _ => (tyT p t ν).x) ω) Φ := fun ω => by
      rw [h.sum_eq (A := Typed.Nf p (tyT p t) 0) (ω := ω) (fun ν hν => by rw [hvl hν]) Φ, hr]
      refine gc_congr (h.rg_open _ ω) (fun z hz => ?_) Φ
      obtain ⟨ν, hν, hz'⟩ := h.mem_cl hz
      have hz2 : z ∈ cel (tA p t) (tF p t) ω ν := ⟨hν, by rw [Tr.cl_eq hν] at hz'; exact hz'⟩
      rw [h.vf_eq hz', hvl hν, hc.val_eq hz2]
    simp only [h2] at h1
    rw [h1, exp_ee, V_id]
    refine gc_congr QuantumZipper.isOpen_H (fun z hz => ?_) Φ
    show two _ _ (iv id z) = _
    congr 1
    have := gd_id.injOn.leftInvOn_invFunOn (x := z) hz
    exact this

end Tree

end CriticalFK.P464
