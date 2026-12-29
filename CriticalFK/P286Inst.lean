import CriticalFK.P286Law
import CriticalFK.P286Green
import CriticalFK.P286Mark
import CriticalFK.P286Core

/-! P286, 14: the chain of disks with trunks is a `Walk`. -/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint MoT MoT.Anc MoT.Sk15 MoT.S15A4
open CriticalFK.S41 (NearBelow chainWeight beadWeight beadLaw chainLaw disksLaw trunkLaw)
open MoT.POIA (nexp nexp_add nexp_le_one measurable_nexp nexp_zero)
open scoped ENNReal NNReal Classical

namespace CriticalFK.P286

section Same
variable {X Y : Type} {r s : ℕ → Option X}

theorem same_bind (φ : X → Option Y) (h : Sk04.SamePoints r s) : Sk04.SamePoints (fun n => (r n).bind φ) (fun n => (s n).bind φ) := by
  obtain ⟨e, he⟩ := h
  have hv : ∀ n : {n // (r n).isSome}, r n.1 = s (e n).1 := fun n => by rw [← Option.some_get n.2, ← Option.some_get (e n).2, he n]
  have hv' : ∀ m : {m // (s m).isSome}, s m.1 = r (e.symm m).1 := fun m => by
    have := hv (e.symm m); rw [Equiv.apply_symm_apply] at this; exact this.symm
  have a : ∀ {t : ℕ → Option X} {n}, ((t n).bind φ).isSome → (t n).isSome := fun {t n} h => by
    cases h' : t n with
    | none => simp [h'] at h
    | some x => rfl
  refine ⟨⟨fun n => ⟨(e ⟨n.1, a n.2⟩).1, ?_⟩, fun m => ⟨(e.symm ⟨m.1, a m.2⟩).1, ?_⟩, fun n => ?_, fun m => ?_⟩, fun n => ?_⟩
  · have h1 := n.2; have h2 := hv ⟨n.1, a n.2⟩
    show ((s _).bind φ).isSome
    rw [← h2]; exact h1
  · have h1 := m.2; have h2 := hv' ⟨m.1, a m.2⟩
    show ((r _).bind φ).isSome
    rw [← h2]; exact h1
  · refine Subtype.ext ?_
    show (e.symm ⟨(e ⟨n.1, a n.2⟩).1, _⟩).1 = n.1
    rw [Subtype.coe_eta, Equiv.symm_apply_apply]
  · refine Subtype.ext ?_
    show (e ⟨(e.symm ⟨m.1, a m.2⟩).1, _⟩).1 = m.1
    rw [Subtype.coe_eta, Equiv.apply_symm_apply]
  · refine Option.some_injective _ ?_
    rw [Option.some_get, Option.some_get]
    show (r n.1).bind φ = (s (e ⟨n.1, a n.2⟩).1).bind φ
    rw [← hv ⟨n.1, a n.2⟩]

theorem inv_upTo {Z : Type} {Q : RawChain X → Z} (h : Inv Q) (u : ℝ) : Inv fun r => Q (Sk04.upTo u r) := fun _ _ hs => h _ _ (same_bind _ hs)
theorem inv_after {Z : Type} {Q : RawChain X → Z} (h : Inv Q) (u : ℝ) : Inv fun r => Q (Sk04.after u r) := fun _ _ hs => h _ _ (same_bind _ hs)

theorem upTo_upTo {u u' : ℝ} (h : u ≤ u') (r : RawChain X) : Sk04.upTo u (Sk04.upTo u' r) = Sk04.upTo u r := by
  funext n
  unfold Sk04.upTo
  cases r n with
  | none => rfl
  | some p =>
    simp only [Option.bind_some]
    by_cases h1 : p.1 ≤ u
    · simp [h1, h1.trans h]
    · by_cases h2 : p.1 ≤ u' <;> simp [h1, h2]

variable [MeasurableSpace X]

theorem meas_upTo (u : ℝ) : Measurable (Sk04.upTo u : RawChain X → RawChain X) := meas_upTo₂.comp (measurable_const.prodMk measurable_id)

theorem meas_after [Inhabited X] (u : ℝ) : Measurable (Sk04.after u : RawChain X → RawChain X) := by
  refine measurable_pi_iff.2 fun n => ?_
  have hm : Measurable fun p : ℝ × X => if u < p.1 then some (p.1 - u, p.2) else (none : Option (ℝ × X)) :=
    Measurable.ite (measurableSet_lt measurable_const measurable_fst)
      (measurable_some.comp ((measurable_fst.sub_const u).prodMk measurable_snd)) measurable_const
  have e : (fun r : RawChain X => Sk04.after u r n) = (fun o : Option (ℝ × X) => o.elim none fun p => if u < p.1 then some (p.1 - u, p.2) else none) ∘
      fun r => r n := by
    funext r; unfold Sk04.after; cases h : r n <;> simp [h]
  rw [e]
  exact (S04J0.measurable_elim none hm).comp (measurable_pi_apply n)
end Same

variable {γ : ℝ}

/-- The intensity of the decorated beads. -/
def nuD (γ : ℝ) : Measure (Dec hWin 1) := (beadLaw γ 2).prod (oneCurve (trunkLaw γ))

theorem sigma_nu (h : NearBelow γ) : SigmaFinite (nuD γ) := by
  have := P281.sigma_bead (drift_two (near h).1)
  have := trunk_prob h
  have : IsProbabilityMeasure (oneCurve (trunkLaw γ)) := MoT.S12N.prob_one
  unfold nuD; infer_instance

theorem std_dec : StandardBorelSpace (Dec hWin 1) := by
  have := P284.std_field
  show StandardBorelSpace (HField × (Fin 1 → Curve))
  infer_instance

/-- Functions of the points see a Poisson process of decorated beads. -/
theorem lint_disks [SigmaFinite (nuD γ)] (h : NearBelow γ) {Q : RawChain (Dec hWin 1) → ℝ≥0∞} (hQ : Measurable Q) (hi : Inv Q) :
    ∫⁻ r, Q r ∂disksLaw γ = ∫⁻ r, Q r ∂poissonSeq ((volume.restrict (Ioi (0 : ℝ))).prod (nuD γ)) := by
  have := P284.std_field
  have := P281.sigma_bead (drift_two (near h).1)
  have := trunk_prob h
  have : IsProbabilityMeasure (oneCurve (trunkLaw γ)) := MoT.S12N.prob_one
  have hm := marks_law (beadLaw γ 2) (oneCurve (trunkLaw γ)) hQ hi
  have mA := S15O1.measurable_attach (U := hWin) (n := 1)
  unfold disksLaw
  rw [chain_two, lintegral_map hQ mA]
  have e1 := lintegral_map (μ := (poissonSeq ((volume.restrict (Ioi (0 : ℝ))).prod (beadLaw γ 2))).prod
    (Measure.infinitePi fun _ : ℕ => oneCurve (trunkLaw γ))) (f := fun x : ℝ≥0∞ => x) measurable_id (hQ.comp mA)
  have e2 := lintegral_map (μ := poissonSeq ((volume.restrict (Ioi (0 : ℝ))).prod (nuD γ))) (f := fun x : ℝ≥0∞ => x) measurable_id hQ
  exact e1.symm.trans ((congrArg (fun μ : Measure ℝ≥0∞ => ∫⁻ x, x ∂μ) hm).trans e2)

/-- The Markov property at the label `u`. -/
theorem markov_disks (h : NearBelow γ) {Q₁ Q₂ : RawChain (Dec hWin 1) → ℝ≥0∞} (h1 : Measurable Q₁) (h2 : Measurable Q₂)
    (i1 : Inv Q₁) (i2 : Inv Q₂) {u : ℝ} (hu : 0 ≤ u) :
    ∫⁻ r, Q₁ (Sk04.upTo u r) * Q₂ (Sk04.after u r) ∂disksLaw γ = (∫⁻ r, Q₁ (Sk04.upTo u r) ∂disksLaw γ) * ∫⁻ r, Q₂ r ∂disksLaw γ := by
  have := sigma_nu h
  have := std_dec
  have m12 : Measurable fun r => Q₁ (Sk04.upTo u r) * Q₂ (Sk04.after u r) := (h1.comp (meas_upTo u)).mul (h2.comp (meas_after u))
  have m1 : Measurable fun r => Q₁ (Sk04.upTo u r) := h1.comp (meas_upTo u)
  rw [lint_disks h m12 fun r s hs => congrArg₂ (· * ·) (inv_upTo i1 u r s hs) (inv_after i2 u r s hs),
    lint_disks h m1 (inv_upTo i1 u), lint_disks h h2 i2]
  exact markov (nuD γ) h1 h2 i1 i2 hu

/-- **The instance.** -/
theorem walk_disks (h : NearBelow γ) {c : ℝ≥0∞} (hc' : c ≠ ⊤) {G : Set Curve} (hGm : MeasurableSet G)
    (hG : ∀ c ∈ G, S12G.ChordGeom (γ ^ 2) (wsT γ) c) (hgeo : ∀ᵐ r ∂disksLaw γ, Geo c γ G r) :
    Walk (disksLaw γ) (ell c γ) (SS γ G) (fun u r => SS γ G (Sk04.upTo u r)) (fun u r => SS γ G (Sk04.after u r)) := by
  have mS := meas_SS (γ := γ) hGm hG
  have iS := inv_SS (γ := γ) hG
  have mL := meas_ell c γ
  have pP : IsProbabilityMeasure (disksLaw γ) := by
    have := trunk_prob h
    have : IsProbabilityMeasure (oneCurve (trunkLaw γ)) := MoT.S12N.prob_one
    unfold disksLaw
    exact (Measure.isProbabilityMeasure_map_iff S15O1.measurable_attach.aemeasurable).2 inferInstance
  have prs : ∀ {u u' : ℝ}, u ≤ u' → ∀ {Φ : DD γ × DD γ → ℝ≥0∞}, Measurable Φ →
      Measurable (fun r => Φ (SS γ G (Sk04.upTo u r), SS γ G r)) ∧ Inv (fun r => Φ (SS γ G (Sk04.upTo u r), SS γ G r)) := fun {u u'} _ {Φ} hΦ =>
    ⟨hΦ.comp ((mS.comp (meas_upTo u)).prodMk mS), fun r s hs => by
      exact congrArg Φ (Prod.ext (inv_upTo iS u r s hs) (iS r s hs))⟩
  refine ⟨pP, mL, mS, mS.comp meas_upTo₂, fun u => mS.comp (meas_after u), hgeo.mono fun r H => H.zero hG, fun u u' hu huu' => ?_,
    fun u _ => hgeo.mono fun r H => H.fin hG hc' u, fun u u' hu huu' Φ Ψ hΦ hΨ => ?_, fun u u' t hu huu' ht Φ hΦ => ?_⟩
  · refine hgeo.mono fun r H => ?_
    have := H.add hG (u := u) (sub_nonneg.2 huu')
    rw [add_sub_cancel] at this
    rw [this]; exact le_self_add
  · obtain ⟨a, b⟩ := prs huu' hΦ
    have := markov_disks h a (hΨ.comp mS) b (fun r s hs => congrArg Ψ (iS r s hs)) (hu.trans huu')
    simp only [upTo_upTo huu'] at this
    exact this
  · have hΦ' : Measurable fun q : DD γ × DD γ => Φ q * nexp (ell c γ q.2) := hΦ.mul (measurable_nexp.comp (mL.comp measurable_snd))
    obtain ⟨a, b⟩ := prs huu' hΦ'
    have h2 : Measurable fun r => nexp (ell c γ (SS γ G (Sk04.upTo t r))) := measurable_nexp.comp (mL.comp (mS.comp (meas_upTo t)))
    have := markov_disks h a h2 b (fun r s hs => congrArg (fun x => nexp (ell c γ x)) (inv_upTo iS t r s hs)) (hu.trans huu')
    simp only [upTo_upTo huu'] at this
    rw [← this]
    refine lintegral_congr_ae (hgeo.mono fun r H => ?_)
    beta_reduce
    rw [H.add hG ht, nexp_add, mul_assoc]

end CriticalFK.P286
