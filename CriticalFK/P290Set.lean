import CriticalFK.P290Uniq
import CriticalFK.P290Eq

/-! P290, 42: pairs of chains which the tests see; the readings of the tests determine them. -/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint MoT
open IGBlueprint.Lib.N5_3Fin (Good)
open scoped ENNReal NNReal Classical unitInterval

namespace CriticalFK.P290
open CriticalFK.S41
open MoT.S13V (PieceOn sumOf)

abbrev Pair : Type := Chain (Bead 2) × Chain (Bead 2)

variable {M : NSet 2}

theorem ok_of {h : HField} (hh : h ∈ M.N) : P284.Ok 2 h := by
  refine ⟨(M.reg _ hh).2, fun a ha => ?_⟩
  have e := fun s => len_dil (M.reg _ hh).1 ha s
  show lenM 2 (dil 2 a h) univ = _
  rw [P285.lenM_univ, P285.lenM_univ, e, e]

/-- The good lists. -/
structure GS (M : NSet 2) (r : RawChain HField) : Prop where
  all : AllIn M r
  fin : ∀ s, chainLen 2 s r < ⊤
  lab : S13C0.Labelled r
  ne : ∃ m, (r m).isSome

theorem GS.seen {r : RawChain HField} (H : GS M r) : Seen 2 r :=
  ⟨fun n p h => P284.ok_seen (ok_of (H.all n p h)), H.fin, fun m n hm hn e => H.lab m n hm hn e⟩

theorem GS.pos {r : RawChain HField} (H : GS M r) (s : Side) : 0 < chainLen 2 s r := by
  obtain ⟨m, hm⟩ := H.ne
  obtain ⟨p, hp⟩ := Option.isSome_iff_exists.1 hm
  refine lt_of_lt_of_le ?_ (ENNReal.le_tsum m)
  rw [hp]; exact ((M.reg _ (H.all m p hp)).2 s).1

theorem gs_meas (M : NSet 2) : MeasurableSet {r | GS M r} := by
  have e : {r | GS M r} = {r | AllIn M r} ∩ (⋂ s, {r | chainLen 2 s r < ⊤}) ∩ {r | S13C0.Labelled r} ∩ ⋃ m, {r : RawChain HField | (r m).isSome} := by
    ext r
    simp only [mem_inter_iff, mem_iInter, mem_iUnion, mem_setOf_eq]
    exact ⟨fun h => ⟨⟨⟨h.all, h.fin⟩, h.lab⟩, h.ne⟩, fun h => ⟨h.1.1.1, h.1.1.2, h.1.2, h.2⟩⟩
  rw [e]
  refine (((measurableSet_allIn M).inter (MeasurableSet.iInter fun s => measurableSet_lt (P285.measurable_chainLen 2 s) measurable_const)).inter measurableSet_labelled).inter
    (MeasurableSet.iUnion fun m => ?_)
  have m1 : Measurable fun o : Option (ℝ × HField) => o.elim (0 : ℝ≥0∞) fun _ => 1 := S04J0.measurable_elim 0 measurable_const
  have m0 : Measurable fun r : RawChain HField => r m := measurable_pi_apply m
  have m2 := (m1.comp m0) (measurableSet_singleton (1 : ℝ≥0∞))
  convert m2 using 1
  ext r
  show (r m).isSome = true ↔ (r m).elim (0 : ℝ≥0∞) (fun _ => 1) = 1
  cases r m <;> simp

/-- The pairs of good chains. -/
def SP (M : NSet 2) : Set Pair := {C | ∃ R R' : RawChain HField, GS M R ∧ GS M R' ∧ C = (plainBeads 2 R, plainBeads 2 R')}

theorem lapB_mem (s : Side) (g : BeadTest) (C : Chain (Bead 2)) : (lapB M s g C).toReal ∈ I :=
  ⟨ENNReal.toReal_nonneg, ENNReal.toReal_le_of_le_ofReal zero_le_one (by simpa using lapB_le s g C)⟩

/-- The readings of a pair. -/
def Rd (M : NSet 2) (C : Pair) : P284.Ix ⊕ P284.Ix → I :=
  Sum.elim (fun j => ⟨(lapB M .right (P284.test j) C.1).toReal, lapB_mem _ _ _⟩) fun j => ⟨(lapB M .left (P284.test j) C.2).toReal, lapB_mem _ _ _⟩

theorem measurable_Rd (M : NSet 2) : Measurable (Rd M) := by
  refine measurable_pi_iff.2 fun i => ?_
  cases i with
  | inl j => exact (((measurable_lapB M .right (P284.test j)).comp measurable_fst).ennreal_toReal).subtype_mk
  | inr j => exact (((measurable_lapB M .left (P284.test j)).comp measurable_snd).ennreal_toReal).subtype_mk

theorem lapB_real {R : RawChain HField} (H : AllIn M R) (s : Side) (g : BeadTest) : (lapB M s g (plainBeads 2 R)).toReal = laplace 2 s g R := by
  rw [lapB_eq H, ENNReal.toReal_ofReal (lap_mem _ _ _ _).1]

theorem Rd_eq {R R' : RawChain HField} (H : GS M R) (H' : GS M R') : Rd M (plainBeads 2 R, plainBeads 2 R') = P284.readings 2 .right .left (R, R') := by
  funext i
  cases i with
  | inl j => exact Subtype.ext (lapB_real H.all .right _)
  | inr j => exact Subtype.ext (lapB_real H'.all .left _)

/-- **The readings determine the pair.** -/
theorem Rd_inj {C C' : Pair} (h : C ∈ SP M) (h' : C' ∈ SP M) (e : Rd M C = Rd M C') : C = C' := by
  obtain ⟨R, R', H, H', rfl⟩ := h
  obtain ⟨Q, Q', G, G', rfl⟩ := h'
  rw [Rd_eq H H', Rd_eq G G'] at e
  have e1 := P284.plain_eq .right H.seen G.seen fun j => congrArg Subtype.val (congrFun e (.inl j))
  have e2 := P284.plain_eq .left H'.seen G'.seen fun j => congrArg Subtype.val (congrFun e (.inr j))
  simp only [e1, e2]

/-- Products of readings are functionals of sums of tests. -/
theorem Rd_prod {C : Pair} (h : C ∈ SP M) (l : List (P284.Ix ⊕ P284.Ix)) :
    (l.map fun i => (Rd M C i : ℝ)).prod = (lapB M .right (P284.lsum l).1 C.1 * lapB M .left (P284.lsum l).2 C.2).toReal := by
  obtain ⟨R, R', H, H', rfl⟩ := h
  rw [Rd_eq H H', P284.prod_readings H.seen H'.seen, ENNReal.toReal_mul, lapB_real H.all, lapB_real H'.all]

/-- **Uniqueness on two spaces.** -/
theorem uniq {X₁ X₂ : Type} [MeasurableSpace X₁] [StandardBorelSpace X₁] [Nonempty X₁] [MeasurableSpace X₂] [StandardBorelSpace X₂] [Nonempty X₂]
    {b₁ : Measure X₁} {b₂ : Measure X₂} {C₁ : X₁ → Pair} {C₂ : X₂ → Pair} (h1 : AEMeasurable C₁ b₁) (h2 : AEMeasurable C₂ b₂)
    (s1 : ∀ᵐ x ∂b₁, C₁ x ∈ SP M) (s2 : ∀ᵐ x ∂b₂, C₂ x ∈ SP M) {a : Pair → ℝ≥0∞} (ha : Measurable a)
    (f1 : ∫⁻ x, a (C₁ x) ∂b₁ ≠ ⊤) (f2 : ∫⁻ x, a (C₂ x) ∂b₂ ≠ ⊤)
    (E : ∀ g g' : BeadTest, ∫⁻ x, a (C₁ x) * (lapB M .right g (C₁ x).1 * lapB M .left g' (C₁ x).2) ∂b₁ =
      ∫⁻ x, a (C₂ x) * (lapB M .right g (C₂ x).1 * lapB M .left g' (C₂ x).2) ∂b₂) {F : Pair → ℝ≥0∞} (hF : Measurable F) :
    ∫⁻ x, a (C₁ x) * F (C₁ x) ∂b₁ = ∫⁻ x, a (C₂ x) * F (C₂ x) ∂b₂ := by
  have prep : ∀ {X : Type} [MeasurableSpace X] {b : Measure X} {C : X → Pair}, AEMeasurable C b → (∀ᵐ x ∂b, C x ∈ SP M) → ∫⁻ x, a (C x) ∂b ≠ ⊤ →
      ∃ (D Φ : X → ℝ≥0∞) (Y : X → P284.Ix ⊕ P284.Ix → I) (A : Set X), Measurable D ∧ Measurable Φ ∧ Measurable Y ∧ MeasurableSet A ∧ (∀ᵐ x ∂b, x ∈ A) ∧
        (∀ x ∈ A, C x ∈ SP M ∧ Y x = Rd M (C x) ∧ Φ x = F (C x) ∧ D x = a (C x)) ∧ IsFiniteMeasure (b.withDensity D) ∧
        ∀ l : List (P284.Ix ⊕ P284.Ix), ∫ x, (l.map fun i => (Y x i : ℝ)).prod ∂b.withDensity D =
          (∫⁻ x, a (C x) * (lapB M .right (P284.lsum l).1 (C x).1 * lapB M .left (P284.lsum l).2 (C x).2) ∂b).toReal := by
    intro X _ b C hC hs hf
    have k1 := ha.comp_aemeasurable hC
    have k2 := hF.comp_aemeasurable hC
    have k3 := (measurable_Rd M).comp_aemeasurable hC
    have good : ∀ᵐ x ∂b, C x ∈ SP M ∧ k3.mk _ x = Rd M (C x) ∧ k2.mk _ x = F (C x) ∧ k1.mk _ x = a (C x) := by
      filter_upwards [hs, k1.ae_eq_mk, k2.ae_eq_mk, k3.ae_eq_mk] with x u1 u2 u3 u4 using ⟨u1, u4.symm, u3.symm, u2.symm⟩
    obtain ⟨A, hA, mA, hA0⟩ := MoT.ae_iff_exists_measurableSet_conull good
    have gA : ∀ᵐ x ∂b, x ∈ A := mem_ae_iff.2 hA0
    have fD : ∫⁻ x, k1.mk _ x ∂b ≠ ⊤ := by rw [lintegral_congr_ae (gA.mono fun x hx => (hA x hx).2.2.2)]; exact hf
    refine ⟨k1.mk _, k2.mk _, k3.mk _, A, k1.measurable_mk, k2.measurable_mk, k3.measurable_mk, mA, gA, hA, isFiniteMeasure_withDensity fD, fun l => ?_⟩
    have mp : Measurable fun x => (l.map fun i => (k3.mk _ x i : ℝ)).prod := by
      have hc : Continuous fun x : P284.Ix ⊕ P284.Ix → I => (l.map fun i => (x i : ℝ)).prod := continuous_list_prod _ fun i _ => by fun_prop
      exact hc.measurable.comp k3.measurable_mk
    rw [integral_eq_lintegral_of_nonneg_ae (ae_of_all _ fun x => List.prod_nonneg fun y hy => by obtain ⟨i, _, rfl⟩ := List.mem_map.1 hy; exact (k3.mk _ x i).2.1) mp.aestronglyMeasurable,
      lintegral_withDensity_eq_lintegral_mul _ k1.measurable_mk mp.ennreal_ofReal]
    refine congrArg _ (lintegral_congr_ae (gA.mono fun x hx => ?_))
    obtain ⟨u1, u2, -, u4⟩ := hA x hx
    show k1.mk _ x * ENNReal.ofReal (l.map fun i => (k3.mk _ x i : ℝ)).prod = _
    rw [u4, u2, Rd_prod u1, ENNReal.ofReal_toReal (ENNReal.mul_ne_top ((lapB_le _ _ _).trans_lt ENNReal.one_lt_top).ne ((lapB_le _ _ _).trans_lt ENNReal.one_lt_top).ne)]
  obtain ⟨D₁, Φ₁, Y₁, A₁, m1, m2, m3, m4, m5, m6, m7, m8⟩ := prep h1 s1 f1
  obtain ⟨D₂, Φ₂, Y₂, A₂, n1, n2, n3, n4, n5, n6, n7, n8⟩ := prep h2 s2 f2
  have law : (b₁.withDensity D₁).map Y₁ = (b₂.withDensity D₂).map Y₂ := by
    have : IsFiniteMeasure ((b₁.withDensity D₁).map Y₁) := Measure.isFiniteMeasure_map _ _
    have : IsFiniteMeasure ((b₂.withDensity D₂).map Y₂) := Measure.isFiniteMeasure_map _ _
    refine P284.cube_ext fun l => ?_
    have hc : Continuous fun x : P284.Ix ⊕ P284.Ix → I => (l.map fun i => (x i : ℝ)).prod := continuous_list_prod _ fun i _ => by fun_prop
    rw [integral_map m3.aemeasurable hc.measurable.aestronglyMeasurable, integral_map n3.aemeasurable hc.measurable.aestronglyMeasurable, m8, n8, E]
  have h := two_spaces (m₁ := b₁.withDensity D₁) (m₂ := b₂.withDensity D₂) m4 n4 ((withDensity_absolutelyContinuous _ _).ae_le m5) ((withDensity_absolutelyContinuous _ _).ae_le n5)
    m3 n3 law (Λ := Rd M) (fun x hx => (m6 x hx).2.1) (fun x hx => (n6 x hx).2.1) (S := SP M) (fun x hx => (m6 x hx).1) (fun x hx => (n6 x hx).1)
    (fun a ha b hb hab => Rd_inj ha hb hab) F m2 n2 (fun x hx => (m6 x hx).2.2.1) (fun x hx => (n6 x hx).2.2.1)
  rw [lintegral_withDensity_eq_lintegral_mul _ m1 m2, lintegral_withDensity_eq_lintegral_mul _ n1 n2] at h
  refine Eq.trans (lintegral_congr_ae (m5.mono fun x hx => ?_)) (h.trans (lintegral_congr_ae (n5.mono fun x hx => ?_)))
  · show _ = D₁ x * Φ₁ x; rw [(m6 x hx).2.2.1, (m6 x hx).2.2.2]
  · show D₂ x * Φ₂ x = _; rw [(n6 x hx).2.2.1, (n6 x hx).2.2.2]

end CriticalFK.P290
