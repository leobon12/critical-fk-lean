import CriticalFK.P290Fun
import CriticalFK.P290Weld
import CriticalFK.P284Unique
import CriticalFK.P284Seen

/-! P290, 41: laws on two different spaces with the same functionals; the welding integral as an integral over one space. -/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint MoT
open scoped ENNReal NNReal Classical unitInterval

namespace CriticalFK.P290
open CriticalFK.S41
open MoT.S13V (sumOf)

/-- **Two spaces.** Readings with the same law which determine the values give the same integrals. -/
theorem two_spaces {X₁ X₂ Z : Type} [MeasurableSpace X₁] [StandardBorelSpace X₁] [Nonempty X₁] [MeasurableSpace X₂] [StandardBorelSpace X₂] [Nonempty X₂]
    [MeasurableSpace Z] [StandardBorelSpace Z] {m₁ : Measure X₁} {m₂ : Measure X₂} {A₁ : Set X₁} {A₂ : Set X₂} (h1 : MeasurableSet A₁) (h2 : MeasurableSet A₂)
    (a1 : ∀ᵐ x ∂m₁, x ∈ A₁) (a2 : ∀ᵐ x ∂m₂, x ∈ A₂) {Y₁ : X₁ → Z} {Y₂ : X₂ → Z} (hY₁ : Measurable Y₁) (hY₂ : Measurable Y₂) (law : m₁.map Y₁ = m₂.map Y₂)
    {W : Type} {C₁ : X₁ → W} {C₂ : X₂ → W} {Λ : W → Z} (e1 : ∀ x ∈ A₁, Y₁ x = Λ (C₁ x)) (e2 : ∀ x ∈ A₂, Y₂ x = Λ (C₂ x))
    {S : Set W} (s1 : ∀ x ∈ A₁, C₁ x ∈ S) (s2 : ∀ x ∈ A₂, C₂ x ∈ S) (inj : ∀ a ∈ S, ∀ b ∈ S, Λ a = Λ b → a = b) (F : W → ℝ≥0∞)
    {Φ₁ : X₁ → ℝ≥0∞} {Φ₂ : X₂ → ℝ≥0∞} (hΦ₁ : Measurable Φ₁) (hΦ₂ : Measurable Φ₂) (f1 : ∀ x ∈ A₁, Φ₁ x = F (C₁ x)) (f2 : ∀ x ∈ A₂, Φ₂ x = F (C₂ x)) :
    ∫⁻ x, Φ₁ x ∂m₁ = ∫⁻ x, Φ₂ x ∂m₂ := by
  let x₀ : X₁ := Classical.arbitrary _
  let y₀ : X₂ := Classical.arbitrary _
  let i₁ : X₁ → Bool × X₁ × X₂ := fun x => (true, x, y₀)
  let i₂ : X₂ → Bool × X₁ × X₂ := fun y => (false, x₀, y)
  have m1 : Measurable i₁ := measurable_const.prodMk (measurable_id.prodMk measurable_const)
  have m2 : Measurable i₂ := measurable_const.prodMk (measurable_const.prodMk measurable_id)
  have mT : MeasurableSet {q : Bool × X₁ × X₂ | q.1 = true} := measurable_fst (measurableSet_singleton true)
  let Y : Bool × X₁ × X₂ → Z := fun q => if q.1 = true then Y₁ q.2.1 else Y₂ q.2.2
  let Φ : Bool × X₁ × X₂ → ℝ≥0∞ := fun q => if q.1 = true then Φ₁ q.2.1 else Φ₂ q.2.2
  let D : Bool × X₁ × X₂ → W := fun q => if q.1 = true then C₁ q.2.1 else C₂ q.2.2
  have mY : Measurable Y := Measurable.ite mT (hY₁.comp measurable_snd.fst) (hY₂.comp measurable_snd.snd)
  have mΦ : Measurable Φ := Measurable.ite mT (hΦ₁.comp measurable_snd.fst) (hΦ₂.comp measurable_snd.snd)
  let A : Set (Bool × X₁ × X₂) := ({q | q.1 = true} ∩ {q | q.2.1 ∈ A₁}) ∪ ({q | q.1 = true}ᶜ ∩ {q | q.2.2 ∈ A₂})
  have mA : MeasurableSet A := (mT.inter (measurable_snd.fst h1)).union (mT.compl.inter (measurable_snd.snd h2))
  have key : ∀ q ∈ A, Y q = Λ (D q) ∧ D q ∈ S ∧ Φ q = F (D q) := by
    rintro ⟨b, x, y⟩ (⟨hb, hx⟩ | ⟨hb, hx⟩)
    · have hb : b = true := hb
      subst hb
      exact ⟨e1 x hx, s1 x hx, f1 x hx⟩
    · have hb : b = false := by simpa using hb
      subst hb
      exact ⟨e2 y hx, s2 y hx, f2 y hx⟩
  have h := P284.lintegral_eq_of_factor (μ := m₁.map i₁) (ν := m₂.map i₂) mA ((ae_map_iff m1.aemeasurable mA).2 (a1.mono fun x hx => Or.inl ⟨rfl, hx⟩))
    ((ae_map_iff m2.aemeasurable mA).2 (a2.mono fun x hx => Or.inr ⟨by simp [i₂], hx⟩)) mY
    (by rw [Measure.map_map mY m1, Measure.map_map mY m2]; exact law) mΦ fun a ha b hb hab => by
      obtain ⟨u1, u2, u3⟩ := key a ha
      obtain ⟨v1, v2, v3⟩ := key b hb
      rw [u3, v3, inj _ u2 _ v2 (by rw [← u1, ← v1, hab])]
  rwa [lintegral_map mΦ m1, lintegral_map mΦ m2] at h

/-! ## The welding integral -/

/-- The space of a trunk length and two chains. -/
abbrev Wsp : Type := ℝ × RawChain HField × RawChain HField

/-- The two chains with the prescribed trunk length. -/
def fits (γ : ℝ) (q : Wsp) : RawChain HField × RawChain HField := (P285.fit γ .right q.1 q.2.1, P285.fit γ .left q.1 q.2.2)

/-- The measure of the pairs. -/
def Pw (γ : ℝ) : Measure Wsp :=
  ((volume.restrict (Ioi (0 : ℝ))).prod (((chainLaw γ (chainWeight γ)).withDensity (P285.den γ .right)).prod ((chainLaw γ (chainWeight γ)).withDensity (P285.den γ .left)))).withDensity
    fun q => ENNReal.ofReal (P285.ix γ * q.1 ^ (P285.ix γ - 1)) * ENNReal.ofReal (P285.ix γ * q.1 ^ (P285.ix γ - 1))

theorem measurable_fits (γ : ℝ) : Measurable (fits γ) := by
  have a : ∀ s, Measurable fun q : ℝ × RawChain HField => P285.fit γ s q.1 q.2 := fun s => measurable_fit₂ γ s
  have b1 : Measurable fun q : Wsp => P285.fit γ .right q.1 q.2.1 := (a .right).comp (g := fun q : ℝ × RawChain HField => P285.fit γ .right q.1 q.2)
    (f := fun q : Wsp => (q.1, q.2.1)) (measurable_fst.prodMk measurable_snd.fst)
  have b2 : Measurable fun q : Wsp => P285.fit γ .left q.1 q.2.2 := (a .left).comp (g := fun q : ℝ × RawChain HField => P285.fit γ .left q.1 q.2)
    (f := fun q : Wsp => (q.1, q.2.2)) (measurable_fst.prodMk measurable_snd.snd)
  exact b1.prodMk b2

/-- The same for any two families of images. -/
theorem weld_abs {R : Type} [MeasurableSpace R] {ν ν' : Measure R} [SFinite ν] [SFinite ν'] {c : ℝ → ℝ≥0∞} (hc : Measurable c) {f f' : ℝ → R → R}
    (hf : Measurable fun q : ℝ × R => f q.1 q.2) (hf' : Measurable fun q : ℝ × R => f' q.1 q.2) {G : R × R → ℝ≥0∞} (hG : Measurable G) :
    ∫⁻ T in Ioi 0, ∫⁻ x, ∫⁻ y, G (x, y) ∂(c T • ν'.map (f' T)) ∂(c T • ν.map (f T)) =
      ∫⁻ q, G (f q.1 q.2.1, f' q.1 q.2.2) ∂((volume.restrict (Ioi (0 : ℝ))).prod (ν.prod ν')).withDensity fun q : ℝ × R × R => c q.1 * c q.1 := by
  have b1 : Measurable fun q : ℝ × R × R => f q.1 q.2.1 := hf.comp (f := fun q : ℝ × R × R => (q.1, q.2.1)) (measurable_fst.prodMk measurable_snd.fst)
  have b2 : Measurable fun q : ℝ × R × R => f' q.1 q.2.2 := hf'.comp (f := fun q : ℝ × R × R => (q.1, q.2.2)) (measurable_fst.prodMk measurable_snd.snd)
  have mG : Measurable fun q : ℝ × R × R => G (f q.1 q.2.1, f' q.1 q.2.2) := hG.comp (b1.prodMk b2)
  have md : Measurable fun q : ℝ × R × R => c q.1 * c q.1 := (hc.comp measurable_fst).mul (hc.comp measurable_fst)
  have mT : ∀ T, Measurable (f T) := fun T => hf.comp measurable_prodMk_left
  have mT' : ∀ T, Measurable (f' T) := fun T => hf'.comp measurable_prodMk_left
  refine Eq.trans ?_ (lintegral_withDensity_eq_lintegral_mul _ md mG).symm
  refine Eq.trans ?_ (lintegral_prod _ (md.mul mG).aemeasurable).symm
  refine lintegral_congr fun T => ?_
  have m1 : Measurable fun p : R × R => G (f T p.1, f' T p.2) := mG.comp measurable_prodMk_left
  have e1 : ∀ x, ∫⁻ y, G (x, y) ∂(c T • ν'.map (f' T)) = c T * ∫⁻ y, G (x, f' T y) ∂ν' := fun x => by
    rw [lintegral_smul_measure, lintegral_map (f := fun y => G (x, y)) (hG.comp measurable_prodMk_left) (mT' T), smul_eq_mul]
  have m2 : Measurable fun x => ∫⁻ y, G (x, f' T y) ∂ν' :=
    Measurable.lintegral_prod_right' (f := fun p : R × R => G (p.1, f' T p.2)) (hG.comp (measurable_fst.prodMk ((mT' T).comp measurable_snd)))
  simp only [e1]
  rw [lintegral_const_mul _ m2, lintegral_smul_measure, lintegral_map m2 (mT T), smul_eq_mul]
  show _ = ∫⁻ y : R × R, c T * c T * G (f T y.1, f' T y.2) ∂ν.prod ν'
  refine Eq.trans ?_ (lintegral_const_mul _ m1).symm
  rw [lintegral_prod _ m1.aemeasurable, ← mul_assoc]

/-- **The welding integral is an integral over one space.** -/
theorem weld_one {γ : ℝ} (hγ : Near γ) {G : RawChain HField × RawChain HField → ℝ≥0∞} (hG : Measurable G) :
    weldInt (chainBy γ (chainWeight γ) .right) (chainBy γ (chainWeight γ) .left) (fun r r' => G (r, r')) = ∫⁻ q, G (fits γ q) ∂Pw γ := by
  have md : Measurable fun T : ℝ => ENNReal.ofReal (P285.ix γ * T ^ (P285.ix γ - 1)) := by fun_prop
  have h := weld_abs (ν := (chainLaw γ (chainWeight γ)).withDensity (P285.den γ .right)) (ν' := (chainLaw γ (chainWeight γ)).withDensity (P285.den γ .left)) md
    (f := P285.fit γ .right) (f' := P285.fit γ .left) (measurable_fit₂ γ .right) (measurable_fit₂ γ .left) hG
  unfold weldInt
  rw [funext fun T => P285.chainBy_eq hγ .right T, funext fun T => P285.chainBy_eq hγ .left T]
  exact h

end CriticalFK.P290
