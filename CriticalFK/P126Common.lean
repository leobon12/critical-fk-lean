import CriticalFK.P126Family
import MoT.SrfGroup

/-! U4.6-pullback, pp. 47–48, the part without probability: one automorphism `b` which is good for the parent
field with `F ∘ b` and for the child field with `b` gives the comparison for `F`. -/

set_option autoImplicit false
noncomputable section
open MeasureTheory Set Filter Topology LQGMetric IGBlueprint MoT
open scoped ENNReal
namespace CriticalFK.P126
open CriticalFK.S06 MoT.Anc MoT.S03S2 SmallGammaGeodesics.CC

/-- The comparison near `z` for the map `F` on `C`, in terms of path lengths. -/
def Goal (γ : ℝ) (C U : Window) (g : Fld C) (h : Fld U) (F : ℂ → ℂ) : Prop :=
  ∀ z ∈ points C, Near (length (localProxy C g)) (fun p a b => length (localProxy U h) (F ∘ p) a b) z
    (chargeWeight γ * Real.log ‖deriv F z‖)

theorem cont_pair {C U : Set ℂ} {D : ℂ → ℂ → ℝ≥0∞} {φ : ℂ → ℂ} (h : ContinuousOn (fun p : ℂ × ℂ => D p.1 p.2) (U ×ˢ U))
    (hφ : ContinuousOn φ C) (hm : MapsTo φ C U) : ContinuousOn (fun p : ℂ × ℂ => D (φ p.1) (φ p.2)) (C ×ˢ C) :=
  ContinuousOn.comp (g := fun p : ℂ × ℂ => D p.1 p.2) (f := fun p : ℂ × ℂ => (φ p.1, φ p.2)) h (hφ.prodMap hφ)
    fun p hp => ⟨hm hp.1, hm hp.2⟩

/-- A comparison along an automorphism is a comparison. -/
theorem near_unmap {C : Window} {A B : ℂ → ℂ → ℝ≥0∞} {e : ℂ → ℝ} {b : ℂ → ℂ} (hb : ConfOnto b C C)
    (H : ∀ z ∈ points C, Near (Pt fun x y => A (b x) (b y)) (Pt fun x y => B (b x) (b y)) z (e (b z))) :
    ∀ z ∈ points C, Near (Pt A) (Pt B) z (e z) := by
  intro z' hz'
  let ψ := Function.invFunOn b (points C)
  have hψ : ∀ x ∈ points C, ψ (b x) = x := fun x hx => hb.2.injOn.leftInvOn_invFunOn hx
  have hψ' : ∀ x ∈ points C, b (ψ x) = x := fun x hx => hb.2.surjOn.rightInvOn_invFunOn hx
  have hψc : ContinuousOn ψ (points C) := by
    have := continuousOn_leftInv (W := points C) C.isOpen hb.1 hb.2.injOn hψ
    rwa [hb.2.image_eq] at this
  have hψm : ψ z' ∈ points C := hb.2.surjOn.mapsTo_invFunOn hz'
  obtain ⟨ρ₀, hρ₀, hρs⟩ := Metric.isOpen_iff.1 C.isOpen _ hz'
  have N1 := H (ψ z') hψm
  rw [hψ' z' hz'] at N1
  refine (N1.comp hρ₀ (hψc.mono hρs)).congr hρ₀ fun p a c hac _ hpS => ?_
  have h1 := hψ' _ (hρs (hpS a ⟨le_rfl, hac⟩))
  have h2 := hψ' _ (hρs (hpS c ⟨hac, le_rfl⟩))
  constructor
  · show A (b (ψ (p a))) (b (ψ (p c))) = A (p a) (p c)
    rw [h1, h2]
  · show B (b (ψ (p a))) (b (ψ (p c))) = B (p a) (p c)
    rw [h1, h2]

theorem goal_of_cmp {w : ℝ} {C U : Window} {D D' : ℂ → ℂ → ℝ≥0∞} {F b : ℂ → ℂ} (hF : Conf F C U) (hb : ConfOnto b C C)
    (ig : ContinuousOn (fun p : ℂ × ℂ => D p.1 p.2) (points C ×ˢ points C))
    (ih : ContinuousOn (fun p : ℂ × ℂ => D' p.1 p.2) (points U ×ˢ points U))
    (c₃ : Cmp (points C) (fun x y => D (b x) (b y)) (fun x y => D' (F (b x)) (F (b y))) fun x => w * Real.log ‖deriv F (b x)‖) :
    ∀ z ∈ points C, Near (length D) (fun p a b => length D' (F ∘ p) a b) z (w * Real.log ‖deriv F z‖) := by
  have hbc := hb.conf
  have cF := cont_pair ih hF.diff.continuousOn hF.maps
  have cB := cont_pair (D := fun x y => D' (F x) (F y)) cF hbc.diff.continuousOn hbc.maps
  have ce : ContinuousOn (fun x => w * Real.log ‖deriv F (b x)‖) (points C) :=
    ContinuousOn.comp (g := fun x => w * Real.log ‖deriv F x‖) (cont_logderiv hF w) hbc.diff.continuousOn hbc.maps
  have N := near_of_cmp C.isOpen ce (cont_pair ig hbc.diff.continuousOn hbc.maps) cB c₃
  have N' := near_unmap (A := D) (B := fun x y => D' (F x) (F y)) (e := fun z => w * Real.log ‖deriv F z‖) hb N
  intro z hz
  refine (len_of_pt (N' z hz)).congr one_pos fun p a c _ _ _ => ⟨rfl, ?_⟩
  exact length_congr fun _ _ _ _ _ => rfl

/-- **One common translate.** `b` is an automorphism of `C`; the two comparisons are for the parent field with `F ∘ b` and
for the child field with `b`. -/
theorem goal_of_common {γ : ℝ} {C U : Window} {g : Fld C} {h : Fld U} {F b Ψ : ℂ → ℂ} (hF : Conf F C U) (hb : ConfOnto b C C)
    (hg : g = chg γ C F h) (ig : InteriorMetric (points C) (localProxy C g)) (ih : InteriorMetric (points U) (localProxy U h))
    (hΨ : EqOn Ψ (F ∘ b) (points C))
    (c₁ : Cmp (points C) (localProxy C (chg γ C Ψ h)) (fun x y => localProxy U h (Ψ x) (Ψ y))
      fun x => chargeWeight γ * Real.log ‖deriv Ψ x‖)
    (c₂ : Cmp (points C) (localProxy C (chg γ C b g)) (fun x y => localProxy C g (b x) (b y))
      fun x => chargeWeight γ * Real.log ‖deriv b x‖) : Goal γ C U g h F := by
  have hbc := hb.conf
  have e : chg γ C Ψ h = chg γ C b g := by rw [hg, chg_comp γ hF hbc, chg_congr' γ hΨ]
  rw [e] at c₁
  have hd : ∀ x ∈ points C, deriv Ψ x = deriv F (b x) * deriv b x := fun x hx => by
    rw [hΨ.deriv C.isOpen hx]
    exact deriv_comp x (hF.diff.differentiableAt (C.isOpen.mem_nhds (hbc.maps hx))) (hbc.diff.differentiableAt (C.isOpen.mem_nhds hx))
  have hl : ∀ x ∈ points C, chargeWeight γ * Real.log ‖deriv Ψ x‖ - chargeWeight γ * Real.log ‖deriv b x‖ =
      chargeWeight γ * Real.log ‖deriv F (b x)‖ := fun x hx => by
    rw [hd x hx, norm_mul, Real.log_mul (norm_ne_zero_iff.2 (hF.deriv_ne (hbc.maps hx))) (norm_ne_zero_iff.2 (hbc.deriv_ne hx))]
    ring
  exact goal_of_cmp hF hb ig.2.2.2.2.1 ih.2.2.2.2.1 (cmp_congr (fun _ _ _ _ => rfl)
    (fun x hx y hy => by rw [hΨ hx, hΨ hy]; rfl) hl (cmp_trans c₁ c₂))

end CriticalFK.P126
