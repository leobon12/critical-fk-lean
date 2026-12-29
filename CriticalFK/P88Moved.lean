import CriticalFK.P88Act

/-! P88, part D2: the moved field on the half-plane, jointly measurable in the
automorphism and the field. -/

noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint MoT MoT.Anc
open scoped ENNReal Classical ComplexConjugate

namespace CriticalFK.P88
open S04

/-- The set of automorphisms without a moved mark in an interval is measurable. -/
theorem measurable_noMark {J : Set ℝ} (hJ : MeasurableSet J) : MeasurableSet (NoMark J) := by
  have hC : MeasurableSet ((fun x : ℝ => S04.cayley x) '' J) :=
    hJ.image_of_measurable_injOn measurable_circleMap fun x _ y _ h => cayley_inj h
  have hp : ∀ w : ℂ, Measurable fun g : DiskAut => autInv g w := fun w => by
    have : (fun g : DiskAut => autInv g w) = fun g => autMap (autI g) w := funext fun g => autInv_eq g w
    rw [this]
    exact Measurable.comp (g := fun q : DiskAut × ℂ => autMap q.1 q.2) (f := fun g : DiskAut => (autI g, w)) measurable_autMap2
      (measurable_autI.prodMk measurable_const)
  have e : NoMark J = {g | autInv g 1 ∉ (fun x : ℝ => S04.cayley x) '' J} ∩ {g | autInv g (-1) ∉ (fun x : ℝ => S04.cayley x) '' J} := by
    ext g
    have key : ∀ w : ℂ, ‖w‖ ≤ 1 → ∀ x : ℝ, autMap g (S04.cayley x) = w ↔ S04.cayley x = autInv g w := fun w hw x =>
      ⟨fun h => by rw [← h, autInv_autMap g (cayley_real x).le], fun h => by rw [h, autMap_autInv g hw]⟩
    simp only [NoMark, Reg, mem_ofPred_eq, mem_inter_iff, mem_image, not_exists, not_and]
    constructor
    · exact fun h => ⟨fun x hx e => (h x hx).1 ((key 1 (by simp) x).2 e), fun x hx e => (h x hx).2 ((key (-1) (by simp) x).2 e)⟩
    · exact fun h x hx => ⟨fun e => h.1 x hx ((key 1 (by simp) x).1 e), fun e => h.2 x hx ((key (-1) (by simp) x).1 e)⟩
  rw [e]
  exact ((hp 1) hC.compl).inter ((hp (-1)) hC.compl)

/-! ### Fields -/

/-- The field `k` on the half-plane, moved by `g`. -/
def moved (γ : ℝ) (g : DiskAut) (k : HField) : HField := chg γ hWin (act g) k

theorem moved_eq (γ : ℝ) (g : DiskAut) (k : HField) :
    chg γ hWin S04.cayley (autField γ g (chg γ dWin uncayley k)) = moved γ g k := by
  unfold autField moved
  rw [MoT.chg_comp γ conf_uncayley (conf_aut g), MoT.chg_comp γ (conf_uncayley.comp (conf_aut g)) conf_cayley]
  rfl

theorem back_eq (γ : ℝ) (k : HField) : chg γ hWin S04.cayley (chg γ dWin uncayley k) = k := by
  rw [MoT.chg_comp γ conf_uncayley conf_cayley]
  exact (MoT.S03S2.chg_congr' γ (V := hWin) (g := id) (fun z (hz : 0 < z.im) => uncayley_cayley hz.le) k).trans (MoT.chg_id γ k)

theorem moved_moved (γ : ℝ) (a g : DiskAut) (k : HField) : moved γ g (moved γ a k) = moved γ (autM a g) k := by
  unfold moved
  rw [MoT.chg_comp γ (conf_act a) (conf_act g)]
  exact MoT.S03S2.chg_congr' γ (act_mul a g) k

theorem measurable_moved (γ : ℝ) : Measurable fun p : DiskAut × HField => moved γ p.1 p.2 := by
  have h1 := MoT.S05M6.measurable_chg_family (Ω := DiskAut) γ (U := hWin) (V := hWin) (F := act) conf_act
    fun z _ => (measurable_act2.comp (f := fun g : DiskAut => (g, z)) (measurable_id.prodMk measurable_const) : Measurable fun g : DiskAut => act g z)
  exact Measurable.comp (g := fun p : HField × DiskAut => chg γ hWin (act p.2) p.1) (f := Prod.swap) h1 measurable_swap

end CriticalFK.P88
