import CriticalFK.P1720Gen

/-! P1720, part 2: the field of a piece is the raw field in the chart of the cut, without its constant, moved by an automorphism; both changes keep
the law of the free field. -/
set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped ENNReal NNReal Classical
namespace CriticalFK.P1720
open S44 (levelLaw)

theorem conf_id : MoT.Conf (id : ℂ → ℂ) dWin dWin := ⟨differentiableOn_id, injOn_id _, fun _ hz => hz⟩

/-- Add a constant. -/
def sh (b : ℝ) (J : Fld dWin) : Fld dWin := pullAdd dWin id (fun _ => b) J

theorem meas_sh (b : ℝ) : Measurable (sh b) := IGBlueprint.Lib.N25_6.measurable_pullAdd_window conf_id.1 conf_id.2 conf_id.3 continuousOn_const

theorem sh_law (a b : ℝ) : (levelLaw a).map (sh b) = levelLaw (a + b) := by
  have hb : SupercriticalConformalCovariance.IsConformalBijection (id : ℂ → ℂ) (points dWin) (points dWin) :=
    ⟨conf_id.1, bijOn_id _⟩
  exact IGBlueprint.Lib.N9_5Fin.pull_law (U := dWin) (V := dWin) (f := id) (m := fun _ => a) (g := fun _ => b)
    (P201.adm P465.bd) (P201.adm P465.bd) hb continuousOn_const continuousOn_const

theorem sh_apply (b : ℝ) {C : Set (Fld dWin)} (mC : MeasurableSet C) : levelLaw b (sh (-b) ⁻¹' C) = levelLaw 0 C := by
  rw [← Measure.map_apply (meas_sh _) mC, sh_law, add_neg_cancel]

/-- The field in the chart `f ∘ mv p`, without the constant `b`. -/
theorem pull_split {f : ℂ → ℂ} (hf : MoT.Conf f dWin dWin) (p : S05.D × S05.D) (b : ℝ) (J : Fld dWin) :
    pullAdd dWin (f ∘ P157.mv p) (fun _ => -b) J = pullAdd dWin (P157.mv p) (fun _ => 0) (sh (-b) (pullAdd dWin f (fun _ => 0) J)) := by
  have h := (P157.mv_onto p).conf
  unfold sh
  rw [IGBlueprint.Lib.N4_6FieldCompose.pullAdd_comp hf.1 hf.2 hf.3 continuousOn_const conf_id.1 conf_id.2 conf_id.3 continuousOn_const,
    IGBlueprint.Lib.N4_6FieldCompose.pullAdd_comp (f := f ∘ id) hf.1 hf.2 hf.3 continuousOn_const h.1 h.2 h.3 continuousOn_const]
  simp only [zero_add, add_zero, Function.comp_id]

theorem turn_pres (p : S05.D × S05.D) : MeasurePreserving (pullAdd dWin (P157.mv p) fun _ => 0) (levelLaw 0) (levelLaw 0) := by
  have h1 := P88.conf_aut (P107.G p.1)
  have h2 := P88.conf_aut (P88.autI (P107.G p.2))
  have e : (pullAdd dWin (P157.mv p) fun _ => 0) = P231.mv (P88.autI (P107.G p.2)) ∘ P231.mv (P107.G p.1) := by
    funext J
    show _ = pullAdd dWin _ (fun _ => 0) (pullAdd dWin _ (fun _ => 0) J)
    rw [IGBlueprint.Lib.N4_6FieldCompose.pullAdd_comp h1.1 h1.2 h1.3 continuousOn_const h2.1 h2.2 h2.3 continuousOn_const]
    simp only [add_zero]; rfl
  rw [e]
  exact (⟨P475.measurable_mv _, P475.mv_law _ 0⟩ : MeasurePreserving _ _ _).comp ⟨P475.measurable_mv _, P475.mv_law _ 0⟩

end CriticalFK.P1720
