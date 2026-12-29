import CriticalFK.P736Interfaces

/-! The root of the punctured composition tree already has a closed proof. -/
noncomputable section
open Set Topology MeasureTheory IGBlueprint
open scoped Classical
namespace CriticalFK.P736
open S10 P211

theorem layer_match_ae {D U : Window} {q : ℂ} {f g : ℂ → ℂ}
    (P : P201.Punct D U q f g) (hU : IsDirichletDomain U)
    {c a b : ℝ} {E : Fld U → Fld D} (hE : Measurable E)
    (hEk : ∀ᵐ k ∂gffLaw D (fun _ => c), E (P201.rf P k) = k)
    (ha : 0 < a) (hb : 0 < b) (hab : 2 * heightGap ≤ a + b) :
    ∀ᵐ h ∂gffLaw U (fun _ => c),
      LayerMatch U g (twoValued D c a b (E h)) (twoValued U c a b h) := by
  have hF := P201.U6_1a_new.1.1 D (Or.inl P.dir) c a b ha hb hab
  have hX := P201.ex_map P hU hE hEk ha hb hF
  have heq := P201.maps_agree
    (P201.U6_1a_new.2.1 U hU c a b ha hb hab).2 hX
  filter_upwards [heq] with h hh w hw
  rw [← hh.1]
  exact P201.tr_mem P.toU hw

theorem root_node_match_ae {D U : Window} {q : ℂ} {f g : ℂ → ℂ}
    (P : P201.Punct D U q f g) (hU : IsDirichletDomain U)
    (m : ℝ) {E : Fld U → Fld D} (hE : Measurable E)
    (hEk : ∀ᵐ k ∂gffLaw D (fun _ => m * heightGap), E (P201.rf P k) = k) :
    ∀ᵐ h ∂gffLaw U (fun _ => m * heightGap),
      NodeMatch U g (rootNode D m (E h)) (rootNode U m h) := by
  have hg := heightGap_pos
  have hh := layer_match_ae P hU hE hEk hg hg (by linarith)
  have hf := layer_match_ae P hU hE hEk
    (by linarith : 0 < 2 * heightGap) (by linarith : 0 < 2 * heightGap)
    (by linarith)
  have has : ∀ b : Bool, ∀ᵐ h ∂gffLaw U (fun _ => m * heightGap),
      LayerMatch U g (asymmetricLayer D m (sg b) (E h))
        (asymmetricLayer U m (sg b) h) ∧
      P221.TraceBounds U (asymmetricLayer U m (sg b) h) := by
    intro b
    have ha : 0 < (2 - sg b) * heightGap := by
      rcases sg_cases b with he | he <;> rw [he] <;> nlinarith
    have hb : 0 < (2 + sg b) * heightGap := by
      rcases sg_cases b with he | he <;> rw [he] <;> nlinarith
    have hab : 2 * heightGap ≤ (2 - sg b) * heightGap + (2 + sg b) * heightGap := by
      nlinarith
    exact (layer_match_ae P hU hE hEk ha hb hab).and
      (P221.traceBounds_ae (P201.U6_1a_new.1.1 U hU (m * heightGap)
        _ _ ha hb hab))
  filter_upwards [hh, hf, ae_all_iff.mpr has, P221.scalar_planeTwo_ae U hU m]
    with h hhalf hfull hasym hbounds
  exact ⟨rfl, le_rfl, ⟨hbounds.A.frontier, hbounds.A.closure⟩,
    hbounds.F, fun b => (hasym b).2, hhalf, hfull, fun b => (hasym b).1⟩

end CriticalFK.P736
