import CriticalFK.P12Config

noncomputable section
set_option autoImplicit false
open Set Filter Topology

namespace CriticalFK.P12
variable {α : Type*} [MetricSpace α] {W : Weight α}

namespace Config

def Small (e : Pos W ≃ Pos W) : Prop :=
  ∀ ε > 0, ∃ δ > 0, ∀ a : Pos W, W.w a.val ≤ δ → W.w (e a).val ≤ ε

def push (e : Pos W ≃ Pos W) (he : Small e) (m : Config W) : Config W where
  mult a := m.mult (e.symm a)
  finite ε hε := by
    obtain ⟨δ, hδ, hd⟩ := he ε hε
    apply ((m.finite (δ / 2) (by positivity)).image e).subset
    intro b hb
    refine ⟨e.symm b, ⟨?_, hb.2⟩, e.apply_symm_apply b⟩
    have hlarge : δ < W.w (e.symm b).val := by
      by_contra h
      have hsmall := hd (e.symm b) (le_of_not_gt h)
      rw [e.apply_symm_apply] at hsmall
      exact not_lt_of_ge hsmall hb.1
    linarith

def pushOcc (e : Pos W ≃ Pos W) (he : Small e) (m : Config W) :
    Occ m.mult ≃ Occ (push e he m).mult where
  toFun i := ⟨(e i.val.1, i.val.2), by simpa only [push, e.symm_apply_apply] using i.property⟩
  invFun j := ⟨(e.symm j.val.1, j.val.2), j.property⟩
  left_inv i := by apply Subtype.ext; simp
  right_inv j := by apply Subtype.ext; simp

lemma push_unique (e : Pos W ≃ Pos W) (he : Small e) (m n : Config W)
    (E : Occ m.mult ≃ Occ n.mult) (hE : ∀ i, (E i).val.1 = e i.val.1) :
    n = push e he m := by
  apply Config.ext
  funext b
  have h := multiplicity_eq_of_occ_equiv e E hE (e.symm b)
  change n.mult b = m.mult (e.symm b)
  simpa only [e.apply_symm_apply] using h.symm

lemma push_continuous (e : Pos W ≃ Pos W) (he : Small e) (hu : UniformContinuous e) :
    Continuous (push e he) := by
  apply Metric.continuous_iff.mpr
  intro m ε hε
  obtain ⟨δd, hδd, hd⟩ := Metric.uniformContinuous_iff.mp hu (ε / 2) (by positivity)
  obtain ⟨δw, hδw, hw⟩ := he ε hε
  let δ := min (δd / 2) (δw / 2)
  have hδ : 0 < δ := lt_min (by positivity) (by positivity)
  have hδd' : δ ≤ δd / 2 := min_le_left _ _
  have hδw' : δ ≤ δw / 2 := min_le_right _ _
  refine ⟨δ, hδ, fun n hnm => ?_⟩
  obtain ⟨M, hM⟩ := match_of_dist_lt hnm
  let E := pushOcc e he n
  let F := pushOcc e he m
  let N : Matching (push e he n).mult (push e he m).mult :=
    { rel i j := M.rel (E.symm i) (F.symm j)
      right_unique := fun h₁ h₂ => F.symm.injective (M.right_unique h₁ h₂)
      left_unique := fun h₁ h₂ => E.symm.injective (M.left_unique h₁ h₂) }
  have hcost : N.Cost (fun a : Pos W => W.w a.val) (ε / 2) := by
    refine ⟨?_, ?_, ?_⟩
    · intro i j hij
      have hdist := hM.1 (E.symm i) (F.symm j) hij
      have hnear : dist (E.symm i).val.1 (F.symm j).val.1 < δd := by linarith
      have hmapped := hd hnear
      simpa only [E, F, pushOcc, Equiv.coe_fn_symm_mk, e.apply_symm_apply] using hmapped.le
    · intro i hi
      have hlarge : δ < W.w (E.symm i).val.1.val / 2 := by
        by_contra h
        have hsmall := hw (E.symm i).val.1 (by linarith [le_of_not_gt h])
        simp only [E, pushOcc, Equiv.coe_fn_symm_mk, e.apply_symm_apply] at hsmall
        linarith
      obtain ⟨j, hj⟩ := hM.2.1 (E.symm i) hlarge
      exact ⟨F j, by simpa only [N, F.symm_apply_apply] using hj⟩
    · intro j hj
      have hlarge : δ < W.w (F.symm j).val.1.val / 2 := by
        by_contra h
        have hsmall := hw (F.symm j).val.1 (by linarith [le_of_not_gt h])
        simp only [F, pushOcc, Equiv.coe_fn_symm_mk, e.apply_symm_apply] at hsmall
        linarith
      obtain ⟨i, hi⟩ := hM.2.2 (F.symm j) hlarge
      exact ⟨E i, by simpa only [N, E.symm_apply_apply] using hi⟩
  exact (Config.dist_le (by positivity) ⟨N, hcost⟩).trans_lt (by linarith)

end Config
end CriticalFK.P12
