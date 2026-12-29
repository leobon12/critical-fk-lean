import CriticalFK.P225Sample
import CriticalFK.P225Follows

/-!
# P225: the field in a region determines the path up to its exit

`det`: two good samples of one word whose fields agree in the region have the same path up to the exit of the region. `through_chart`: for
a pair of regions `Reg2` the image of this path has the exit of the protected range.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric

namespace CriticalFK.P225

open IGBlueprint IGBlueprint.Lib S11
open IGBlueprint.Lib.N72_8Fin.Tsn (StS)
open IGBlueprint.Lib.N11_1FinFin (upTo upTo_clock through_spec map_upTo)
open QuantumZipper (Hbar)

theorem ofFun_run (c : Curve) : Curve.ofFun c.run = c := by
  have h := N1_1.part_zero_one c
  unfold Curve.part at h
  simpa using h

/-- The points on the line where the word has no mark. -/
def Jm (O : Set ℂ) (w : Word) : Set ℝ := {x | x ∈ Jr O ∧ (x ≠ 0 → x ∉ w.marks)}

theorem marks_finite (w : Word) : w.marks.Finite := by
  refine ((finite_range w.xL).union (finite_range w.xR)).insert 0 |>.subset ?_
  rintro x (h | ⟨i, rfl⟩ | ⟨i, rfl⟩)
  · exact Or.inl h
  · exact Or.inr (Or.inl ⟨i, rfl⟩)
  · exact Or.inr (Or.inr ⟨i, rfl⟩)

theorem match_id {O : Set ℂ} (hO : IsOpen O) {w : Word} {g h : HField} (hgh : restrictField (win (Wr O)) g = restrictField (win (Wr O)) h) :
    Match4 w w g h id (Wr O) (Jm O w) := by
  have hle : win (Wr O) ≤ hWin := fun z hz => (Wr_sub ((win_eq (Wr_open hO)).subset hz)).1
  refine ⟨Wr_open hO, Wr_sub.trans inter_subset_left, differentiableOn_id, injOn_id _, fun z hz => (Wr_sub hz).1, ?_, fun x hx => ?_,
    continuousOn_id, fun x _ => ⟨Complex.ofReal_im x, Iff.rfl, Iff.rfl⟩, fun x hx h0 => ⟨hx.2 h0, hx.2 h0⟩⟩
  · rw [hgh]; exact (N21_2.pullAdd_id_restrict hle h).symm
  · obtain ⟨r, hr, h1, h2⟩ := Jr_nhd hO x hx.1
    have h3 : IsOpen (w.marks \ {0})ᶜ := ((marks_finite w).subset sdiff_subset).isClosed.isOpen_compl
    have h4 : x ∈ (w.marks \ {0})ᶜ := fun h => hx.2 h.2 h.1
    obtain ⟨ρ, hρ, h5⟩ := Metric.isOpen_iff.1 h3 x h4
    have h6 : 0 < min r ρ := lt_min hr hρ
    refine ⟨min r ρ, h6, (inter_subset_inter_right _ (ball_subset_ball (min_le_left _ _))).trans h1, fun y hy => ?_⟩
    have hy1 : y ∈ Ioo (x - r) (x + r) := ⟨by linarith [hy.1, min_le_left r ρ], by linarith [hy.2, min_le_left r ρ]⟩
    have hy2 : y ∈ ball x ρ := by
      rw [Real.ball_eq_Ioo]; exact ⟨by linarith [hy.1, min_le_right r ρ], by linarith [hy.2, min_le_right r ρ]⟩
    exact ⟨h2 hy1, fun h0 hm => h5 hy2 ⟨hm, h0⟩⟩

/-- The exit of a half-chord which stays in the region is not on the region. -/
theorem in_region {c : Curve} (hc : halfChord c) {O : Set ℂ} (hO : IsOpen O) (h0 : (0 : ℂ) ∈ O) {r : ℝ} (hr : r ∈ Icc (0 : ℝ) 1)
    (h : ∀ s ∈ Icc 0 r, c.run s ∈ pt '' O) : ∃ z ∈ Wr O ∪ Complex.ofReal '' Jr O, c.run r = pt z := by
  have hcc := N17_2Window.continuous_run c
  let S : Set ℂ := {z | pt z ∈ c.run '' Icc 0 r}
  have hS : IsPreconnected S := (isPreconnected_Icc.image _ hcc.continuousOn).preimage_of_isOpenMap OnePoint.coe_injective
    OnePoint.isOpenEmbedding_coe.isOpenMap (by
      rintro _ ⟨s, hs, rfl⟩
      obtain ⟨z, -, e⟩ := h s hs
      exact ⟨z, e⟩)
  have hSH : S ⊆ Hbar := fun z ⟨s, hs, e⟩ => closure_half_im' (e ▸ hc.2.2 ⟨s, ⟨hs.1, hs.2.trans hr.2⟩, rfl⟩)
  have h0S : (0 : ℂ) ∈ S := ⟨0, ⟨le_rfl, hr.1⟩, hc.1⟩
  have hSO : S ⊆ O := fun z ⟨s, hs, e⟩ => by
    obtain ⟨w, hw, e'⟩ := h s hs
    exact OnePoint.coe_injective (e'.trans e) ▸ hw
  obtain ⟨z, hz, e⟩ := h r ⟨hr.1, le_rfl⟩
  exact ⟨z, stay hO hS hSO hSH h0S ⟨r, ⟨hr.1, le_rfl⟩, e.symm⟩, e.symm⟩

theorem det {E : Set StS} (hE : GoSet4 E) {b : WCode} {h₁ h₂ : HField} (H1 : GoodSample E b h₁) (H2 : GoodSample E b h₂) {O : Set ℂ}
    (hO : IsOpen O) (h0 : (0 : ℂ) ∈ O) (hgh : restrictField (win (Wr O)) h₁ = restrictField (win (Wr O)) h₂) :
    (smp b h₁).path.through (pt '' O)ᶜ = (smp b h₂).path.through (pt '' O)ᶜ := by
  set F := (smp b h₁).path.run with hF
  set G := (smp b h₂).path.run with hG
  have hFc : Continuous F := N17_2Window.continuous_run _
  have hGc : Continuous G := N17_2Window.continuous_run _
  have hF1 : F 1 = pole := H1.chord.2.1
  have hG1 : G 1 = pole := H2.chord.2.1
  have hGi : InjOn G (Icc 0 1) := H2.simple
  have hpole : pole ∉ pt '' O := by rintro ⟨z, -, e⟩; exact OnePoint.coe_ne_infty z e
  obtain ⟨r, hr, ς, hς0, ⟨hςc, hςm, hςb, hrun⟩, hex⟩ := follow4 hE H1.mem H2.mem hGi hG1 (match_id hO hgh)
    ⟨Jr_zero hO h0, fun h => absurd rfl h⟩ rfl rfl
  obtain ⟨ς', e1, c1, m1, b1⟩ := exists_close hr.1 hςc hςm hςb
  have h0r : (0 : ℝ) ∈ Icc 0 r := ⟨le_rfl, hr.1.le⟩
  have hrr : r ∈ Icc 0 r := ⟨hr.1.le, le_rfl⟩
  have hs0 : ς' 0 = 0 := (e1 ⟨le_rfl, hr.1⟩).trans hς0
  have hI : Icc 0 r ⊆ Icc (0 : ℝ) 1 := Icc_subset_Icc_right hr.2
  have hFG : EqOn F (fun s => G (ς' s)) (Icc 0 r) := by
    refine Set.EqOn.of_subset_closure (s := Ico 0 r) (fun s hs => ?_) hFc.continuousOn (hGc.comp_continuousOn c1) Ico_subset_Icc_self
      (by rw [closure_Ico hr.1.ne])
    obtain ⟨z, -, h1, h2⟩ := hrun s hs
    show F s = G (ς' s)
    rw [e1 hs]; exact h1.trans h2.symm
  have hexit : ∃ s ∈ Icc 0 r, F s ∉ pt '' O := by
    by_contra hn
    push Not at hn
    obtain ⟨z, hz, e⟩ := in_region H1.chord hO h0 (hI hrr) hn
    rcases hex with h | h
    · subst h; exact hpole (hF1 ▸ hn 1 hrr)
    · rcases hz with hz | ⟨x, hx, rfl⟩
      · exact h (by rw [e]; exact ⟨z, Or.inl hz, rfl⟩)
      · by_cases hm : x ≠ 0 → x ∉ (tw b).marks
        · exact h (by rw [e]; exact ⟨x, Or.inr ⟨x, ⟨hx, hm⟩, rfl⟩, rfl⟩)
        · push Not at hm
          have hr1 : r ≠ 1 := fun h => hpole (hF1 ▸ h ▸ hn r hrr)
          exact H1.marks r ⟨hr.1, lt_of_le_of_ne hr.2 hr1⟩ x hm.1 e hm.2
  have hA : IsClosed (pt '' O)ᶜ := (OnePoint.isOpenEmbedding_coe.isOpenMap _ hO).isClosed_compl
  obtain ⟨τ, hτ, q1, q2, q3⟩ := through_spec hFc.continuousOn hA
  obtain ⟨τ', hτ', q1', q2', q3'⟩ := through_spec hGc.continuousOn hA
  rw [hF, ofFun_run] at q3
  rw [hG, ofFun_run] at q3'
  rw [q3, q3']
  have a1 : F τ ∉ pt '' O := by
    rcases hτ.2.eq_or_lt with h | h
    · rw [h, hF1]; exact hpole
    · exact q2 h
  have a2 : G τ' ∉ pt '' O := by
    rcases hτ'.2.eq_or_lt with h | h
    · rw [h, hG1]; exact hpole
    · exact q2' h
  have a3 : τ ≤ r := by
    obtain ⟨s, hs, h1⟩ := hexit
    by_contra h
    exact q1 s (hI hs) (hs.2.trans_lt (not_le.1 h)) h1
  have a4 : τ ∈ Icc 0 r := ⟨hτ.1, a3⟩
  have hsub : Icc 0 τ ⊆ Icc 0 r := Icc_subset_Icc_right a3
  have a5 : τ' = ς' τ := by
    apply le_antisymm
    · by_contra h
      refine q1' _ (b1 a4) (not_le.1 h) ?_
      have := hFG a4
      rw [show G (ς' τ) = F τ from this.symm]; exact a1
    · by_contra h
      obtain ⟨s, hs, e⟩ : τ' ∈ ς' '' Icc 0 τ := intermediate_value_Icc hτ.1 (c1.mono hsub) ⟨by rw [hs0]; exact hτ'.1, (not_le.1 h).le⟩
      have h1 : s < τ := lt_of_le_of_ne hs.2 fun h2 => h (by rw [← e, h2])
      refine a2 ?_
      rw [← e, ← show F s = G (ς' s) from hFG (hsub hs)]
      exact not_not.1 (q1 s (hI (hsub hs)) h1)
  exact upTo_clock hτ.1 hs0 a5.symm (m1.monotoneOn.mono hsub) (c1.mono hsub) hGc.continuousOn fun s hs => hFG (hsub hs)

/-- **The image of the path up to the exit of the region.** -/
theorem through_chart {c : Curve} (hc : halfChord c) {φ : SphereMap} (hφ : ContinuousOn φ (closure half)) {V A : Window} {O O' : Set ℂ}
    (H2 : Reg2 φ V (closure (onSphere A)) O O') (htar : φ pole ∉ closure (onSphere A)) :
    ((c.through (pt '' O)ᶜ).map φ).through (onSphere A)ᶜ = (c.map φ).through (onSphere A)ᶜ := by
  set F := c.run with hF
  have hFc : Continuous F := N17_2Window.continuous_run _
  have hG : ContinuousOn (φ ∘ F) (Icc 0 1) := hφ.comp hFc.continuousOn fun s hs => hc.2.2 ⟨s, hs, rfl⟩
  have hO : IsClosed (pt '' O)ᶜ := (OnePoint.isOpenEmbedding_coe.isOpenMap _ H2.opn).isClosed_compl
  have hA : IsClosed (onSphere A)ᶜ := (onSphere_open A).isClosed_compl
  have hpole : pole ∉ pt '' O := by rintro ⟨z, -, e⟩; exact OnePoint.coe_ne_infty z e
  obtain ⟨τ', hτ', p1, p2, p3⟩ := through_spec hFc.continuousOn hO
  rw [hF, ofFun_run] at p3
  rw [p3, map_upTo hτ'.1 hFc.continuousOn (hφ.mono (image_subset_iff.2 fun s hs => hc.2.2 ⟨s, ⟨hs.1, hs.2.trans hτ'.2⟩, rfl⟩))]
  have hsc : ContinuousOn (fun x => (φ ∘ F) (τ' * x)) (Icc 0 1) := hG.comp (by fun_prop) fun x hx => N11_1FinFin.scale_mem hτ' hx
  obtain ⟨τ, hτ, q1, q2, q3⟩ := through_spec hG hA
  obtain ⟨ρ, hρ, r1, r2, r3⟩ := through_spec hsc hA
  have e1 : c.map φ = Curve.ofFun (φ ∘ F) := rfl
  rw [e1, q3]
  refine r3.trans ?_
  have e2 : upTo (fun x => (φ ∘ F) (τ' * x)) ρ = upTo (φ ∘ F) (τ' * ρ) :=
    N5_2.ofFun_congr fun x _ => by show (φ ∘ F) (τ' * (ρ * x)) = _; rw [← mul_assoc]
  rw [e2]
  congr 1
  have h1 : τ ≤ τ' := by
    by_contra hn
    have hlt := not_le.1 hn
    have hin : ∀ s ∈ Icc 0 τ', φ (F s) ∈ onSphere A := fun s hs => not_not.1 (q1 s ⟨hs.1, hs.2.trans hτ'.2⟩ (hs.2.trans_lt hlt))
    refine p2 (hlt.trans_le hτ.2) ?_
    have hnp : ∀ s ∈ Icc 0 τ', F s ≠ pole := fun s hs h => htar (subset_closure (h ▸ hin s hs))
    let S : Set ℂ := {z | pt z ∈ F '' Icc 0 τ'}
    have hS : IsPreconnected S := (isPreconnected_Icc.image _ hFc.continuousOn).preimage_of_isOpenMap OnePoint.coe_injective
      OnePoint.isOpenEmbedding_coe.isOpenMap (by
        rintro _ ⟨s, hs, rfl⟩
        rcases h : F s with _ | z
        · exact absurd h (hnp s hs)
        · exact ⟨z, rfl⟩)
    have h0S : (0 : ℂ) ∈ S := ⟨0, ⟨le_rfl, hτ'.1⟩, hc.1⟩
    have hSO : S ⊆ O := pre_sub hS H2.opn ⟨0, h0S, H2.zero⟩ (disjoint_left.2 fun z hz hz' => by
      obtain ⟨s, hs, h⟩ := hz
      have h2 : pt z ∈ closure half := h ▸ hc.2.2 ⟨s, ⟨hs.1, hs.2.trans hτ'.2⟩, rfl⟩
      exact H2.rim z hz' (closure_half_im' h2) (subset_closure (h ▸ hin s hs)))
    rcases h : F τ' with _ | z
    · exact absurd h (hnp τ' ⟨hτ'.1, le_rfl⟩)
    · exact ⟨z, hSO ⟨τ', ⟨hτ'.1, le_rfl⟩, h⟩, rfl⟩
  apply le_antisymm
  · by_contra hn
    have hlt := not_le.1 hn
    have h0 : 0 < τ' := lt_of_le_of_ne hτ'.1 fun h => by rw [← h, zero_mul] at hlt; exact absurd hτ.1 (not_le.2 hlt)
    have h2 : τ / τ' < ρ := by rw [div_lt_iff₀ h0]; linarith
    have h3 := r1 (τ / τ') ⟨div_nonneg hτ.1 h0.le, h2.le.trans hρ.2⟩ h2
    rw [mul_div_cancel₀ _ h0.ne'] at h3
    exact h3 (q2 (hlt.trans_le (mul_le_one₀ hτ'.2 hρ.1 hρ.2)))
  · by_contra hn
    have hlt := not_le.1 hn
    have h2 := q1 (τ' * ρ) (N11_1FinFin.scale_mem hτ' hρ) hlt
    rcases hρ.2.eq_or_lt with h | h
    · rw [h, mul_one] at hlt; exact absurd h1 (not_le.2 hlt)
    · exact h2 (r2 h)

end CriticalFK.P225
