import CriticalFK.P612RootIntegral
import CriticalFK.P780Action
import CriticalFK.P615PlanDefs

/-! P1056, part 1: the two sides of a cut after the root is moved along the loop: explicit functions of the old sides and of the turning number. -/

set_option autoImplicit false
noncomputable section
open MeasureTheory Set Filter Topology IGBlueprint MoT
open scoped ENNReal NNReal Classical
namespace CriticalFK.P1056
open S49 ST3

theorem ne_of_unit {w : ℂ} (hw : ‖w‖ = 1) : w ≠ 0 := norm_ne_zero_iff.1 (by rw [hw]; norm_num)

/-- The loops seen after `z ↦ w z`. -/
def turnLoops (w : ℂ) (Γ : LoopCollection) : LoopCollection := mapCollection (P780.dil w).symm Γ

theorem loops_turn {a : ℂ → ℂ} {A : Set ℂ} {U : Set Sph} {Γ Δ : LoopCollection} {w : ℂ} (hw : ‖w‖ = 1)
    (hA : ∀ z ∈ A, w⁻¹ * z ∈ A) (h : LoopsThrough a A U Γ Δ) :
    LoopsThrough (fun z => a (w * z)) A U Γ (turnLoops w Δ) := by
  have w0 := ne_of_unit hw
  obtain ⟨e, he⟩ := h
  obtain ⟨m, hm⟩ := mapCollection_spec (P780.dil w).symm Δ
  unfold turnLoops
  refine ⟨m.symm.trans e, fun i => ?_⟩
  obtain ⟨j, rfl⟩ := m.surjective i
  have hj : occurrenceLoop (m j) = (occurrenceLoop j).map (P780.dil w).symm := hm j
  have hb : (m.symm.trans e) (m j) = e j := by simp
  rw [hb]
  change (occurrenceLoop (m j)).IsSimple ∧ (occurrenceLoop (m j)).trace ⊆ _ ∧ _ = _ '' (occurrenceLoop (m j)).trace
  rw [hj, P38.loop_map_trace]
  refine ⟨P38.loop_map_simple _ (he j).1, ?_, ?_⟩
  · rintro _ ⟨x, hx, rfl⟩
    obtain ⟨z, hz, rfl⟩ := (he j).2.1 hx
    exact ⟨w⁻¹ * z, hA z hz, (P780.back_pt w0 z).symm⟩
  · rw [(he j).2.2, image_image]
    refine image_congr fun x hx => ?_
    obtain ⟨z, hz, rfl⟩ := (he j).2.1 hx
    rw [P780.back_pt w0]
    change pt (a z) = pt (a (w * (w⁻¹ * z)))
    rw [mul_inv_cancel_left₀ w0]

theorem ring_turn {w : ℂ} (hw : ‖w‖ = 1) {r : ℝ} : ∀ z ∈ ring r, w⁻¹ * z ∈ ring r := fun z hz => by
  have : ‖w⁻¹ * z‖ = ‖z‖ := by rw [norm_mul, norm_inv, hw, inv_one, one_mul]
  change r < ‖w⁻¹ * z‖ ∧ ‖w⁻¹ * z‖ < 1
  rw [this]; exact hz

theorem chart_turn {r : ℝ} {U L : Set ℂ} {p w : ℂ} {a : ℂ → ℂ} (ha : RingChart r U L p a) (hw : ‖w‖ = 1) :
    RingChart r U L (a w) fun z => a (w * z) := by
  have hL : a w ∈ L := ha.edge ▸ mem_image_of_mem a hw
  obtain ⟨c, hc, h⟩ := P615.turn_chart ha.radius ha.hol ha.cont ha.inj ha.image ha.edge hL
  have e : a c = a w := by simpa using h.root
  have : c = w := ha.inj (Or.inr hc) (Or.inr hw) e
  rwa [this] at h

theorem conf_turn {w : ℂ} (hw : ‖w‖ = 1) (r : ℝ) : Conf (fun z => w * z) (ringWin r) (ringWin r) := by
  refine ⟨by fun_prop, fun _ _ _ _ he => mul_left_cancel₀ (ne_of_unit hw) he, ?_⟩
  rw [P615.points_ringWin]
  intro z hz
  change r < ‖w * z‖ ∧ ‖w * z‖ < 1
  rw [norm_mul, hw, one_mul]; exact hz

/-! ## The outside -/

/-- The clauses of `LoopHole.outer` which determine the outside. -/
def OuterAt (h : PField) (Γ : LoopCollection) (L : Loop) (p : ℂ) (O : Rim) : Prop := ∃ a, RingChart ‖O.1‖ (outside pWin L) (flat L.trace) p a ∧
  Tendsto (fun u => pt (a u)) (𝓝[ring ‖O.1‖] O.1) (𝓝 (pt 1)) ∧ O.2.1 = rimFields a O.1 h ∧
  LoopsThrough a (ring ‖O.1‖) (pt '' outside pWin L) Γ O.2.2

/-- The proof of `P612.rim_unique` uses only these clauses. -/
theorem outer_unique {h : PField} {Γ : LoopCollection} {L : Loop} {p : ℂ} {O O' : Rim} (hs : L.IsSimple) (hsub : L.trace ⊆ pt '' points pWin)
    (h0 : S08.surroundsZero L) (H : OuterAt h Γ L p O) (H' : OuterAt h Γ L p O') : O = O' := by
  obtain ⟨a, ha, hlim, hfields, hloops⟩ := H
  obtain ⟨b, hb, hlim', hfields', hloops'⟩ := H'
  have hp : p ∈ flat L.trace := by
    rw [← ha.edge, ← ha.root]
    exact mem_image_of_mem a (by show ‖(1 : ℂ)‖ = 1; simp)
  obtain ⟨r, c, hc⟩ := P615.exists_outer hs hsub h0 hp
  have hci := P612.full_outer_inj hsub hc
  obtain ⟨hra, hea⟩ := P615.chart_unique hc.toRingChart hc.full hci ha
  obtain ⟨hrb, heb⟩ := P615.chart_unique hc.toRingChart hc.full hci hb
  have qlim (q : ℂ) (f : ℂ → ℂ) (hn : ‖q‖ = r) (he : EqOn f c (ring ‖q‖ ∪ S04.boundaryCircle))
      (hl : Tendsto (fun u => pt (f u)) (𝓝[ring ‖q‖] q) (𝓝 (pt 1))) : c q = 1 := by
    have hq : q ∈ P615.cring r := ⟨hn.ge, hn.le.trans hc.radius.2.le⟩
    have : (𝓝[ring ‖q‖] q).NeBot := by
      rw [hn]
      exact mem_closure_iff_nhdsWithin_neBot.1 (P612.inner_edge_closure hc.pos hc.radius.2 hn)
    have hct : Tendsto c (𝓝[ring ‖q‖] q) (𝓝 (c q)) :=
      (hc.full q hq).mono (by intro z hz; rw [hn] at hz; exact ⟨hz.1.le, hz.2.le⟩)
    have hpt := (OnePoint.continuous_coe.tendsto (c q)).comp hct
    apply OnePoint.coe_injective
    exact tendsto_nhds_unique hpt (hl.congr' (by
      filter_upwards [self_mem_nhdsWithin] with z hz
      exact congrArg pt (he (Or.inl hz))))
  have hq : O.1 = O'.1 := hci ⟨hra.ge, hra.le.trans hc.radius.2.le⟩ ⟨hrb.ge, hrb.le.trans hc.radius.2.le⟩
    ((qlim O.1 a hra hea hlim).trans (qlim O'.1 b hrb heb hlim').symm)
  have he : EqOn a b (ring ‖O.1‖ ∪ S04.boundaryCircle) := by
    rw [← hq] at heb
    exact hea.trans heb.symm
  apply Prod.ext hq
  apply Prod.ext
  · rw [hfields, hfields', ← hq]
    funext n
    unfold rimFields
    split_ifs with hn
    · apply S03S2.chg_congr'
      rw [P615.points_ringWin]
      intro z hz
      exact he (Or.inl ⟨hn.trans_lt hz.1, hz.2⟩)
    · rfl
  · rw [← hq] at hloops' hb
    exact P612.loopsBy_unique (P612.atInfinity_injOn (hb.inj.mono subset_union_left))
      (P612.loopsBy_congr (P612.atInfinity_eqOn (he.mono subset_union_left)) hloops) hloops'

/-- The outside turned by `w`. -/
def turnRim (w : ℂ) (O : Rim) : Rim :=
  (w⁻¹ * O.1, fun n => if ‖O.1‖ ≤ radius n then chg 2 (ringWin (radius n)) (fun z => w * z) (O.2.1 n) else 0, turnLoops w O.2.2)

theorem outer_turn {h : PField} {Γ : LoopCollection} {L : Loop} {p w : ℂ} {O : Rim} {a : ℂ → ℂ} (hw : ‖w‖ = 1)
    (ha : RingChart ‖O.1‖ (outside pWin L) (flat L.trace) p a) (hlim : Tendsto (fun u => pt (a u)) (𝓝[ring ‖O.1‖] O.1) (𝓝 (pt 1)))
    (hf : O.2.1 = rimFields a O.1 h) (hl : LoopsThrough a (ring ‖O.1‖) (pt '' outside pWin L) Γ O.2.2) :
    OuterAt h Γ L (a w) (turnRim w O) := by
  have hn : ‖(turnRim w O).1‖ = ‖O.1‖ := by
    change ‖w⁻¹ * O.1‖ = _
    rw [norm_mul, norm_inv, hw, inv_one, one_mul]
  refine ⟨fun z => a (w * z), ?_, ?_, ?_, ?_⟩
  · rw [hn]; exact chart_turn ha hw
  · rw [hn]
    refine hlim.comp (tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩)
    · have hc : Continuous fun z : ℂ => w * z := by fun_prop
      have := hc.tendsto (w⁻¹ * O.1)
      rw [mul_inv_cancel_left₀ (ne_of_unit hw)] at this
      exact this.mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with z hz
      change ‖O.1‖ < ‖w * z‖ ∧ ‖w * z‖ < 1
      rw [norm_mul, hw, one_mul]; exact hz
  · funext n
    change (if ‖O.1‖ ≤ radius n then chg 2 (ringWin (radius n)) (fun z => w * z) (O.2.1 n) else 0) = rimFields _ (turnRim w O).1 h n
    unfold rimFields
    rw [hn, hf]
    unfold rimFields
    split_ifs with hr
    · have hsub : ring (radius n) ⊆ ring ‖O.1‖ := fun z hz => ⟨hr.trans_lt hz.1, hz.2⟩
      have hac : Conf a (ringWin (radius n)) pWin := by
        refine ⟨?_, ?_, ?_⟩ <;> rw [P615.points_ringWin]
        · exact ha.hol.mono hsub
        · exact ha.inj.mono (hsub.trans subset_union_left)
        · exact fun z hz => (show a z ∈ outside pWin L from ha.image ▸ mem_image_of_mem a (hsub hz)).1
      exact chg_comp 2 hac (conf_turn hw _) h
    · rfl
  · rw [hn]; exact loops_turn hw (ring_turn hw) hl

/-- **The outside at the new root.** -/
theorem rim_turn {h : PField} {Γ : LoopCollection} {L : Loop} {z z₁ : ℂ} {O O₁ : Rim} {I I₁ : Core} {t : ℝ} {n : ℕ} (hn : ‖O.1‖ ≤ radius n)
    (H : LoopHole pWin (pt 1) h Γ L z O I) (hz : P615.AtLabel L z I t z₁) (H₁ : LoopHole pWin (pt 1) h Γ L z₁ O₁ I₁) :
    O₁ = turnRim (label 2 (O.2.1 n) (-t)) O := by
  obtain ⟨b, hb, rfl⟩ := hz
  obtain ⟨a, ha, hlim, hf, hl, -⟩ := H.outer
  have e := (H.match_len n hn).2 a b ha hb t
  have hw : ‖label 2 (O.2.1 n) (-t)‖ = 1 := P91.label_mem _ (x := 1) (show ‖(1 : ℂ)‖ = 1 from norm_one) _
  obtain ⟨a₁, h1, h2, h3, h4, -⟩ := H₁.outer
  refine outer_unique H.simple H.sub H.around ⟨a₁, h1, h2, h3, h4⟩ ?_
  rw [e]
  exact outer_turn hw ha hlim hf hl

theorem exists_radius {x : ℝ} (hx : x < 1) (h0 : 0 ≤ x) : ∃ n, x ≤ radius n := by
  obtain ⟨q, h1, h2⟩ := exists_rat_btwn hx
  obtain ⟨n, hn⟩ := radius_surj q (by exact_mod_cast h0.trans h1.le) (by exact_mod_cast h2)
  exact ⟨n, hn ▸ h1.le⟩

/-! ## The inside -/

/-- **The inside at the new root.** -/
theorem core_turn {h : PField} {Γ : LoopCollection} {L : Loop} {z z₁ : ℂ} {O O₁ : Rim} {I I₁ : Core} {t : ℝ}
    (H : LoopHole pWin (pt 1) h Γ L z O I) (hz : P615.AtLabel L z I t z₁) (H₁ : LoopHole pWin (pt 1) h Γ L z₁ O₁ I₁) :
    I₁ = (moveRoot 2 t I.1, turnLoops (label 2 I.1 t) I.2) := by
  obtain ⟨b, hb, rfl⟩ := hz
  have hp : pole ∉ L.trace := by
    intro hp
    obtain ⟨z, -, he⟩ := H.sub hp
    exact OnePoint.coe_ne_infty z he
  have hw : ‖label 2 I.1 t‖ = 1 := P91.label_mem _ (x := 1) (show ‖(1 : ℂ)‖ = 1 from norm_one) _
  obtain ⟨a, ha, hI, hl, -⟩ := H.inner
  obtain ⟨a₁, h1, hI₁, hl₁, -⟩ := H₁.inner
  have hab := P612.inner_chart_unique H.simple hp H.around ha hb
  have hrw : b (label 2 I.1 t) = a (label 2 I.1 t) := (hab (Or.inr hw)).symm
  rw [hrw] at h1
  have he := P612.inner_chart_unique H.simple hp H.around h1 (chart_turn ha hw)
  apply Prod.ext
  · change I₁.1 = chg 2 pWin (fun u => label 2 I.1 t * u) I.1
    have hr := P612.inner_field_rotation (h := h) (p' := a (label 2 I.1 t)) ha (P613.inner_in_window (Or.inl rfl) H.simple H.sub) hw he
    rw [← hI] at hr
    exact hI₁.trans hr
  · exact P612.loopsBy_unique (P612.atInfinity_injOn ((chart_turn ha hw).inj.mono subset_union_left))
      (P612.loopsBy_congr (P612.atInfinity_eqOn (he.mono subset_union_left)) hl₁) (loops_turn hw (ring_turn hw) hl)

end CriticalFK.P1056
