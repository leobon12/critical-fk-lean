import CriticalFK.P1647Record

/-! P2256, part 1, limit paths: three things which a least length of a side can not be (`P1644.Win`, `mn`): the length at the last cut of its window, if this is a neutral time or the step before a jump (`end_ne`);
the length at the first cut of its window, if this is the start, a neutral time or the step after a jump (`begin_ne`); the length to which a later jump of this side leads (`jump_ne`). -/
set_option autoImplicit false
noncomputable section
open Set MeasureTheory Filter Topology
open scoped Classical ENNReal NNReal
namespace CriticalFK.P2256
open I01 S08 P1153 P1374 P143 P965 P1644 P1647

variable {Ω : Type} [MeasurableSpace Ω] {p : PrimaryData Ω} {ω : Ω} {a : S12.Address} {v : S12.PrimaryNode} {f f' : ℕ → ℕ} {x y : ℝ≥0}

/-- Two readings which agree infinitely often have the same limit. -/
theorem lim_eq {A B : ℕ → ℕ} {P : ℕ → ℝ} {c d : ℝ} (hA : Tendsto (fun j => (A j : ℝ) / P j) atTop (𝓝 c)) (hB : Tendsto (fun j => (B j : ℝ) / P j) atTop (𝓝 d)) (h : ∃ᶠ j in atTop, A j = B j) : c = d := by
  have hNB := frequently_iff_neBot.1 h
  refine tendsto_nhds_unique ((hA.mono_left inf_le_left).congr' ?_) (hB.mono_left (inf_le_left (b := 𝓟 {j | A j = B j})))
  filter_upwards [mem_inf_of_right (mem_principal_self _)] with j hj
  rw [show A j = B j from hj]

theorem time_le (g : Base p ω) (hv : (p.limit ω).tree a = .inr v) (C : Cut p ω a v f x) (C' : Cut p ω a v f' y) (h : ∀ᶠ j in atTop, f j ≤ f' j) : x ≤ y :=
  NNReal.coe_le_coe.1 (le_of_tendsto_of_tendsto (C.fin.tendsto g hv) (C'.fin.tendsto g hv) (by
    filter_upwards [h, (T_atTop g.scale).eventually_gt_atTop 0] with j r1 r2 using div_le_div_of_nonneg_right (by exact_mod_cast r1) r2.le))

/-- The least length is not the length at the end of the window. -/
theorem end_ne (g : Base p ω) (hv : (p.limit ω).tree a = .inr v) (hF : Fine (side (path v), life v)) (C : Cut p ω a v f x) (C' : Cut p ω a v f' y) (hlt : ∀ᶠ j in atTop, f j < f' j)
    (hy : G (path v) y ≠ 0 → At p ω a v f' y) (s : Fin 2) : ¬ ∃ᶠ j in atTop, mn p ω a f f' s j = len p ω a j (f' j) s := by
  intro hr
  have W : Win p ω a v f f' x y := ⟨C, C', hlt.mono fun j h => h.le⟩
  obtain ⟨s', hne, hs⟩ := other s
  obtain ⟨m, -, hm⟩ := mn_limit g hv hF W s
  have tf' := C'.fin.tendsto g hv
  have back : x < y → BackAt (sw v s) y m := fun h => ⟨x, h, fun r hr => above g hv hF W s hm hr.1 hr.2⟩
  by_cases h0 : G (path v) y = 0
  · rcases (time_le g hv C C' W.le).lt_or_eq with h | rfl
    · exact C'.no_loc h0 (zero_le.trans_lt h) s ⟨m, .inl (lim_eq hm (lim_flat g hv hF C'.lt h0 le_rfl tf' s) hr).symm, .inl (back h)⟩
    · obtain ⟨j, hj⟩ := hlt.exists
      exact hj.ne (C.same_flat C' h0 j)
  · have hI := hy h0
    rcases (time_le g hv C C' W.le).lt_or_eq with h | rfl
    · exact no_back hF hne hs C'.lt h0 (lim_eq hm (lim_before g hv C'.lt h0 hI le_rfl tf' (.of_forall fun _ => le_rfl) s) hr ▸ back h)
    · rcases C.at_jump g hv h0 hI with h2 | h2 <;>
      · obtain ⟨j, r2, r3⟩ := (h2.and hlt).exists
        omega

/-- The least length is not the length at the begin of the window. -/
theorem begin_ne (g : Base p ω) (hv : (p.limit ω).tree a = .inr v) (hF : Fine (side (path v), life v)) (C : Cut p ω a v f x) (C' : Cut p ω a v f' y) (hlt : ∀ᶠ j in atTop, f j < f' j)
    (hx : G (path v) x ≠ 0 → ∃ I, At p ω a v I x ∧ ∀ᶠ j in atTop, f j = I j + 1) (s : Fin 2) : ¬ ∃ᶠ j in atTop, mn p ω a f f' s j = len p ω a j (f j) s := by
  intro hr
  have W : Win p ω a v f f' x y := ⟨C, C', hlt.mono fun j h => h.le⟩
  obtain ⟨s', hne, hs⟩ := other s
  obtain ⟨m, -, hm⟩ := mn_limit g hv hF W s
  have tf := C.fin.tendsto g hv
  have fwd : x < y → FwdAt (sw v s) x m := fun h => ⟨y, h, fun r hr => above g hv hF W s hm hr.1 hr.2⟩
  by_cases h0 : G (path v) x = 0
  · rcases (time_le g hv C C' W.le).lt_or_eq with h | rfl
    · have e := lim_eq hm (lim_flat g hv hF C.lt h0 le_rfl tf s) hr
      rcases eq_or_lt_of_le (zero_le (a := x)) with rfl | hp
      · have k := fwd h
        rw [e] at k
        exact hF 0 0 0 C.lt ⟨s, s', hne, .inr (.inr (.inr (.inr (.inl k))))⟩
      · exact C.no_loc h0 hp s ⟨m, .inl e.symm, .inr (fwd h)⟩
    · obtain ⟨j, hj⟩ := hlt.exists
      exact hj.ne (C.same_flat C' h0 j)
  · obtain ⟨I, hI, hf⟩ := hx h0
    rcases (time_le g hv C C' W.le).lt_or_eq with h | rfl
    · exact no_fwd hF hne hs C.lt h0 (lim_eq hm (lim_after g hv C.lt h0 hI le_rfl tf (hf.mono fun j h => by omega) s) hr ▸ fwd h)
    · rcases C'.at_jump g hv h0 hI with h2 | h2 <;>
      · obtain ⟨j, r1, r2, r3⟩ := (hf.and (h2.and hlt)).exists
        omega

/-- The least length is not the length after a later jump of this side. -/
theorem jump_ne (g : Base p ω) (hv : (p.limit ω).tree a = .inr v) (hF : Fine (side (path v), life v)) (W : Win p ω a v f f' x y) {θ : ℝ≥0} (hθ : (θ : ℝ≥0∞) < life v) (h0 : G (path v) θ ≠ 0) {I : ℕ → ℕ} (hI : At p ω a v I θ)
    (hle : ∀ᶠ j in atTop, f' j ≤ I j) (s : Fin 2) (hJ : ∃ᶠ j in atTop, len p ω a j (I j) s ≠ len p ω a j (I j + 1) s) : ¬ ∃ᶠ j in atTop, mn p ω a f f' s j = len p ω a j (I j + 1) s := by
  intro hr
  obtain ⟨s', hne, hs⟩ := other s
  have hJ' : J (sw v s) θ := fun e => by
    obtain ⟨j, r1, r2⟩ := (hJ.and_eventually (still_of g hv hne hs hθ h0 hI e)).exists
    exact r1 r2
  obtain ⟨m, -, hm⟩ := mn_limit g hv hF W s
  have e := lim_eq hm (lim_after g hv hθ h0 hI le_rfl ((at_next h0 hI).tendsto g hv) (.of_forall fun j => Nat.lt_succ_self _) s) hr
  have K : Cut p ω a v I θ := ⟨at_here h0 hI, hθ, fun h => absurd h h0⟩
  have hyθ := time_le g hv W.last K hle
  set U := Ultrafilter.of (atTop : Filter ℕ)
  have hU : (U : Filter ℕ) ≤ atTop := Ultrafilter.of_le _
  obtain ⟨i, hi⟩ := mn_arg (p := p) (ω := ω) (a := a) f f' s
  have a₁ : ∀ᶠ j in U, f j ≤ i j ∧ i j ≤ f' j ∧ mn p ω a f f' s j = len p ω a j (i j) s := hU (W.le.mono hi)
  obtain ⟨θ₁, h₁, p1, p2, p3, p4, p5, -⟩ := seen g hv hF W s hU (a₁.mono fun j h => h.1) (a₁.mono fun j h => h.2.1)
  obtain rfl : h₁ = m := tendsto_nhds_unique (p5.congr' (a₁.mono fun j h => by simp only [h.2.2])) (hm.mono_left hU)
  have v₁ := p4.val g hv p3
  have v₂ : Val (sw v s) θ h₁ := .inl e.symm
  rcases (p2.trans hyθ).lt_or_eq with h | rfl
  · rcases special g hv hF W hs hm p1 p2 p3 v₁ with w | w
    · exact hF θ₁ θ h₁ hθ ⟨s, s', hne, .inr (.inr (.inr (.inr (.inr ⟨h, w, v₂⟩))))⟩
    · exact w θ hθ h.ne' v₂
  · rcases p4.jump h0 I hI with c | c
    · exact hJ' (c.2.symm.trans e)
    · obtain ⟨j, r1, r2, r3⟩ := (c.1.and (a₁.and (hU hle))).exists
      omega

end CriticalFK.P2256
