import CriticalFK.P1644

/-! P1647: a strict new minimum of a side at a cut can only be the step after a large jump. -/
noncomputable section
open Set MeasureTheory Filter Topology
open scoped Classical ENNReal NNReal
namespace CriticalFK.P1647
open I01 S08 P1153 P1374 P143 P965 P1644

variable {Ω : Type} [MeasurableSpace Ω] {p : PrimaryData Ω} {ω : Ω} {a : S12.Address} {v : S12.PrimaryNode}

/-- At a cut `f'` the side is below all its lengths since the cut `f`. -/
def Rec (p : PrimaryData Ω) (ω : Ω) (a : S12.Address) (f f' : ℕ → ℕ) (s : Fin 2) (j : ℕ) : Prop :=
  ∀ i, f j ≤ i → i < f' j → len p ω a j (f' j) s < len p ω a j i s

theorem rec_jump (g : Base p ω) (hv : (p.limit ω).tree a = .inr v) (hF : Fine (side (path v), life v)) {f f' : ℕ → ℕ} {x y : ℝ≥0}
    (C : Cut p ω a v f x) (C' : Cut p ω a v f' y) (hlt : ∀ᶠ j in atTop, f j < f' j) (s : Fin 2) (hr : ∃ᶠ j in atTop, Rec p ω a f f' s j) :
    ∃ I, G (path v) y ≠ 0 ∧ At p ω a v I y ∧ (∀ᶠ j in atTop, f' j = I j + 1) ∧ ∀ᶠ j in atTop, f j ≤ I j := by
  have W : Win p ω a v f f' x y := ⟨C, C', hlt.mono fun j h => h.le⟩
  obtain ⟨s', hne, hs⟩ := other s
  obtain ⟨m, -, hm⟩ := mn_limit g hv hF W s
  have tf := C.fin.tendsto g hv
  have tf' := C'.fin.tendsto g hv
  have hxy : x ≤ y := NNReal.coe_le_coe.1 (le_of_tendsto_of_tendsto tf tf' (by
    filter_upwards [hlt, (T_atTop g.scale).eventually_gt_atTop 0] with j r1 r2 using div_le_div_of_nonneg_right (by exact_mod_cast r1.le) r2.le))
  -- the limit of the least length is the limit of the length at the cut
  have val : ∀ {h : ℝ}, Tendsto (fun j => (len p ω a j (f' j) s : ℝ) / p.scale j) atTop (𝓝 h) → h = m := fun {h} hh => by
    have hNB := frequently_iff_neBot.1 hr
    refine tendsto_nhds_unique ((hh.mono_left inf_le_left).congr' ?_) (hm.mono_left (inf_le_left (b := 𝓟 {j | Rec p ω a f f' s j})))
    filter_upwards [(hlt.filter_mono inf_le_left : ∀ᶠ j in atTop ⊓ 𝓟 {j | Rec p ω a f f' s j}, f j < f' j),
      mem_inf_of_right (mem_principal_self _)] with j r1 r2
    have r2 : Rec p ω a f f' s j := r2
    obtain ⟨i, hi⟩ := mn_arg (p := p) (ω := ω) (a := a) f f' s
    obtain ⟨q1, q2, q3⟩ := hi j r1.le
    have q4 := mn_le (p := p) (ω := ω) (a := a) (s := s) r1.le le_rfl
    have : len p ω a j (f' j) s ≤ len p ω a j (i j) s := by
      rcases q2.lt_or_eq with q | q
      · exact (r2 _ q1 q).le
      · rw [q]
    rw [show mn p ω a f f' s j = len p ω a j (f' j) s by omega]
  have back : x < y → BackAt (sw v s) y m := fun h => ⟨x, h, fun r hr => above g hv hF W s hm hr.1 hr.2⟩
  by_cases h0 : G (path v) y = 0
  · exfalso
    rcases hxy.lt_or_eq with h | rfl
    · have e := val (lim_flat g hv hF C'.lt h0 le_rfl tf' s)
      exact C'.no_loc h0 (zero_le.trans_lt h) s ⟨m, .inl e, .inl (back h)⟩
    · obtain ⟨j, hj⟩ := hlt.exists
      exact hj.ne (C.same_flat C' h0 j)
  · obtain ⟨I, hI⟩ := jump_at g hv C'.lt h0
    rcases C'.at_jump g hv h0 hI with h1 | h1
    · exfalso
      rcases hxy.lt_or_eq with h | rfl
      · have e := val (lim_before g hv C'.lt h0 hI le_rfl tf' (h1.mono fun j h => h.le) s)
        exact no_back hF hne hs C'.lt h0 (e ▸ back h)
      · rcases C.at_jump g hv h0 hI with h2 | h2 <;>
        · obtain ⟨j, r1, r2, r3⟩ := (h1.and (h2.and hlt)).exists
          omega
    · exact ⟨I, h0, hI, h1, by filter_upwards [h1, hlt] with j r1 r2; omega⟩

/-- **Whether the step after a jump goes below the earlier lengths settles**, and if it does it takes many slots. -/
theorem rec_settle (g : Base p ω) (hv : (p.limit ω).tree a = .inr v) (hF : Fine (side (path v), life v)) {f I : ℕ → ℕ} {x y : ℝ≥0}
    (C : Cut p ω a v f x) (hy : (y : ℝ≥0∞) < life v) (h0 : G (path v) y ≠ 0) (hI : At p ω a v I y) (hle : ∀ᶠ j in atTop, f j ≤ I j) (s : Fin 2) :
    (∀ᶠ j in atTop, ¬ len p ω a j (I j + 1) s < mn p ω a f I s j) ∨
    ∀ᶠ j in atTop, len p ω a j (I j + 1) s < mn p ω a f I s j ∧ len p ω a j (I j + 1) s + 2 ≤ len p ω a j (I j) s := by
  have K : Cut p ω a v I y := ⟨at_here h0 hI, hy, fun h => absurd h h0⟩
  have K' : Cut p ω a v (fun j => I j + 1) y := ⟨at_next h0 hI, hy, fun h => absurd h h0⟩
  have one : ∀ j, mn p ω a (fun j => I j + 1) (fun j => I j + 1) s j = len p ω a j (I j + 1) s := fun j => by
    obtain ⟨i, hi⟩ := mn_arg (p := p) (ω := ω) (a := a) (fun j => I j + 1) (fun j => I j + 1) s
    obtain ⟨q1, q2, q3⟩ := hi j le_rfl
    rw [q3, le_antisymm q2 q1]
  have hD := sharp_mn g hv hF C K K' K' s
  simp only [one] at hD
  have key : (∀ᶠ j in atTop, len p ω a j (I j + 1) s < mn p ω a f I s j) →
      ∀ᶠ j in atTop, len p ω a j (I j + 1) s < mn p ω a f I s j ∧ len p ω a j (I j + 1) s + 2 ≤ len p ω a j (I j) s := by
    intro h
    have h' : ∀ᶠ j in atTop, len p ω a j (I j + 1) s < len p ω a j (I j) s := by
      filter_upwards [h, hle] with j r1 r2 using r1.trans_le (mn_le r2 le_rfl)
    obtain ⟨s', hne, hs⟩ := other s
    have hJ : Function.leftLim (sw v s) y ≠ sw v s y := fun e => by
      obtain ⟨j, r1, r2⟩ := (h'.and (still_of g hv hne hs hy h0 hI e)).exists
      omega
    have t1 := lim_before g hv hy h0 hI le_rfl (at_tendsto g hv hI) (.of_forall fun _ => le_rfl) s
    have t2 := lim_after g hv hy h0 hI le_rfl ((at_next h0 hI).tendsto g hv) (.of_forall fun j => Nat.lt_succ_self _) s
    have hP := g.scale.eventually_gt_atTop 0
    have h1 : sw v s y ≤ Function.leftLim (sw v s) y := le_of_tendsto_of_tendsto t2 t1 (by
      filter_upwards [h', hP] with j r1 r2 using div_le_div_of_nonneg_right (by exact_mod_cast r1.le) r2.le)
    have h2 := (t1.sub t2).pos_mul_atTop (sub_pos.2 (lt_of_le_of_ne h1 hJ.symm)) g.scale
    filter_upwards [h, h2.eventually_ge_atTop 2, hP] with j r1 r2 r3
    refine ⟨r1, ?_⟩
    have r4 : (len p ω a j (I j) s : ℝ) - len p ω a j (I j + 1) s ≥ 2 := by
      calc _ = ((len p ω a j (I j) s : ℝ) / p.scale j - len p ω a j (I j + 1) s / p.scale j) * p.scale j := by field_simp
        _ ≥ 2 := r2
    have : (len p ω a j (I j + 1) s : ℝ) + 2 ≤ len p ω a j (I j) s := by linarith
    exact_mod_cast this
  rcases hD with ⟨c, h⟩ | h | h
  · by_cases hp : 0 < c
    · exact .inr (key (h.mono fun j hj => by dsimp only at hj; omega))
    · exact .inl (h.mono fun j hj => by dsimp only at hj; omega)
  · exact .inr (key ((h.eventually_gt_atTop 0).mono fun j hj => by omega))
  · exact .inl ((h.eventually_lt_atBot 0).mono fun j hj => by omega)

end CriticalFK.P1647
