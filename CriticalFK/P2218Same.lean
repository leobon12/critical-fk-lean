import CriticalFK.P2218Jump

/-! P2218, part 4: the last step of a slot (`Lv`), and two slots with one limit height and one limit time (`same_time`, `same_time0`). -/
set_option autoImplicit false
noncomputable section
open Set MeasureTheory Filter Topology
open scoped ENNReal NNReal Classical
namespace CriticalFK.P2218
open I01 S08 S03 S48 P1153 P1374 P1644 P1376 P2178
open P1798 (sg state_ex state_next)

variable {Ω : Type} [MeasurableSpace Ω] {y : RawSurfaceData Ω} {ω : Ω} {a : S12.Address} {v : S12.PrimaryNode} {n : S12.Address}

/-- The slot u of the side k has the label ℓ at the steps from f up to i, and is no slot at the step after i. -/
def Lv (y : RawSurfaceData Ω) (ω : Ω) (a : S12.Address) (k : Fin 2) (U : Filter ℕ) (f u ℓ i : ℕ → ℕ) : Prop :=
  ∀ᶠ j in U, f j ≤ i j ∧ (∀ m, f j ≤ m → m ≤ i j → On (y.primary.finite j ω) a k m (u j) (ℓ j)) ∧ ∀ ℓ', ¬ On (y.primary.finite j ω) a k (i j + 1) (u j) ℓ'

theorem lv_exists {k : Fin 2} {U : Filter ℕ} {f u ℓ : ℕ → ℕ} (h : ∀ᶠ j in U, On (y.primary.finite j ω) a k (f j) (u j) (ℓ j)) : ∃ i, Lv y ω a k U f u ℓ i := by
  refine ⟨fun j => if h : On (y.primary.finite j ω) a k (f j) (u j) (ℓ j) then (last_step h).choose else 0, h.mono fun j h => ?_⟩
  simp only [h, dite_true]
  exact (last_step h).choose_spec

theorem Lv.mono {k : Fin 2} {U U' : Filter ℕ} {f u ℓ i : ℕ → ℕ} (h : Lv y ω a k U f u ℓ i) (hU : U' ≤ U) : Lv y ω a k U' f u ℓ i := hU h

/-- A lower slot leaves later. -/
theorem Lv.order {k : Fin 2} {U : Filter ℕ} {f u u' ℓ ℓ' i i' : ℕ → ℕ} (h : Lv y ω a k U f u ℓ i) (h' : Lv y ω a k U f u' ℓ' i') (hu : ∀ᶠ j in U, u j ≤ u' j) : ∀ᶠ j in U, i' j ≤ i j := by
  filter_upwards [h, h', hu] with j ⟨a1, a2, a3⟩ ⟨b1, b2, b3⟩ h3
  by_contra hn
  obtain ⟨m, hm⟩ := (b2 (i j + 1) (by omega) (by omega)).down h3
  exact a3 m hm

/-- What happens at the last step. -/
theorem Ctx.off (C : Ctx y ω a v n) {k : Fin 2} {U : Filter ℕ} (hU : U ≤ atTop) {f u ℓ i : ℕ → ℕ} (h : Lv y ω a k U f u ℓ i) {θ : ℝ≥0} (hθ : (θ : ℝ≥0∞) < life v) (hi : Time y U i θ) :
    ∀ᶠ j in U, On (y.primary.finite j ω) a k (i j) (u j) (ℓ j) ∧ Len (y.primary.finite j ω) a k (i j + 1) ≤ u j := by
  filter_upwards [h, C.steps hU hθ hi] with j ⟨h1, h2, h3⟩ h4
  refine ⟨h2 _ h1 le_rfl, not_lt.1 fun h5 => ?_⟩
  obtain ⟨l, hl⟩ := on_of (state_next (List.getElem?_eq_getElem h4)) h5
  exact h3 l hl

theorem time_succ (hs : Tendsto y.primary.scale atTop atTop) {U : Filter ℕ} (hU : U ≤ atTop) {i : ℕ → ℕ} {θ : ℝ≥0} (hi : Time y U i θ) : Time y U (fun j => i j + 1) θ := by
  have h3 := hi.add (((tendsto_const_nhds (x := (1:ℝ))).div_atTop (T_atTop hs)).mono_left hU)
  rw [add_zero] at h3
  exact h3.congr fun j => by push_cast; rw [add_div]

variable (C : Ctx y ω a v n) {V : Ultrafilter ℕ} (hV : (V : Filter ℕ) ≤ atTop) {k : Fin 2} {θ : ℝ≥0} (hθ : (θ : ℝ≥0∞) < life v) {f u u' ℓ ℓ' i i' : ℕ → ℕ}
include C hV hθ

theorem Ctx.act_real (hi : Time y V i θ) : ∀ᶠ j in V, (edge y ω j (act (y.primary.finite j ω) a (i j))).Nonempty := by
  filter_upwards [C.steps hV hθ hi, hV C.ev] with j h1 ⟨h2, h3⟩
  obtain ⟨z, hz⟩ := state_ex (List.getElem?_eq_getElem h1)
  exact act_cell h2 h3 (act_of hz)

/-- **No loss away from the jump.** -/
theorem Ctx.same_side (h : Lv y ω a k V f u ℓ i) (h' : Lv y ω a k V f u' ℓ' i') (hi : Time y V i θ) (hi' : Time y V i' θ) {I : ℕ → ℕ} (hI : G (path v) θ ≠ 0 → At y.primary ω a v I θ)
    (hn : G (path v) θ ≠ 0 → ∀ᶠ j in V, max (i j) (i' j) < I j ∨ I j < min (i j) (i' j)) : Cl y ω V 0 ℓ ℓ' := by
  have hn' : ∀ᶠ j in (V : Filter ℕ), G (path v) θ ≠ 0 → max (i j) (i' j) < I j ∨ I j < min (i j) (i' j) := by
    by_cases h0 : G (path v) θ = 0
    · exact .of_forall fun j h => absurd h0 h
    · exact (hn h0).mono fun j h _ => h
  have b1 := C.off_act hV hθ hi hI (fun h0 => (hn h0).mono fun j h => by omega) (C.off hV h hθ hi)
  have b2 := C.off_act hV hθ hi' hI (fun h0 => (hn h0).mono fun j h => by omega) (C.off hV h' hθ hi')
  exact (b1.left (C.act_act hV hθ hi hi' hI hn') (C.act_real hV hθ hi)).left b2.symm (C.act_real hV hθ hi')

section levels
variable {h₀ : ℝ} (h : Lv y ω a k V f u ℓ i) (hi : Time y V i θ) (hu : Hgt y V u h₀) {I : ℕ → ℕ} (h0 : G (path v) θ ≠ 0) (hI : At y.primary ω a v I θ)
include h hi hu h0 hI

/-- A slot which leaves before the jump step has the level of the left limit. -/
theorem Ctx.lev_pre (hn : ∀ᶠ j in V, i j < I j) : Function.leftLim (sw v k) θ = h₀ := by
  have ho := C.off hV h hθ hi
  have l1 := lim_before C.base C.tree hθ h0 hI hV hi (hn.mono fun j h => h.le) k
  have l2 := lim_before C.base C.tree hθ h0 hI hV (time_succ C.base.scale hV hi) hn k
  exact le_antisymm (lim_le C.base.scale hV l2 hu (ho.mono fun j h => h.2)) (lim_le C.base.scale hV hu l1 (ho.mono fun j h => h.1.lt.le))

/-- A slot which leaves after the jump step has the level of the value. -/
theorem Ctx.lev_post (hn : ∀ᶠ j in V, I j < i j) : sw v k θ = h₀ := by
  have ho := C.off hV h hθ hi
  have l1 := lim_after C.base C.tree hθ h0 hI hV hi hn k
  have l2 := lim_after C.base C.tree hθ h0 hI hV (time_succ C.base.scale hV hi) (hn.mono fun j h => by omega) k
  exact le_antisymm (lim_le C.base.scale hV l2 hu (ho.mono fun j h => h.2)) (lim_le C.base.scale hV hu l1 (ho.mono fun j h => h.1.lt.le))

/-- A slot which leaves at the jump step. -/
theorem Ctx.lev_at (hn : ∀ᶠ j in V, i j = I j) : sw v k θ ≤ h₀ ∧ h₀ ≤ Function.leftLim (sw v k) θ := by
  have ho := C.off hV h hθ hi
  have l1 := lim_before C.base C.tree hθ h0 hI hV hi (hn.mono fun j h => h.le) k
  have l2 := lim_after C.base C.tree hθ h0 hI hV (time_succ C.base.scale hV hi) (hn.mono fun j h => by omega) k
  exact ⟨lim_le C.base.scale hV l2 hu (ho.mono fun j h => h.2), lim_le C.base.scale hV hu l1 (ho.mono fun j h => h.1.lt.le)⟩
end levels

theorem Ctx.lev_flat {h₀ : ℝ} (h : Lv y ω a k V f u ℓ i) (hi : Time y V i θ) (hu : Hgt y V u h₀) (h0 : G (path v) θ = 0) : sw v k θ = h₀ := by
  have ho := C.off hV h hθ hi
  have l1 := lim_flat C.base C.tree C.fine hθ h0 hV hi k
  have l2 := lim_flat C.base C.tree C.fine hθ h0 hV (time_succ C.base.scale hV hi) k
  exact le_antisymm (lim_le C.base.scale hV l2 hu (ho.mono fun j h => h.2)) (lim_le C.base.scale hV hu l1 (ho.mono fun j h => h.1.lt.le))

/-- **Two slots with one limit height and one limit time.** -/
theorem Ctx.same_time {c h₀ : ℝ} (hc : 0 ≤ c) (hK : ∀ i, Rnd y ω c (P873.child a i)) (h : Lv y ω a k V f u ℓ i) (h' : Lv y ω a k V f u' ℓ' i') (hi : Time y V i θ) (hi' : Time y V i' θ) (hu : Hgt y V u h₀) (hu' : Hgt y V u' h₀)
    (ho : ∀ᶠ j in V, u j ≤ u' j) : Cl y ω V c ℓ ℓ' := by
  by_cases h0 : G (path v) θ = 0
  · exact (C.same_side hV hθ h h' hi hi' (I := i) (fun h => absurd h0 h) (fun h => absurd h0 h)).le hc
  obtain ⟨I, hI⟩ := jump_at C.base C.tree hθ h0
  have tI : Time y V I θ := (at_tendsto C.base C.tree hI).mono_left hV
  have hs := C.base.scale
  have o := C.off hV h hθ hi
  have o' := C.off hV h' hθ hi'
  have tri : ∀ m : ℕ → ℕ, (∀ᶠ j in V, m j < I j) ∨ (∀ᶠ j in V, m j = I j) ∨ ∀ᶠ j in V, I j < m j := fun m => by
    rw [← Ultrafilter.eventually_or, ← Ultrafilter.eventually_or]; exact .of_forall fun j => lt_trichotomy _ _
  rcases tri i' with q' | q' | q' <;> rcases tri i with q | q | q
  · exact (C.same_side hV hθ h h' hi hi' (fun _ => hI) fun _ => by filter_upwards [q, q'] with j h1 h2 using .inl (max_lt h1 h2)).le hc
  · -- the upper slot leaves before the jump step, the lower one at it
    have e := C.lev_pre hV hθ h' hi' hu' h0 hI q'
    have l1 : Hgt y V (fun j => Len (y.primary.finite j ω) a k (I j)) h₀ := e ▸ lim_before C.base C.tree hθ h0 hI hV tI (.of_forall fun _ => le_rfl) k
    have b1 := C.jump_top hV hθ h0 hI hK hc (u := u) (ℓ := ℓ) (k := k) (by filter_upwards [o, q] with j h1 h2; rw [← h2]; exact h1) (diff_lim hu l1 hs hV)
    exact (b1.right (C.act_pre hV hθ hi' hI q').symm (C.act_real hV hθ tI)).right (C.off_act hV hθ hi' (fun _ => hI) (fun _ => q'.mono fun j h => h.ne) o').symm (C.act_real hV hθ hi')
  · -- the upper slot leaves before, the lower one after the jump step: the jump is on the other side
    have e := C.lev_pre hV hθ h' hi' hu' h0 hI q'
    have e' := C.lev_post hV hθ h hi hu h0 hI q
    obtain ⟨k', hne, hs'⟩ := other k
    have hst := hV (still_of C.base C.tree hne hs' hθ h0 hI (e.trans e'.symm))
    have tI1 : Time y V (fun j => I j + 1) θ := time_succ hs hV tI
    have b1 := C.off_act hV hθ hi (fun _ => hI) (fun _ => q.mono fun j h => h.ne') o
    have b2 := C.act_act hV hθ hi tI1 (fun _ => hI) (q.mono fun j h _ => .inr (by omega))
    have hon : ∀ᶠ j in V, 0 < Len (y.primary.finite j ω) a k (I j) ∧ Len (y.primary.finite j ω) a k (I j) = Len (y.primary.finite j ω) a k (I j + 1) := by
      filter_upwards [h, q, q', h', hst] with j h1 h2 h3 h4 h5
      exact ⟨Nat.zero_lt_of_lt (h1.2.1 (I j) (by have := h4.1; omega) h2.le).lt, h5⟩
    have b3 : Cl y ω V 0 (fun j => act (y.primary.finite j ω) a (I j + 1)) (fun j => act (y.primary.finite j ω) a (I j)) := by
      refine Cl.link C.fit hV 2 ?_
      filter_upwards [hon, C.steps hV hθ tI, hV C.ev] with j ⟨h1, h2⟩ h3 ⟨h4, h5⟩
      have he := List.getElem?_eq_getElem h3
      obtain ⟨z, hz⟩ := state_ex he
      obtain ⟨l, hl⟩ := on_of (k := k) hz (u := Len (y.primary.finite j ω) a k (I j) - 1) (by omega)
      have m1 := top_meet h4 h5 hl (by omega) (act_of hz)
      have m2 := top_meet h4 h5 (hl.keep he (by omega)) (by omega) (act_of (state_next he))
      exact (Link.one m2.symm).trans (Link.one m1)
    have b4 := C.act_pre hV hθ hi' hI q'
    have b5 := C.off_act hV hθ hi' (fun _ => hI) (fun _ => q'.mono fun j h => h.ne) o'
    exact ((((b1.left b2 (C.act_real hV hθ hi)).left b3 (C.act_real hV hθ tI1)).left b4.symm (C.act_real hV hθ tI)).left b5.symm (C.act_real hV hθ hi')).le hc
  · have := (h.order h' ho).and (q.and q')
    obtain ⟨j, h1, h2, h3⟩ := this.exists; omega
  · refine C.jump_pair hV hθ h0 hI hK hc (u := u) (u' := u') (k := k) ?_ ?_ (diff_lim hu hu' hs hV)
    · filter_upwards [o, q] with j h1 h2; rw [← h2]; exact h1
    · filter_upwards [o', q'] with j h1 h2; rw [← h2]; exact h1
  · -- the upper slot leaves at the jump step, the lower one after it
    have e := C.lev_post hV hθ h hi hu h0 hI q
    have tI1 : Time y V (fun j => I j + 1) θ := time_succ hs hV tI
    have l1 : Hgt y V (fun j => Len (y.primary.finite j ω) a k (I j + 1)) h₀ := e ▸ lim_after C.base C.tree hθ h0 hI hV tI1 (.of_forall fun j => Nat.lt_succ_self _) k
    have b1 := C.jump_bot hV hθ h0 hI hK hc (u := u') (ℓ := ℓ') (k := k) (by filter_upwards [o', q'] with j h1 h2; rw [← h2]; exact h1) (diff_lim hu' l1 hs hV)
    have b2 := C.act_act hV hθ hi tI1 (fun _ => hI) (q.mono fun j h _ => .inr (by omega))
    exact ((C.off_act hV hθ hi (fun _ => hI) (fun _ => q.mono fun j h => h.ne') o).left b2 (C.act_real hV hθ hi)).left b1.symm (C.act_real hV hθ tI1)
  · have := (h.order h' ho).and (q.and q')
    obtain ⟨j, h1, h2, h3⟩ := this.exists; omega
  · have := (h.order h' ho).and (q.and q')
    obtain ⟨j, h1, h2, h3⟩ := this.exists; omega
  · exact (C.same_side hV hθ h h' hi hi' (fun _ => hI) fun _ => by filter_upwards [q, q'] with j h1 h2 using .inr (lt_min h1 h2)).le hc

end CriticalFK.P2218
