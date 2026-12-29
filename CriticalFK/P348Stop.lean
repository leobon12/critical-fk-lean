import CriticalFK.P348HitSel

/-! P348: at the first generation with a high reading, either something rare has happened or most levels were met well. -/
noncomputable section
open Set MeasureTheory ProbabilityTheory Filter Topology IGBlueprint
open scoped ENNReal NNReal Classical BigOperators
namespace CriticalFK.P348
open MoT.S03S2 S10 S15
variable {g : ShellGeometry} {e : Env} {c : Cl e} {V : Type*} [MeasurableSpace V] {C : Ch e V} {M' : ℝ → ℝ} {mm : ℝ} {δ : ℝ≥0∞}

/-- The reading of a lattice point. -/
def AA (μ : ℝ) (M : ℕ) (Ro : ℝ) {Rb : ℝ} (s : Om Rb) (j : ℕ) (n : ℤ × ℤ) : ℝ :=
  -(quantumCircle s.1.1 (lat μ M j n) (rr M j * Ro) + 2 * Real.log (rr M j))

namespace Link

/-- **At the first high reading.** -/
theorem stop (K : Link g c C) (O : C.Ok M' mm δ) {s : Om c.Rb} (F : c.Fine C s) {b : ℝ} (hb0 : 0 ≤ b) (hb : C.P.u C.P.n - C.P.w ≤ b)
    (hu : C.P.u0 ≤ b) {k : ℕ} (hk : 5 / 4 * b ≤ AA g.gridMesh c.M e.Ro s k (c.kk k))
    (hlt : ∀ j < k, AA g.gridMesh c.M e.Ro s j (c.kk j) < 5 / 4 * b) :
    (k = 0 ∧ C.P.u0 ≤ (c.q0 s.1).1.x) ∨
    (C.P.u0 ≤ (c.q0 s.1).1.x ∧ (c.q C s k).1.x ≤ 5 / 4 * b + 8 * (c.q C s (k + 1)).1.p) ∨
    ((c.q C s k).1.x ≤ 5 / 4 * b + 8 * (c.q C s (k + 1)).1.p ∧ b / 4 ≤ 8 * (c.q C s (k + 1)).1.p) ∨
    ((c.q0 s.1).1.x < C.P.u0 ∧ C.P.n ≤ (c.q C s k).1.l ∧ (c.q C s k).1.x ≤ 3 / 2 * b) := by
  have hOk := O.good.ok
  have hw : 0 < C.P.w := by linarith [hOk.w]
  have hp : ∀ j, 0 ≤ (c.q C s j).1.p := fun j => (F.hinv j).1
  have hY : ∀ j, 0 ≤ C.Ys (c.zn s) j := fun j => (abs_nonneg _).trans ((e.noise O.M0 O.mom (O.Vs j)).le (c.zn s j))
  have hps : ∀ j, (c.q C s (j + 1)).1.p = (c.q C s j).1.p / 2 + C.Ys (c.zn s) j := fun j => Par.next_p _ _ _
  have hxs : ∀ j, (c.q C s (j + 1)).1.x ≤ (c.q C s j).1.x + C.Ys (c.zn s) j := fun j => by
    have h1 : (c.q C s (j + 1)).1.x = (c.q C s j).1.x + Ch.ξ (c.zn s j) := by
      change (C.P.next _ _ _).x = _
      unfold Par.next; split_ifs <;> rfl
    rw [h1]
    have := (le_abs_self _).trans ((e.noise O.M0 O.mom (O.Vs j)).le (c.zn s j))
    change Ch.ξ (c.zn s j) ≤ C.Ys (c.zn s) j at this
    linarith
  have hA : ∀ j, |AA g.gridMesh c.M e.Ro s j (c.kk j) - (c.q C s j).1.x| ≤ (c.q C s j).1.p + C.Ys (c.zn s) j := fun j => by
    have := K.circ0 O F j
    unfold Par.e at this; rwa [K.C0, one_mul] at this
  have hkk := abs_le.1 (hA k)
  have h1 := hps k; have h2 := hp k; have h3 := hY k
  by_cases hx0 : C.P.u0 ≤ (c.q0 s.1).1.x
  · rcases Nat.eq_zero_or_pos k with h0 | h0
    · exact Or.inl ⟨h0, hx0⟩
    · obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
      have h4 := abs_le.1 (hA j)
      have h5 := hlt j (by omega); have h6 := hps j; have h7 := hxs j; have h8 := hp j; have h9 := hY j
      exact Or.inr (Or.inl ⟨hx0, by linarith [h4.1, h4.2]⟩)
  · have hx0' := not_le.1 hx0
    have hup : (c.q C s k).1.x ≤ 5 / 4 * b + 8 * (c.q C s (k + 1)).1.p := by
      rcases Nat.eq_zero_or_pos k with h0 | h0
      · subst h0
        have : (c.q C s 0).1.x = (c.q0 s.1).1.x := rfl
        rw [this]; linarith [hp 1, hp (0 + 1)]
      · obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
        have h4 := abs_le.1 (hA j)
        have h5 := hlt j (by omega); have h6 := hps j; have h7 := hxs j; have h8 := hp j; have h9 := hY j
        linarith [h4.1, h4.2]
    by_cases hbig : b / 4 ≤ 8 * (c.q C s (k + 1)).1.p
    · exact Or.inr (Or.inr (Or.inl ⟨hup, hbig⟩))
    · have hbig' := not_le.1 hbig
      refine Or.inr (Or.inr (Or.inr ⟨hx0', ?_, by linarith⟩))
      have hinv : C.P.Inv (c.q0 s.1).1 := by
        refine ⟨?_, hp 0, fun h => h.elim⟩
        unfold Par.d Par.u; change 0 < C.P.u0 + C.P.w * ((0 : ℕ) : ℝ) - (c.q0 s.1).1.x; push_cast; linarith
      have h4 := Par.all_passed (P := C.P) (ξ := fun j => Ch.ξ (c.zn s j)) (Y := C.Ys (c.zn s)) hOk hinv hY (m := k) (by
        rw [← Ch.orb_fst C]
        change _ ≤ (c.q C s k).1.x
        linarith [hkk.1, hkk.2])
      rwa [← Ch.orb_fst C] at h4

/-- The point lies in the square and in the hole of its codes. -/
theorem in_hole (K : Link g c C) (hm : g.gridMesh ≤ g.inner - g.clearance) {x : ℂ} {j : ℕ}
    (h : c.kk j = (ci g.gridMesh c.M x.re j, ci g.gridMesh c.M x.im j)) (i : ℤ) :
    inAncestry g x (gridShell g (cd c.k0 j (c.kk j) i)) ∧ x ∈ shellHole g (gridShell g (cd c.k0 j (c.kk j) i)) := by
  have hμ := K.mesh.1
  have hr := rr_pos c.hM2 j
  have h1 := ci_near hμ c.hM2 x.re j; have h2 := ci_near hμ c.hM2 x.im j
  have e1 : (x - lat g.gridMesh c.M j (c.kk j)).re = x.re - g.gridMesh * rr c.M j * ci g.gridMesh c.M x.re j := by
    rw [Complex.sub_re, lat_re, h]
  have e2 : (x - lat g.gridMesh c.M j (c.kk j)).im = x.im - g.gridMesh * rr c.M j * ci g.gridMesh c.M x.im j := by
    rw [Complex.sub_im, lat_im, h]
  rw [K.shell]
  refine ⟨⟨by rw [e1]; exact h1, by rw [e2]; exact h2⟩, ?_⟩
  change dist x (lat g.gridMesh c.M j (c.kk j)) < (g.inner - g.clearance) * rr c.M j
  rw [dist_eq_norm]
  have h0 := mul_pos hμ hr
  have h3 : ‖x - lat g.gridMesh c.M j (c.kk j)‖ < g.gridMesh * rr c.M j := by
    refine lt_of_pow_lt_pow_left₀ 2 h0.le ?_
    rw [Complex.sq_norm, Complex.normSq_apply, e1, e2]
    have q1 := sq_le_sq' (abs_le.1 h1).1 (abs_le.1 h1).2
    have q2 := sq_le_sq' (abs_le.1 h2).1 (abs_le.1 h2).2
    nlinarith
  exact h3.trans_le (mul_le_mul_of_nonneg_right hm hr.le)

/-- **Few levels not met well: many selected codes around x.** -/
theorem many (K : Link g c C) (O : C.Ok M' mm δ) {s : Om c.Rb} (F : c.Fine C s) (hm : g.gridMesh ≤ g.inner - g.clearance)
    {k J : ℕ} {R Rc ρ ζ : ℝ} (hkJ : k ≤ J) (hbox : ∀ j, c.kk j ∈ box R g.gridMesh c.M j) (hinj : Function.Injective C.lab)
    (hρ : ∀ l, C.lab l ∈ C.G → ∀ j < k, C.P.u l - C.P.w / 4 ≤ AA g.gridMesh c.M e.Ro s j (c.kk j) → rr c.M j ≤ ρ)
    (hG : 2 * ζ ≤ (((Finset.range C.P.n).filter fun l => C.lab l ∈ C.G).card : ℝ))
    (hz : ¬ ζ ≤ (((Finset.range C.P.n).filter fun l => ¬ C.P.Hit (c.q0 s.1).1 (fun j => Ch.ξ (c.zn s j)) (C.Ys (c.zn s))
      (fun j => C.φ j (c.q C s j) (c.zn s j)) k l).card : ℝ))
    {x : ℂ} (hxR : ‖x‖ ≤ Rc) (hx : ∀ j ≤ k, c.kk j = (ci g.gridMesh c.M x.re j, ci g.gridMesh c.M x.im j)) :
    ζ ≤ (((sel g c.k0 C.P.L (C.P.w / 4) (cand g c.k0 J R Rc ρ C.G) (qO s) (sucO C.t g s)).filter
      (fun d => inAncestry g x (gridShell g d) ∧ x ∈ shellHole g (gridShell g d))).card : ℝ) := by
  set S := sel g c.k0 C.P.L (C.P.w / 4) (cand g c.k0 J R Rc ρ C.G) (qO s) (sucO C.t g s) with hS
  set Ht : ℕ → Prop := fun l => C.P.Hit (c.q0 s.1).1 (fun j => Ch.ξ (c.zn s j)) (C.Ys (c.zn s)) (fun j => C.φ j (c.q C s j) (c.zn s j)) k l with hHt
  set A := (Finset.range C.P.n).filter fun l => C.lab l ∈ C.G with hA
  set B := (Finset.range C.P.n).filter fun l => ¬ Ht l with hB
  have h1 : ∀ l ∈ A.filter Ht, ∃ j < k, cd c.k0 j (c.kk j) (C.lab l) ∈ S := fun l hl => by
    obtain ⟨hl1, hl2⟩ := Finset.mem_filter.1 hl
    have hl3 := (Finset.mem_filter.1 hl1).2
    have hRc : ∀ j < k, ‖lat g.gridMesh c.M j (c.kk j)‖ ≤ Rc + g.gridMesh * rr c.M j := fun j hj => by
      have h2 : ‖lat g.gridMesh c.M j (c.kk j) - x‖ ≤ g.gridMesh * rr c.M j := by rw [hx j hj.le]; exact cpt_near K.mesh.1 c.hM2 x j
      have h3 : ‖lat g.gridMesh c.M j (c.kk j)‖ ≤ ‖lat g.gridMesh c.M j (c.kk j) - x‖ + ‖x‖ := by
        simpa using norm_add_le (lat g.gridMesh c.M j (c.kk j) - x) x
      linarith
    refine K.hit_sel O F hl3 hkJ hbox hRc (fun j hj a1 a2 => hρ l hl3 j hj ?_) hl2
    have e1 : C.P.path (c.q0 s.1).1 (fun j => Ch.ξ (c.zn s j)) (C.Ys (c.zn s)) j = (c.q C s j).1 := (Ch.orb_fst C _ _ j).symm
    rw [e1] at a1 a2
    have a3 := abs_le.1 (K.circ0 O F j); have a4 := abs_le.1 a1
    unfold AA; linarith [a3.1, a4.1]
  choose! f hf1 hf2 using h1
  have h2 : (A.filter Ht).card ≤ (S.filter (fun d => inAncestry g x (gridShell g d) ∧ x ∈ shellHole g (gridShell g d))).card := by
    refine Finset.card_le_card_of_injOn (fun l => cd c.k0 (f l) (c.kk (f l)) (C.lab l)) (fun l hl => ?_) fun l hl l' hl' h => ?_
    · exact Finset.mem_filter.2 ⟨hf2 l hl, K.in_hole hm (hx _ (hf1 l hl).le) _⟩
    · exact hinj (cd_inj c.hk0 h).2.2
  have h3 : A.card ≤ (A.filter Ht).card + B.card := by
    rw [← Finset.card_filter_add_card_filter_not (s := A) Ht]
    refine Nat.add_le_add_left (Finset.card_le_card fun l hl => ?_) _
    obtain ⟨hl1, hl2⟩ := Finset.mem_filter.1 hl
    exact Finset.mem_filter.2 ⟨(Finset.mem_filter.1 hl1).1, hl2⟩
  have h4 : (A.card : ℝ) ≤ (A.filter Ht).card + B.card := by exact_mod_cast h3
  have h5 : ((A.filter Ht).card : ℝ) ≤ ((S.filter (fun d => inAncestry g x (gridShell g d) ∧ x ∈ shellHole g (gridShell g d))).card : ℝ) := by
    exact_mod_cast h2
  have h6 := not_le.1 hz
  linarith

end Link
end CriticalFK.P348
