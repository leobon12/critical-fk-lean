import CriticalFK.P210Planar

/-! P210 (Lemma 6.5): the place where two branches from the same source separate. -/
set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical
namespace CriticalFK.P210
open IGBlueprint IGBlueprint.Lib

variable {Ω K : Set Sph} {V g : Sph → ℝ} {x y y' : Sph} {P Q : ℝ → Sph} {s : Side} {a b : ℝ} {D : Set Sph}

theorem sign_ne (s : Side) {A B : ℝ} (h : s.sign * A ≠ s.sign * B) : A ≠ B := fun e => h (by rw [e])

/-- The first excursion of the arc ends at the end of the arc, or on the other side. -/
theorem first_end (hD : Pkt Ω K V g x y' Q s a b D) {r : ℝ} (hr : r ∈ Ioc a b) (he : Exc Ω Q a r) :
    (r = b) ∨ (r ∈ Ioo a b ∧ s.sign * g y' < s.sign * g (Q r)) := by
  rcases hr.2.eq_or_lt with e | h
  · exact Or.inl e
  · exact Or.inr ⟨⟨hr.1, h⟩, hD.free r ⟨hr.1, h⟩ he.right⟩

/-- The cell of a pocket of `Q` next to a shared excursion lies in the pocket of `P` with the same sign. -/
theorem same_sign (hP : Br Ω K V g x y P) (hQ : Br Ω K V g x y' Q) (hD : Pkt Ω K V g x y' Q s a b D) {w w' : ℝ} (hw : w ∈ Icc (0 : ℝ) 1)
    (hw' : w' ∈ Ioo a b) (e : P w = Q w') (hin : P w ∈ Ω) {a₁ b₁ : ℝ} {D₁ : Set Sph} (hD₁ : Pkt Ω K V g x y P s a₁ b₁ D₁) (h₁ : w ∈ Ioo a₁ b₁) :
    (D ∩ D₁).Nonempty := by
  obtain ⟨E, hED, hEK, hEn, hEc, hEv, hEnr⟩ := hD.cell
  obtain ⟨τ, a₃, b₃, D₃, hD₃, hS⟩ := hP.loc E hEc hEn (hED.trans (hD.sub.trans subset_closure)) fun t h => hP.off t (hEK h)
  have hED₃ : E ⊆ D₃ := fun u hu => (hS hu).resolve_right fun h => h.2.1 (hD.sub (hED hu))
  have hcl : P w ∈ closure E := by
    obtain ⟨N, hN, h1, h2⟩ := hEnr w' hw'
    rw [← e] at h1
    have h3 : P w ∈ closure D := hD.arc ⟨w', Ioo_subset_Icc_self hw', e.symm⟩
    exact closure_mono h2 (hN.inter_closure ⟨h1, h3⟩)
  have hw₃ : w ∈ Ioo a₃ b₃ := by
    rcases hD₃.cl (closure_mono hED₃ hcl) with (h1 | h1) | ⟨u, hu, e'⟩
    · exact absurd h1 (hD₃.miss w)
    · exact absurd h1 (hD₃.misB w)
    · have h2 := hP.inj (hD₃.icc hu) hw e'
      subst h2
      exact ⟨lt_of_le_of_ne hu.1 fun e => hD₃.ca (e ▸ hin), lt_of_le_of_ne hu.2 fun e => hD₃.cb (e ▸ hin)⟩
  have hτ : τ = s := by
    obtain ⟨E', -, -, -, -, hv', hn'⟩ := hD₃.cell
    obtain ⟨N, hN, h1, h2⟩ := hn' w hw₃
    obtain ⟨u, huN, huE⟩ := mem_closure_iff.1 hcl N hN h1
    have h3 := (hv' u (h2 ⟨huN, hED₃ huE⟩)).symm.trans (hEv u huE)
    have h4 := mul_right_cancel₀ (Ty.lam_pos).ne' h3
    cases τ <;> cases s <;> first | rfl | (simp only [Side.sign] at h4; norm_num at h4)
  subst hτ
  obtain ⟨-, -, e2⟩ := hP.uniqT _ _ _ _ _ _ _ _ hD₃ hD₁ hw₃ h₁
  obtain ⟨u, hu⟩ := hEn
  exact ⟨u, hED hu, e2 ▸ hED₃ hu⟩

/-- **A gap goes over the target.** -/
theorem gap_base (hP : Br Ω K V g x y P) (hQ : Br Ω K V g x y' Q) {r t : ℝ} (h : Gap Ω K V g x y' P Q r t s a b D) (hy : ∀ u ∈ Icc (0 : ℝ) 1, Q u ≠ y) :
    y ∈ Bas Ω g x s (Q a) (Q b) := by
  by_contra hyB
  have hD := h.pkt
  have hrI : r ∈ Icc (0 : ℝ) 1 := ⟨h.pos, h.lt.le.trans h.le⟩
  have htI : t ∈ Icc (0 : ℝ) 1 := ⟨h.pos.trans h.lt.le, h.le⟩
  have haI := hD.icc (t := a) ⟨le_rfl, hD.lt.le⟩
  have hbI := hD.icc (t := b) ⟨hD.lt.le, le_rfl⟩
  obtain ⟨q, hq, he⟩ := hD.fst
  rcases first_end hD hq he with rfl | ⟨hqb, hqg⟩
  · exact no_nest hP hQ h hy he
  have hqI := hD.icc (Ioo_subset_Icc_self hqb)
  have hy1 : y ∈ closure Ω := hP.fin ▸ hP.mem 1
  have hyx : y ≠ x := fun e => hP.ne_x one_pos le_rfl (hP.fin.trans e)
  have hax : Q a ≠ x := hQ.ne_x hD.lo haI.2
  have hbx : Q b ≠ x := hQ.ne_x (hD.lo.trans hD.lt) hbI.2
  have hqx : Q q ≠ x := hQ.ne_x (hD.lo.trans hqb.1) hqI.2
  have ya : g y ≠ g (Q a) := fun e => hy a haI (hP.ginj _ hy1 hP.y_off hyx _ (hQ.mem a) hD.ca hax e).symm
  have yb : g y ≠ g (Q b) := fun e => hy b hbI (hP.ginj _ hy1 hP.y_off hyx _ (hQ.mem b) hD.cb hbx e).symm
  have h1 := hD.sab
  have h2 := hD.sb
  -- the two times
  obtain ⟨T, T', hT, hT', hTT, eT, eT'⟩ : ∃ T T', T ∈ Icc (0 : ℝ) 1 ∧ T' ∈ Icc (0 : ℝ) 1 ∧ ((T = r ∧ T' = t) ∨ (T = t ∧ T' = r)) ∧ P T = Q a ∧ P T' = Q b := by
    rcases h.ends with ⟨e1, e2⟩ | ⟨e1, e2⟩
    · exact ⟨r, t, hrI, htI, Or.inl ⟨rfl, rfl⟩, e1, e2⟩
    · exact ⟨t, r, htI, hrI, Or.inr ⟨rfl, rfl⟩, e2, e1⟩
  obtain ⟨m, hm, u, hu, hum⟩ := meets hP hQ he hax hqx (t := T') (eT' ▸ hD.cb) (eT' ▸ hbx) (by
    rw [eT']
    cases s <;> simp only [Side.sign] at h1 h2 hqg
    · right; constructor <;> linarith
    · left; constructor <;> linarith)
  obtain ⟨v, w, hvw, huv, h4, h5⟩ := share hP hQ he hm hu hum
  have hvI := hvw.icc ⟨le_rfl, hvw.lt.le⟩
  have hwI := hvw.icc ⟨hvw.lt.le, le_rfl⟩
  have hne : Q a ≠ Q q := fun e => hqb.1.ne (hQ.inj haI hqI e)
  have hsep : ∀ p ∈ Ioo r t, p ∉ Ioo v w := fun p hp hp' => h.off p hp (by
    have : P p ∈ Q '' Ioo a q := h4 ▸ mem_image_of_mem _ hp'
    exact image_mono (fun _ hu => he.ioo hu) this)
  have hpos : (T = r ∧ T' = t ∧ w = r ∧ P v = Q q) ∨ (T = t ∧ T' = r ∧ v = t ∧ P w = Q q) := by
    have hrt := h.lt
    have hvw' := hvw.lt
    rcases pair_cases h5 hne with ⟨e1, e2⟩ | ⟨e1, e2⟩
    · have e3 : v = T := hP.inj hvI hT (e1.trans eT.symm)
      rcases hTT with ⟨e4, e5⟩ | ⟨e4, e5⟩
      · exfalso
        obtain ⟨p, hp⟩ := nonempty_Ioo.2 (lt_min hrt (by rw [← e4, ← e3]; exact hvw' : r < w))
        exact hsep p ⟨hp.1, hp.2.trans_le (min_le_left _ _)⟩ ⟨by rw [e3, e4]; exact hp.1, hp.2.trans_le (min_le_right _ _)⟩
      · exact Or.inr ⟨e4, e5, e3.trans e4, e2⟩
    · have e3 : w = T := hP.inj hwI hT (e2.trans eT.symm)
      rcases hTT with ⟨e4, e5⟩ | ⟨e4, e5⟩
      · exact Or.inl ⟨e4, e5, e3.trans e4, e1⟩
      · exfalso
        obtain ⟨p, hp⟩ := nonempty_Ioo.2 (max_lt hrt (by rw [← e4, ← e3]; exact hvw' : v < t))
        exact hsep p ⟨(le_max_left _ _).trans_lt hp.1, hp.2⟩ ⟨(le_max_right _ _).trans_lt hp.1, by rw [e3, e4]; exact hp.2⟩
  have hcase : s.sign * g y < s.sign * g (Q a) ∨ s.sign * g (Q b) < s.sign * g y := by
    by_contra hcon
    push Not at hcon
    refine hyB ⟨hy1, hP.y_off, hyx, lt_of_le_of_ne hcon.1 fun e => ya ?_, lt_of_le_of_ne hcon.2 fun e => yb ?_⟩ <;>
      cases s <;> simp only [Side.sign] at e <;> linarith
  have cr : P r ∉ Ω ∧ P t ∉ Ω := by
    rcases hTT with ⟨e1, e2⟩ | ⟨e1, e2⟩
    · exact ⟨e1 ▸ eT ▸ hD.ca, e2 ▸ eT' ▸ hD.cb⟩
    · exact ⟨e2 ▸ eT' ▸ hD.cb, e1 ▸ eT ▸ hD.ca⟩
  rcases hcase with hc | hc
  · -- all contacts on one side of the target: the order is not monotone
    rcases hpos with ⟨e1, e2, e3, e4⟩ | ⟨e1, e2, e3, e4⟩
    · have h6 := hP.mono s.opp r t (by rw [← e3]; exact hvw.pos.trans_lt hvw.lt) h.lt h.le cr.1 cr.2
      rw [← e1, ← e2, eT, eT', N6_6.opp_sign] at h6
      have := h6 (by linarith) (by linarith)
      linarith
    · have h6 := hP.mono s.opp v w (by rw [e3]; exact h.pos.trans_lt h.lt) hvw.lt hvw.le hvw.left hvw.right
      rw [e4, e3, ← e1, eT, N6_6.opp_sign] at h6
      have := h6 (by linarith) (by linarith)
      linarith
  · rcases hpos with ⟨e1, e2, e3, e4⟩ | ⟨e1, e2, e3, e4⟩
    swap
    · have hr0 : 0 < r := by
        refine lt_of_le_of_ne h.pos fun e => hbx ?_
        rw [← eT', e2, ← e, hP.start]
      have h6 := hP.mono s r t hr0 h.lt h.le cr.1 cr.2
      rw [← e1, ← e2, eT, eT'] at h6
      have := h6 (by linarith) (by linarith)
      linarith
    · -- the pocket of `P` with the same sign contains that of `Q`
      have hin : P u ∈ Ω := hvw.inside u huv
      have hu01 : u ∈ Ioo (0 : ℝ) 1 := ⟨hvw.pos.trans_lt huv.1, huv.2.trans_le hvw.le⟩
      obtain ⟨a₁, b₁, D₁, hD₁, hu₁⟩ := hP.ex s u hu01 hin
      have hb₁ : b₁ = r := by
        rw [← e3]
        refine le_antisymm (not_lt.1 fun hlt => ?_) (not_lt.1 fun hlt => ?_)
        · have h7 := hD₁.free w ⟨hu₁.1.trans huv.2, hlt⟩ hvw.right
          rw [e3, ← e1, eT] at h7
          linarith
        · exact hD₁.cb (hvw.inside b₁ ⟨huv.1.trans hu₁.2, hlt⟩)
      have hne₁ := same_sign hP hQ hD hu ⟨hm.1, hm.2.trans hqb.2⟩ hum hin hD₁ hu₁
      have hsub : D ⊆ D₁ := by
        refine conn_sub hD.con.isPreconnected (fun w hw => ⟨D₁, hD₁.opn, hw.2, inter_subset_left⟩) (fun p hp hcl => ?_) hne₁
        rcases hD₁.cl hcl with (h7 | h7) | ⟨p₁, hp₁, rfl⟩
        · exact h7
        · exact absurd (hD.sub hp) h7.2.1
        · exfalso
          have hpI := hD₁.icc hp₁
          have hpQ : P p₁ ∉ Q '' Icc 0 1 := by rintro ⟨p₂, -, e⟩; exact hD.miss p₂ (e ▸ hp)
          obtain ⟨r', c0, c1, c2, -, s₄, a₄, b₄, D₄, hD₄, hS₄, hend⟩ := gap_left hP hQ hpI hpQ
          have hp₄ : P p₁ ∈ D₄ := (hS₄ ⟨p₁, ⟨c1, le_rfl⟩, rfl⟩).resolve_right fun h => h.2.1 (hD.sub hp)
          obtain ⟨-, f1, f2, -⟩ := hQ.uniq _ _ _ _ _ _ _ _ hD₄ hD ⟨P p₁, Or.inl hp₄, Or.inl hp⟩
          rw [f1, f2, ← eT, ← eT', e1, e2] at hend
          have hr'I : r' ∈ Icc (0 : ℝ) 1 := ⟨c0, c1.le.trans hpI.2⟩
          have hp₁r : p₁ ≤ r := hb₁ ▸ hp₁.2
          have := h.lt
          rcases hend with e | e
          · have := hP.inj hr'I hrI e; linarith
          · have := hP.inj hr'I htI e; linarith
      obtain ⟨p, hp, hpΩ⟩ := hP.slim r t h.pos h.lt h.le
      exact hD₁.miss p (hsub ((h.sub ⟨p, hp, rfl⟩).resolve_right fun h => h.2.1 hpΩ))

end CriticalFK.P210
