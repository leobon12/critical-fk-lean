import CriticalFK.P201TT

/-! P201: **a cell with the value `b ≥ 2λ` does not touch the boundary** (for `a ≥ λ`). -/
set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology Metric TopologicalSpace IGBlueprint
open IGBlueprint.Lib.N5_3Fin (shore)
open scoped ENNReal Classical
namespace CriticalFK.P201
open CriticalFK.P25 hiding Typed

theorem shore_closed (s : Side) : IsClosed (shore s) := isClosed_closure
theorem shore_ne (s : Side) : (shore s).Nonempty := ⟨_, Lib.N14_1.pole_mem_closure_ray s⟩

section
variable {Ω : Type} [MeasurableSpace Ω] [StandardBorelSpace Ω] {P : Measure Ω}
  [IsProbabilityMeasure P] {a b : ℝ} {D : Ω → Set ℂ} {m : Ω → ℂ → ℝ}
  {Ω' : Type} [MeasurableSpace Ω'] [StandardBorelSpace Ω'] {P' : Measure Ω'}
  [IsProbabilityMeasure P'] {D' : Ω' → Set ℂ} {m' : Ω' → ℂ → ℝ}

/-- The probability of touching the left ray grows with the argument. -/
theorem touch_mono (hR : Rgn P a b D m) (hR' : Rgn P' a b D' m') (ha : 0 < a) (hb : 0 < b)
    (hab : 2 * lm4 ≤ a + b) {w w' : ℂ} (hw : w ∈ H) (hw' : w' ∈ H) (h : w'.arg ≤ w.arg) (v : ℝ) :
    P {ω | Ev (D ω) (m ω) w' v (shore .left)} ≤ P' {ω | Ev (D' ω) (m' ω) w v (shore .left)} := by
  obtain ⟨α, β, hα, e, hs⟩ := exists_aff hw hw' h
  rw [touch_law hR hR' ha hb hab (mb_aff α β hα) hw' v (shore_closed _) (shore_ne _), e]
  exact measure_mono fun ω hω => hω.mono hs

theorem touch_eq (hR : Rgn P a b D m) (hR' : Rgn P' a b D' m') (ha : 0 < a) (hb : 0 < b)
    (hab : 2 * lm4 ≤ a + b) {w : ℂ} (hw : w ∈ H) (v : ℝ) (s : Side) :
    P {ω | Ev (D ω) (m ω) w v (shore s)} = P' {ω | Ev (D' ω) (m' ω) w v (shore s)} := by
  have := touch_law hR hR' ha hb hab Mb.refl hw v (shore_closed s) (shore_ne s)
  rwa [show ((Homeomorph.refl Sph : Sph ≃ₜ Sph) '' shore s) = shore s from image_id _] at this

end

variable {q : Pm} (h1 : lm4 ≤ q.a) (h2 : 2 * lm4 ≤ q.b)
include h1 h2

/-- The geometry of the first two generations. -/
theorem tt_geo : ∀ᵐ ω ∂(TT (Ps.ofPm q)).P, LG (std (0, 0) 0 (-1)) (ω []) ∧
    ∀ i : Ix, LG (s1 i.1) (ω [i]) ∧ Miss (s1 i.1) .left (ω [i]) := by
  have hpr := fun ν => (tt_ok h1 h2 ν).prob
  have ev : ∀ ν (p : Curve → Prop), (∀ᵐ c ∂((TT (Ps.ofPm q)).S ν).law, p c) →
      ∀ᵐ ω ∂(TT (Ps.ofPm q)).P, p (ω ν) := fun ν p hp =>
    (measurePreserving_eval_infinitePi (fun ν => ((TT (Ps.ofPm q)).S ν).law) ν).quasiMeasurePreserving.ae hp
  have hl := lm4_pos
  refine (ev [] _ (ae_LG fits0)).and (ae_all_iff.2 fun i => ?_)
  obtain ⟨s, n⟩ := i
  rcases s
  · refine ev [(.left, n)] _ ((ae_LG fitsL).and (ae_Miss fitsL .left ?_ ?_))
    · show 0 ≤ wl _ _ _
      unfold wl; simp only; rw [zero_sub, one_mul, neg_div, div_self hl.ne']; norm_num
    · show wr _ _ _ < 0
      unfold wr; simp
  · refine ev [(.right, n)] _ ((ae_LG fitsR).and (ae_Miss fitsR .left ?_ ?_))
    · show 0 ≤ wl _ _ _
      unfold wl; simp only; rw [sub_zero, one_mul, neg_div, div_self hl.ne']; norm_num
    · show wr _ _ _ < 0
      unfold wr; simp

omit h1 h2 in
theorem s1_rv (s : Side) (c : Curve) : Rv (s1 s) c := by
  cases s
  · exact rv_std c
  · exact rv_std c

/-- A node of the second generation touches the left ray only if the second step is to the left, and
then along its own left ray. -/
theorem tt_pull {ω : Om} {i j : Ix} (h0 : LG (std (0, 0) 0 (-1)) (ω []))
    (hi : LG (s1 i.1) (ω [i]) ∧ Miss (s1 i.1) .left (ω [i])) (hx : ω ∈ (TT (Ps.ofPm q)).ex [j, i])
    {z : Sph} (hz : z ∈ closure half) (hK : (TT (Ps.ofPm q)).ch [j, i] ω z ∈ shore .left) :
    j.1 = .left ∧ z ∈ shore .left := by
  have h := tt_ok h1 h2
  have hxi : ω [] ∈ (std (0, 0) 0 (-1)).ok i := hx.1.2
  have hxj : ω [i] ∈ (s1 i.1).ok j := hx.2
  have gi : Gd ((std (0, 0) 0 (-1)).kid i (ω [])) := (h []).gd i _
  have gj : Gd ((s1 i.1).kid j (ω [i])) := (h [i]).gd j _
  set y := (s1 i.1).kid j (ω [i]) z with hy
  have hyc : y ∈ closure half := maps_cl gj hz
  have hK' : (std (0, 0) 0 (-1)).kid i (ω []) y ∈ shore .left := hK
  have hsub : shore .left ⊆ closure half := Lib.N5_3Fin.shore_subset
  have hyl : y ∈ shore .left := by
    have h3 : (std (0, 0) 0 (-1)).kid i (ω []) y ∈ (std (0, 0) 0 (-1)).kid i (ω []) '' shore .left := by
      rcases hs : i.1 with _ | _
      · have := h0.own i hxi _ (mem_image_of_mem _ hyc) (by rw [hs]; exact hK')
        rwa [hs] at this
      · have := rv_std (ω []) i hxi _ (mem_image_of_mem _ hyc) (by rw [hs]; exact hK')
        rwa [hs] at this
    obtain ⟨y', hy', e⟩ := h3
    rwa [gi.inj (hsub hy') hyc e] at hy'
  have hjl : j.1 = .left := by
    rcases hs : j.1 with _ | _
    · rfl
    · exact absurd hyl (disjoint_left.1 (hi.2 j hxj hs) (mem_image_of_mem _ hz))
  refine ⟨hjl, ?_⟩
  obtain ⟨z', hz', e⟩ := hi.1.own j hxj _ (mem_image_of_mem _ hz) (by rw [hjl]; exact hyl)
  rw [hjl] at hz'
  rwa [gj.inj (hsub hz') hz e] at hz'

/-- The points in the pockets on the left have not full probability. -/
theorem tt_theta {w : ℂ} (hw : w ∈ H) :
    (TT (Ps.ofPm q)).P {ω | ∃ n : ℕ, (TT (Ps.ofPm q)).on w [(.left, n)] ω} < 1 := by
  have h := tt_ok h1 h2
  have hP := h.prob
  have hS : (std (0, 0) 0 (-1)).Ok (0, 0) (max q.a q.b) := h []
  have hpr := hS.prob
  have hm : MeasurableSet {ω | ∃ n : ℕ, (TT (Ps.ofPm q)).on w [(.left, n)] ω} := by
    rw [ofPred_exists]; exact MeasurableSet.iUnion fun n => h.mon w _
  have hmp : MeasurePreserving (fun ω : Om => ω []) (TT (Ps.ofPm q)).P (std (0, 0) 0 (-1)).law := by
    have := fun ν => (h ν).prob
    exact measurePreserving_eval_infinitePi (fun ν => ((TT (Ps.ofPm q)).S ν).law) []
  refine lt_of_le_of_ne prob_le_one fun e => ?_
  have h3 : ∀ᵐ ω ∂(TT (Ps.ofPm q)).P, 0 < (std (0, 0) 0 (-1)).M (ω []) w := by
    have h4 := (prob_compl_eq_zero_iff hm).2 e
    filter_upwards [measure_eq_zero_iff_ae_notMem.1 h4, hmp.quasiMeasurePreserving.ae hS.val] with ω h6 h7
    obtain ⟨n, hn⟩ := not_not.1 h6
    have hx : ω [] ∈ (std (0, 0) 0 (-1)).ok (.left, n) := hn.1.2
    obtain ⟨z, hz, rfl⟩ : w ∈ V ((std (0, 0) 0 (-1)).kid (.left, n) (ω [])) := hn.2
    have e2 : (std (0, 0) 0 (-1)).lr (.left, n) = (0, lm4) := by simp [std]
    have h8 := h7 _ hx z hz
    rw [e2] at h8
    have h9 : (0 : ℝ) < P25.two 0 lm4 z := by
      have h10 := arg_mem hz
      have : P25.two 0 lm4 z = (Real.pi - z.arg) / 2 := by
        unfold P25.two; field_simp; ring
      rw [this]; linarith [h10.2]
    exact h9.trans_eq h8.symm
  obtain ⟨hi, hz⟩ := mean_pt hS hw
  have hi' := hmp.integrable_comp_of_integrable hi
  have hz' : ∫ ω, (std (0, 0) 0 (-1)).M (ω []) w ∂(TT (Ps.ofPm q)).P = 0 := by
    have h9 := integral_map hmp.measurable.aemeasurable (hmp.map_eq.symm ▸ hi.aestronglyMeasurable)
    rw [hmp.map_eq, hz] at h9
    exact h9.symm.trans (two_same 0 _)
  have h10 := (integral_eq_zero_iff_of_nonneg_ae (h3.mono fun c hc => hc.le) hi').1 hz'
  obtain ⟨c, hc1, hc2⟩ := (h3.and h10).exists
  exact hc1.ne' hc2

/-- The probability that the cell of `w` has the value `b` and touches the left ray. -/
def tq (q : Pm) (w : ℂ) : ℝ≥0∞ := (TT (Ps.ofPm q)).P {ω | Ev
  ((TT (Ps.ofPm q)).rg (Typed.Nf (Ps.ofPm q) (tty (Ps.ofPm q)) 2) ω)
  ((TT (Ps.ofPm q)).vf (Typed.Nf (Ps.ofPm q) (tty (Ps.ofPm q)) 2) ω) w q.b (shore .left)}

theorem tt_rgn : Rgn (TT (Ps.ofPm q)).P q.a q.b
    ((TT (Ps.ofPm q)).rg (Typed.Nf (Ps.ofPm q) (tty (Ps.ofPm q)) 2))
    ((TT (Ps.ofPm q)).vf (Typed.Nf (Ps.ofPm q) (tty (Ps.ofPm q)) 2)) :=
  (tt_typed h1 h2).rgn (tt_ok h1 h2) rfl (tt_ni h1 h2)

/-- The subtree of a node of the second generation. -/
theorem tt_sub {i j : Ix} {y : ℝ} (hy : (TT (Ps.ofPm q)).vl [j, i] = (y, y)) :
    Rgn (sub (TT (Ps.ofPm q)) [j, i]).P (q.a + y) (q.b - y)
      ((sub (TT (Ps.ofPm q)) [j, i]).rg (cut (Typed.Nf (Ps.ofPm q) (tty (Ps.ofPm q)) 2) [j, i]))
      fun ω z => (sub (TT (Ps.ofPm q)) [j, i]).vf
        (cut (Typed.Nf (Ps.ofPm q) (tty (Ps.ofPm q)) 2) [j, i]) ω z - y := by
  rw [cut_nf (by simp)]
  exact ((tt_typed h1 h2).sub (by simp)).rgn' (sub_ok (tt_ok h1 h2) _) hy
    fun ν => tt_ni h1 h2 (ν ++ [j, i])

/-- **The recursion.** -/
theorem tq_zero (hr : ∀ (m n : ℕ) (w : ℂ), w ∈ H → (sub (TT (Ps.ofPm q)) [(.left, m), (.right, n)]).P
      {ω | Ev ((sub (TT (Ps.ofPm q)) [(.left, m), (.right, n)]).rg
          (cut (Typed.Nf (Ps.ofPm q) (tty (Ps.ofPm q)) 2) [(.left, m), (.right, n)]) ω)
        ((sub (TT (Ps.ofPm q)) [(.left, m), (.right, n)]).vf
          (cut (Typed.Nf (Ps.ofPm q) (tty (Ps.ofPm q)) 2) [(.left, m), (.right, n)]) ω) w q.b
        (shore .left)} = 0) {w : ℂ} (hw : w ∈ H) : tq q w = 0 := by
  have hl := lm4_pos
  have h := tt_ok h1 h2
  have hP := h.prob
  set T := TT (Ps.ofPm q) with hT
  set N := Typed.Nf (Ps.ofPm q) (tty (Ps.ofPm q)) 2 with hN
  set θ := T.P {ω | ∃ n : ℕ, T.on w [(.left, n)] ω} with hθ
  let F : Nd → Set Om := fun μ => {ω | (T.on w μ ω ∧ ω ∈ (univ : Set Om)) ∧
    Ev ((sub T μ).rg (cut N μ) (sb μ ω)) ((sub T μ).vf (cut N μ) (sb μ ω)) (iv (T.ch μ ω) w) q.b (shore .left)}
  -- the cells below two steps to the left
  have hLL : ∀ m n : ℕ, T.P (F [(.left, m), (.left, n)]) ≤ tq q w * T.P {ω | T.on w [(.left, m), (.left, n)] ω} := by
    intro m n
    have h3 := sub_le h (cut N [(.left, m), (.left, n)]) [(.left, m), (.left, n)] w q.b (shore_closed .left)
      (shore_ne .left) MeasurableSet.univ (fun _ => Iff.rfl) (q := tq q w) fun ω hω _ => ?_
    · refine h3.trans (le_of_eq ?_)
      congr 2; ext ω; simp
    · have hsp := (sub_ok h [(.left, m), (.left, n)]).prob
      have hy : T.vl [(.left, m), (.left, n)] = (0, 0) := by
        show (s1 .left).lr (.left, m) = _
        simp [s1, std]
      have hR := tt_sub h1 h2 hy
      simp only [add_zero, sub_zero] at hR
      have a1 : iv (T.ch [(.left, m), (.left, n)] ω) w ∈ H := (iv_mem hω.2).1
      refine touch_mono hR (tt_rgn h1 h2) q.ha q.hb q.hab hw a1 ?_ q.b
      have hω1 := (h.on_cons.1 hω).1
      have c1 : (iv (T.ch [(.left, m), (.left, n)] ω) w).arg ≤ (iv (T.ch [(.left, n)] ω) w).arg := by
        have := h.iv_cons hω
        rw [← this]
        exact (std_arg (x := (0, lm4)) (s := lm4) (σ := 1) (h.on_cons.1 hω).2.1 a1).1 rfl
      have c2 : (iv (T.ch [(.left, n)] ω) w).arg ≤ (iv (T.ch [] ω) w).arg := by
        have := h.iv_cons hω1
        rw [← this]
        exact (std_arg (x := (0, 0)) (s := 0) (σ := -1) (h.on_cons.1 hω1).2.1 (iv_mem hω1.2).1).1 rfl
      have c3 : iv (T.ch [] ω) w = w := by
        have := gd_id.iv_coord hw
        exact this
      rw [c3] at c2
      exact c1.trans c2
  -- the cells below a step to the right
  have hLR : ∀ m n : ℕ, T.P (F [(.left, m), (.right, n)]) = 0 := fun m n =>
    le_antisymm ((sub_le h (cut N [(.left, m), (.right, n)]) [(.left, m), (.right, n)] w q.b (shore_closed .left)
      (shore_ne .left) MeasurableSet.univ (fun _ => Iff.rfl) (q := 0) fun ω hω _ =>
        (hr m n _ (iv_mem hω.2).1).le).trans (by rw [zero_mul])) zero_le
  have hcov : tq q w ≤ T.P (⋃ x : ℕ × ℕ, F [(.left, x.1), (.left, x.2)] ∪ F [(.left, x.1), (.right, x.2)]) := by
    refine measure_mono_ae ?_
    filter_upwards [tt_geo h1 h2] with ω ⟨g0, g1⟩ hω
    obtain ⟨ν, hν, hwν, hv, hK⟩ := (Ev_iff h).1 hω
    have hlen : 2 ≤ ν.length := (not_not.1 hν.1.2).1
    obtain ⟨κ, j, i, rfl⟩ : ∃ κ j i, ν = κ ++ [j, i] := by
      rcases List.eq_nil_or_concat ν with rfl | ⟨ν', i, rfl⟩
      · simp at hlen
      · rcases List.eq_nil_or_concat ν' with rfl | ⟨κ, j, rfl⟩
        · simp at hlen
        · exact ⟨κ, j, i, by simp⟩
    have hx := (on_sub h ⟨hν.2, hwν⟩ : T.on w [j, i] ω).1
    have hd := Ev_down h hν hwν hv hK (K' := shore .left) fun z hz hzK =>
      (tt_pull h1 h2 g0 (g1 i) hx hz hzK).2
    have hj : j.1 = .left := by
      obtain ⟨_, ⟨z, hz, rfl⟩, hz'⟩ := hK
      have := congrFun (sub_ch T [j, i] ω κ) z
      rw [this] at hz'
      exact (tt_pull h1 h2 g0 (g1 i) hx (maps_cl ((sub_ok h _).gd κ _) hz) hz').1
    obtain ⟨sj, m⟩ := j
    obtain rfl : sj = .left := hj
    obtain ⟨si, n⟩ := i
    refine mem_iUnion.2 ⟨(m, n), ?_⟩
    rcases si
    · exact Or.inl ⟨⟨hd.1, mem_univ _⟩, hd.2⟩
    · exact Or.inr ⟨⟨hd.1, mem_univ _⟩, hd.2⟩
  have hsum : tq q w ≤ tq q w * θ := by
    refine hcov.trans ((measure_iUnion_le _).trans ?_)
    have e1 : ∀ x : ℕ × ℕ, T.P (F [(.left, x.1), (.left, x.2)] ∪ F [(.left, x.1), (.right, x.2)]) ≤
        tq q w * T.P {ω | T.on w [(.left, x.1), (.left, x.2)] ω} := fun x =>
      (measure_union_le _ _).trans (by rw [hLR, add_zero]; exact hLL _ _)
    refine (ENNReal.tsum_le_tsum e1).trans ?_
    rw [ENNReal.tsum_mul_left]
    gcongr
    rw [← measure_iUnion (fun x y hxy => disjoint_left.2 fun ω hx hy => hxy ?_) fun x => h.mon w _]
    · refine measure_mono (iUnion_subset fun x ω hω => ⟨x.2, (h.on_cons.1 hω).1⟩)
    · have := h.same_gen (by simp) hx.1 hy.1 hx.2 hy.2
      simp only [List.cons.injEq, Prod.mk.injEq, true_and, and_true] at this
      exact Prod.ext this.1 this.2
  have hθ1 : θ < 1 := tt_theta h1 h2 hw
  by_contra hne
  have hfin : tq q w ≠ ∞ := measure_ne_top _ _
  have := ENNReal.mul_lt_mul_right hne hfin hθ1
  rw [mul_one] at this
  exact absurd (hsum.trans_lt this) (lt_irrefl _)

end CriticalFK.P201
