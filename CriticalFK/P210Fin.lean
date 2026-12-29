import CriticalFK.P210Chain

/-! P210 (Lemma 6.5): only finitely many crosscuts have a given size. -/
set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical
namespace CriticalFK.P210
open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N5_3 IGBlueprint.Lib.N3_2

variable {Ω K : Set Sph} {V g : Sph → ℝ} {x y₀ : Sph} {z : Cvs} {f : SphereMap}

theorem le_diam {T : Set Sph} {u v : Sph} (hu : u ∈ T) (hv : v ∈ T) : sdist u v ≤ sDiam T :=
  le_csSup ⟨π, by rintro _ ⟨u, _, v, _, rfl⟩; exact CurveBorel.sdist_le_pi u v⟩ ⟨u, hu, v, hv, rfl⟩

/-- An infinite family of large crosscuts gives a chain. -/
theorem Rt.exists_chain (h : Rt Ω K V g x y₀ z f) {ε : ℝ} (hε : 0 < ε) (hinf : {T | CC Ω K T ∧ ε ≤ sDiam T}.Infinite) :
    ∃ (i : (n : ℕ) → Idx n) (m : ℕ → ℕ), Chain z i m ∧ ∀ n, (Big Ω K f z ε n (i n)).Infinite := by
  let St : ℕ → Type := fun n => {i : Idx n // ok z n i ∧ (ty n i).live ∧ (Big Ω K f z ε n i).Infinite}
  have step := fun (n : ℕ) (s : St n) => h.big_step hε s.2.1 s.2.2.1 s.2.2.2
  have h0 : (Big Ω K f z ε 0 ()).Infinite := by
    refine hinf.mono fun T hT => ⟨hT.1, hT.2, ?_⟩
    have e : f '' (cht z 0 () '' half) = Ω := by rw [← h.im]; exact congrArg _ (image_id' half)
    rw [e]; exact inter_subset_right
  let st : (n : ℕ) → St n := fun n => Nat.rec (motive := St) ⟨(), trivial, trivial, h0⟩
    (fun n s => ⟨(s.1, (step n s).choose), ⟨s.2.1, (step n s).choose_spec.1⟩, (step n s).choose_spec.2.1, (step n s).choose_spec.2.2.1⟩) n
  refine ⟨fun n => (st n).1, fun n => (step n (st n)).choose, ⟨fun n => (st n).2.1, fun n => (st n).2.2.1, fun n => rfl, fun n => (step n (st n)).choose_spec.1,
    fun n => (step n (st n)).choose_spec.2.2.2.1, fun n => (step n (st n)).choose_spec.2.2.2.2⟩, fun n => (st n).2.2.2⟩

attribute [local irreducible] sdist in
/-- Two disjoint intervals have a positive distance under an injective continuous map. -/
theorem pair_dist {F : ℝ → Sph} (hF : Continuous F) (hi : Function.Injective F) {a L M b : ℝ} (h1 : a ≤ L) (h2 : L < M) (h3 : M ≤ b) :
    ∃ δ > 0, ∀ r ∈ Icc a L, ∀ r' ∈ Icc M b, δ ≤ sdist (F r) (F r') := by
  have hc : IsCompact (Icc a L ×ˢ Icc M b) := isCompact_Icc.prod isCompact_Icc
  have hf : Continuous fun q : ℝ × ℝ => sdist (F q.1) (F q.2) :=
    CurveRepMeasurable.continuous_sdist.comp ((hF.comp continuous_fst).prodMk (hF.comp continuous_snd))
  obtain ⟨q, hq, hmin⟩ := hc.exists_isMinOn ⟨(L, M), ⟨h1, le_rfl⟩, ⟨le_rfl, h3⟩⟩ hf.continuousOn
  refine ⟨sdist (F q.1) (F q.2), N38_1Fin.sdist_pos fun e => ?_, fun r hr r' hr' => ?_⟩
  · have h4 : q.1 = q.2 := hi e
    have h5 : q.1 ≤ L := hq.1.2
    have h6 : M ≤ q.2 := hq.2.1
    linarith
  · have h7 := isMinOn_iff.1 hmin (r, r') (mk_mem_prod hr hr')
    exact h7

variable {i : (n : ℕ) → Idx n} {m : ℕ → ℕ} {a b : ℕ → ℝ} {L M : ℝ}

/-- The bases do not converge to an interval. -/
theorem Chain.wide (h : Rt Ω K V g x y₀ z f) {y : ℕ → Sph} {P : ℕ → ℝ → Sph} (hP : ∀ i, Br Ω K V g x (y i) (P i)) (hd : Dens g y) (C : Chain z i m)
    (ha : Monotone a) (hb' : Antitone b) (haL : ∀ n, a n ≤ L) (hMb : ∀ n, M ≤ b n) (hlt : L < M)
    (hends : ∀ n, ({ncv z (n + 1) (i (n + 1)) (C.pk (n + 1)).first, ncv z (n + 1) (i (n + 1)) (C.pk (n + 1)).last} : Set Sph) = {exh (a (n + 1)), exh (b (n + 1))}) : False := by
  have hN := h.nice
  -- the arcs
  let R : ℕ → ℝ → Sph := fun n => f ∘ ncv z (n + 1) (i (n + 1))
  let s : ℕ → ℝ := fun n => (C.pk (n + 1)).first
  let t : ℕ → ℝ := fun n => (C.pk (n + 1)).last
  have hR := fun n => h.node_arc (C.ok (n + 1)) (C.live (n + 1)) (C.arc_exc hN n)
  have hRends : ∀ n, ({R n (s n), R n (t n)} : Set Sph) = {f (exh (a (n + 1))), f (exh (b (n + 1)))} := fun n => by
    have h1 := congrArg (image f) (hends n)
    rw [image_pair, image_pair] at h1; exact h1
  have hmem : ∀ n, f (exh (a (n + 1))) ∈ closure (R n '' Ioo (s n) (t n)) ∧ f (exh (b (n + 1))) ∈ closure (R n '' Ioo (s n) (t n)) := fun n => by
    obtain ⟨h1, -, -, h4, -⟩ := hR n
    have hsub : ({R n (s n), R n (t n)} : Set Sph) ⊆ closure (R n '' Ioo (s n) (t n)) := by
      rw [ioo_closure h1 h4.lt]
      rintro _ (rfl | rfl)
      · exact ⟨s n, ⟨le_rfl, h4.lt.le⟩, rfl⟩
      · exact ⟨t n, ⟨h4.lt.le, le_rfl⟩, rfl⟩
    rw [hRends n] at hsub
    exact ⟨hsub (Or.inl rfl), hsub (Or.inr rfl)⟩
  -- the arcs separate a target: all lie on one branch
  obtain ⟨j, hj1, hj2⟩ := hd (L + g y₀) (M + g y₀) (by linarith)
  obtain ⟨δ, hδ, hδ'⟩ := pair_dist (F := fun r => f (exh r)) (h.cont.comp_continuous continuous_exh exh_cl)
    (fun r r' e => exh_inj (h.inj (exh_cl _) (exh_cl _) e)) (haL 0) hlt (hMb 0)
  have hfin := fin_exc (Ω := Ω) (hP j).cont (hP j).inj hδ
  let T : ℕ → Set Sph := fun n => R n '' Icc (s n) (t n)
  have hT : ∀ n, T n ∈ {T | ∃ a b, Exc Ω (P j) a b ∧ T = P j '' Icc a b ∧ δ ≤ sDiam T} := fun n => by
    obtain ⟨h1, h2, h3, h4, h5⟩ := hR n
    obtain ⟨m1, m2⟩ := hmem n
    have ka := h.rim_mem (a (n + 1))
    have kb := h.rim_mem (b (n + 1))
    have hon := (hP j).on_sep (ioo_conn h1) (by rintro _ ⟨r, hr, rfl⟩; exact h4.inside r hr) h5 m1 ka.2.1 m2 kb.2.1
      (by rw [h.ord]; linarith [haL (n + 1)]) (by rw [h.ord]; linarith [hMb (n + 1)])
    obtain ⟨v, w, h6, h7, -⟩ := (hP j).same_exc h1 h2 h4 hon
    have e1 : T n = closure (R n '' Ioo (s n) (t n)) := (ioo_closure h1 h4.lt).symm
    refine ⟨v, w, h6, ?_, ?_⟩
    · rw [e1]
      have : closure (R n '' Ioo (s n) (t n)) = closure (P j '' Ioo v w) := congrArg closure h7.symm
      rw [this, ioo_closure (hP j).cont h6.lt]
    · rw [e1]
      exact (hδ' _ ⟨ha (Nat.zero_le _), haL _⟩ _ ⟨hMb _, hb' (Nat.zero_le _)⟩).trans (le_diam m1 m2)
  have key : ∀ n k, n < k → T n ≠ T k := fun n k hnk e => by
    obtain ⟨u, hu⟩ := exists_between (C.arc_exc hN k).lt
    have hin := (C.arc_exc hN k).inside u hu
    have hmemT : R k u ∈ T n := e ▸ ⟨u, Ioo_subset_Icc_self hu, rfl⟩
    obtain ⟨v, hv, ev⟩ := hmemT
    have hok := hN.cht (C.ok (n + 1))
    have hrk : ncv z (k + 1) (i (k + 1)) u ∈ cht z (n + 2) (i (n + 2)) '' half := by
      refine C.reg_mono hN (show n + 2 ≤ k + 1 by omega) ⟨_, ?_, rfl⟩
      exact (ncv_half hN (C.ok (k + 1)) (C.live (k + 1)) ((C.arc_exc hN k).ioo hu)).1 hin
    rw [C.reg_next hN (n + 1)] at hrk
    obtain ⟨w, hw, ew⟩ := hrk
    have hdom := N6_6Region.dom_in (C.pk_of (n + 1)) hw
    have h1 : ncv z (n + 1) (i (n + 1)) v = ncv z (k + 1) (i (k + 1)) u :=
      h.inj (ncv_cl hN (C.ok _) (C.live _) v) (ncv_cl hN (C.ok _) (C.live _) u) ev
    have h2 : (z (n + 1) (i (n + 1))).run v = w := hok.inj (run_cl hN (C.ok _) (C.live _) v) (subset_closure hdom.1) (h1.trans ew.symm)
    exact hdom.2 (h2 ▸ N9_8.run_mem_trace _ v)
  have hinj : Function.Injective T := fun n k e => by
    rcases lt_trichotomy n k with h1 | h1 | h1
    · exact absurd e (key n k h1)
    · exact h1
    · exact absurd e.symm (key k n h1)
  exact (Set.infinite_range_of_injective hinj) (hfin.subset (range_subset_iff.2 hT))

/-- The bases do not shrink to a point. -/
theorem Chain.shrink (h : Rt Ω K V g x y₀ z f) (hb : Bar z) (C : Chain z i m) {ε : ℝ} (hε : 0 < ε) (hbig : ∀ n, (Big Ω K f z ε n (i n)).Infinite)
    (hJ : ∀ n, C.J n = exh '' Icc (a n) (b n)) (hl0 : L ≠ 0) (hL : Tendsto a atTop (𝓝 L)) (hM : Tendsto b atTop (𝓝 L)) : False := by
  have hN := h.nice
  obtain ⟨N, hNo, hLN, hNs⟩ := close_at h.cont (exh_cl L) (half_pos hε)
  rw [exh_ne hl0] at hLN
  set v0 : ℝ := -L⁻¹ with hv0
  have hLN' : pt (v0 : ℂ) ∈ N := hLN
  obtain ⟨ρ, hρ, hball⟩ := Metric.isOpen_iff.1 (hNo.preimage OnePoint.continuous_coe) (v0 : ℂ) hLN'
  obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn (show v0 - ρ / 8 < v0 + ρ / 8 by linarith)
  obtain ⟨r₁, hr1, hr1'⟩ := exists_rat_btwn (show ρ / 4 < ρ / 3 by linarith)
  obtain ⟨r₂, hr2, hr2'⟩ := exists_rat_btwn (show ρ / 3 < ρ / 2 by linarith)
  have hq : ‖(v0 : ℂ) - ((q : ℝ) : ℂ)‖ < ρ / 8 := by
    rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs, abs_lt]; constructor <;> linarith
  have hopen : IsOpen (exh ⁻¹' (pt '' Metric.ball ((q : ℝ) : ℂ) r₁)) := (ball_open _ _).preimage continuous_exh
  have hLo : L ∈ exh ⁻¹' (pt '' Metric.ball ((q : ℝ) : ℂ) r₁) := by
    show exh L ∈ pt '' Metric.ball ((q : ℝ) : ℂ) r₁
    rw [exh_ne hl0]; exact ⟨(v0 : ℂ), mem_ball_iff_norm.2 (by linarith), rfl⟩
  obtain ⟨η, hη, hηb⟩ := Metric.isOpen_iff.1 hopen L hLo
  have hev : ∀ᶠ n in atTop, h.nice = h.nice ∧ ∀ w ∈ C.J n, w ∈ pt '' Metric.ball ((q : ℝ) : ℂ) r₁ := by
    filter_upwards [hL.eventually (Ioi_mem_nhds (show L - η < L by linarith)), hM.eventually (Iio_mem_nhds (show L < L + η by linarith))] with n h1 h2
    refine ⟨rfl, fun w hw => ?_⟩
    rw [hJ n] at hw
    obtain ⟨r, hr, rfl⟩ := hw
    refine hηb ?_
    rw [Metric.mem_ball, Real.dist_eq, abs_lt]
    have h1' : L - η < a n := h1
    have h2' : b n < L + η := h2
    constructor <;> linarith [hr.1, hr.2]
  obtain ⟨n0, hn0⟩ := eventually_atTop.1 hev
  obtain ⟨n', hn', hstay⟩ := (hb q r₁ r₂ (by exact_mod_cast (by linarith : (0 : ℝ) < r₁)) (by exact_mod_cast (by linarith : (r₁ : ℝ) < r₂))).forall_exists_of_atTop (n0 + 1)
  obtain ⟨n, rfl⟩ : ∃ n, n' = n + 1 := ⟨n' - 1, by omega⟩
  have hJn := (hn0 n (by omega)).2
  have hst := hstay (i (n + 1)) _ (C.ok (n + 1)) (C.next_ty n) fun w hw => hJn _ (mem_image_of_mem _ hw)
  have hbsub : pt '' Metric.ball ((q : ℝ) : ℂ) r₁ ⊆ pt '' Metric.ball ((q : ℝ) : ℂ) r₂ := image_mono (Metric.ball_subset_ball (by linarith))
  have hreg := region_ball (C.pk_of (n + 1)) (hN.cht (C.ok (n + 1))) (a := ((q : ℝ) : ℂ)) (r := r₂) (fun w hw => hbsub (hJn _ ⟨w, by
    have h1 := side_base (C.pk_of (n + 1)) rfl hw
    rw [C.next_side n] at h1; exact h1, rfl⟩)) hst
  have hregN : cht z (n + 1) (i (n + 1)) '' closure (onSphere (C.pk (n + 1)).dom) ⊆ N := by
    refine hreg.trans ?_
    rintro _ ⟨w, hw, rfl⟩
    refine hball (mem_ball_iff_norm.2 ?_)
    have h1 := norm_sub_le_norm_sub_add_norm_sub w ((q : ℝ) : ℂ) (v0 : ℂ)
    rw [norm_sub_rev ((q : ℝ) : ℂ)] at h1
    have h2 := mem_closedBall_iff_norm.1 hw
    linarith
  obtain ⟨T, hT, hTd, hTs⟩ := (hbig (n + 2)).nonempty
  obtain ⟨S, -, hSn, -, -, hSc, hSe⟩ := hT.props
  have hdh : onSphere (C.pk (n + 1)).dom ⊆ half := fun w hw => (N6_6Region.dom_in (C.pk_of (n + 1)) hw).1
  have hcF := (hN.cht (C.ok (n + 1)))
  have hTsub : T ⊆ f '' (cht z (n + 1) (i (n + 1)) '' closure (onSphere (C.pk (n + 1)).dom)) := by
    rw [← hSc]
    refine closure_minimal (hSe ▸ hTs.trans (image_mono ?_)) ?_
    · rw [C.reg_next hN (n + 1)]; exact image_mono subset_closure
    · exact ((isClosed_closure.isCompact.image_of_continuousOn (hcF.cont.mono (closure_mono hdh))).image_of_continuousOn
        (h.cont.mono (by rintro _ ⟨w, hw, rfl⟩; exact hcF.maps_cl (closure_mono hdh hw)))).isClosed
  have hsm : sDiam T ≤ ε / 2 := by
    refine small_diam (hSn.mono (hSc ▸ subset_closure)) fun u hu v hv => ?_
    obtain ⟨_, ⟨u', hu', rfl⟩, rfl⟩ := hTsub hu
    obtain ⟨_, ⟨v', hv', rfl⟩, rfl⟩ := hTsub hv
    exact hNs _ (hregN ⟨u', hu', rfl⟩) (hcF.maps_cl (closure_mono hdh hu')) _ (hregN ⟨v', hv', rfl⟩) (hcF.maps_cl (closure_mono hdh hv'))
  linarith

/-- **Local finiteness.** -/
theorem Rt.fin_cc (h : Rt Ω K V g x y₀ z f) (hb : Bar z) {y : ℕ → Sph} {P : ℕ → ℝ → Sph} (hP : ∀ i, Br Ω K V g x (y i) (P i)) (hd : Dens g y)
    {ε : ℝ} (hε : 0 < ε) : {T | CC Ω K T ∧ ε ≤ sDiam T}.Finite := by
  by_contra hinf
  obtain ⟨i, m, C, hbig⟩ := h.exists_chain hε hinf
  have hN := h.nice
  obtain ⟨a, b, ha, hb', hab, hJ, h0, hends⟩ := C.intervals hN
  have hba : BddAbove (range a) := ⟨b 0, by rintro _ ⟨n, rfl⟩; exact (hab n).le.trans (hb' (Nat.zero_le n))⟩
  have hbb : BddBelow (range b) := ⟨a 0, by rintro _ ⟨n, rfl⟩; exact (ha (Nat.zero_le n)).trans (hab n).le⟩
  have hL := tendsto_atTop_ciSup ha hba
  have hM := tendsto_atTop_ciInf hb' hbb
  set L := ⨆ n, a n with hLd
  set M := ⨅ n, b n with hMd
  have haL : ∀ n, a n ≤ L := le_ciSup hba
  have hMb : ∀ n, M ≤ b n := ciInf_le hbb
  have hLM : L ≤ M := le_of_tendsto_of_tendsto' hL hM fun n => (hab n).le
  rcases hLM.lt_or_eq with hlt | heq
  · exact C.wide h hP hd ha hb' haL hMb hlt hends
  · exact C.shrink h hb hε hbig hJ (fun e => h0 (e ▸ ⟨haL 0, heq ▸ hMb 0⟩)) hL (heq ▸ hM)

/-- Third part of `FanCrosscuts`. -/
theorem fan_fin {U : Window} {y : ℕ → Sph} {p : ℕ → Curve} (h : Rt (onSphere U) K V g x y₀ z f) (hb : Bar z)
    (hP : ∀ i, Br (onSphere U) K V g x (y i) (p i).run) (hd : Dens g y) : S10.FanCrosscuts U p := by
  refine ⟨(fan_cross hP).1, (fan_cross hP).2, fun ε hε => (h.fin_cc hb hP hd hε).subset ?_⟩
  rintro _ ⟨c, hc, rfl, hs⟩
  obtain ⟨i, s, t, he, rfl⟩ := mem_fan hP hc
  refine ⟨⟨(p i).run, s, t, (hP i).cont, (hP i).inj, (hP i).mem, he, disjoint_left.2 fun _ ⟨r, _, e⟩ hk => (hP i).off r (e ▸ hk), ?_⟩, hs⟩
  exact part_trace (hP i).inj he.pos he.lt he.le

end CriticalFK.P210
