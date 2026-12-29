import CriticalFK.P1386Core

/-! P1386: convergence up to conjugations and further subsequences, from and to the test values of the round sphere. -/
noncomputable section
open Set MeasureTheory Filter Topology IGBlueprint
open scoped ENNReal NNReal
namespace CriticalFK.P1386
open CriticalFK.S15 CriticalFK.I01 CriticalFK.P541 CriticalFK.P703

/-- Every subsequence has a further one along which the charts, or their conjugates, converge to φ. -/
def Near (f : ℕ → ST1.Sphere ≃ₜ ST1.Sphere) (φ : ST1.Sphere ≃ₜ ST1.Sphere) : Prop :=
  ∀ r : ℕ → ℕ, StrictMono r → ∃ s : ℕ → ℕ, StrictMono s ∧
    (TendstoUniformly (fun n => f (r (s n))) φ atTop ∨
      TendstoUniformly (fun n => (f (r (s n))).trans conjSphere) φ atTop)

variable {f : ℕ → ST1.Sphere ≃ₜ ST1.Sphere}

theorem conj_marks (i : Fin 3) : conjSphere (ST2.standardMarks i) = ST2.standardMarks i := by
  fin_cases i
  · change (pt (starRingEnd ℂ 0) : ST2.Sphere) = pt 0; simp
  · change (pt (starRingEnd ℂ 1) : ST2.Sphere) = pt 1; simp
  · rfl

theorem marks_injective : Function.Injective ST2.standardMarks := by
  intro i j h
  have h01 : (pt 0 : ST2.Sphere) ≠ pt 1 := fun e => zero_ne_one (OnePoint.coe_injective e)
  have h0 : (pt 0 : ST2.Sphere) ≠ pole := OnePoint.coe_ne_infty 0
  have h1 : (pt 1 : ST2.Sphere) ≠ pole := OnePoint.coe_ne_infty 1
  fin_cases i <;> fin_cases j <;> first
    | rfl
    | exact absurd h h01
    | exact absurd h.symm h01
    | exact absurd h h0
    | exact absurd h.symm h0
    | exact absurd h h1
    | exact absurd h.symm h1

theorem mobius_unique {N : ST2.Sphere ≃ₜ ST2.Sphere} (hN : ST2.IsMobius N) {b : Fin 3 → ST2.Sphere}
    (hb : Function.Injective b) (h : ∀ i, N (b i) = ST2.standardMarks i) : N = S16.prescribedNormalization b :=
  eq_prescribed N b (fun _ hz => P637.mobius_holo hN hz) hb h

theorem prescribed_mobius (b : Fin 3 → ST2.Sphere) : ST2.IsMobius (S16.prescribedNormalization b) :=
  P46.isMobius_symm _ (P46.normalizingMap_mobius b)

theorem prescribed_marks {b : Fin 3 → ST2.Sphere} (hb : Function.Injective b) (i : Fin 3) :
    S16.prescribedNormalization b (b i) = ST2.standardMarks i := by
  rw [S16.prescribedNormalization, Homeomorph.symm_apply_eq]
  exact (normalizing_marks hb i).symm

/-- The deterministic half of Proposition 8.5 without orientation. -/
theorem near_of {a : ℕ → Fin 3 → ST2.Sphere} {b : Fin 3 → ST2.Sphere} (hp : PlaneBudgets f)
    (hb : Function.Injective b) (ha : ∀ i, Tendsto (fun n => a n i) atTop (𝓝 (b i)))
    (hm : ∀ n i, f n (a n i) = ST2.standardMarks i) (hc : Conv f)
    (hq : ∀ᵐ z ∂(volume : Measure ℂ), ∀ i, S16.directionalReader (S16.rectangleProfile f z) i =
      S16.directionalReader (S16.rectangleProfile f z) (S16.quarterAxis i)) :
    Near f (S16.prescribedNormalization b) := by
  intro r hr
  obtain ⟨s, hs, N, hN, hu⟩ := P1383.mobius_limit hp hb ha hm hc hq hr
  have ht : Tendsto (fun n => r (s n)) atTop atTop := (hr.comp hs).tendsto_atTop
  have key : ∀ F : ℕ → ST2.Sphere ≃ₜ ST2.Sphere, TendstoUniformly (fun n => F n) N atTop →
      (∀ n i, F n (a (r (s n)) i) = ST2.standardMarks i) → N = S16.prescribedNormalization b := by
    intro F hF hFm
    refine mobius_unique hN hb fun i => ?_
    have t1 := hF.tendsto_comp (N.continuous.continuousAt (x := b i)) ((ha i).comp ht)
    exact tendsto_nhds_unique (t1.congr fun n => hFm n i) tendsto_const_nhds
  refine ⟨s, hs, ?_⟩
  rcases hu with hu | hu
  · have e := key _ hu fun n i => hm _ i
    subst e; exact Or.inl hu
  · have e := key _ hu fun n i => by
      change conjSphere (f _ _) = _
      rw [hm, conj_marks]
    subst e; exact Or.inr hu

/-- One stage: charts close to the identity have nearly the test values of the round sphere. -/
theorem val_le {g h : ST1.Sphere ≃ₜ ST1.Sphere} (q : ℕ) {k k' : ℕ}
    (hd : ∀ w, dist (g.symm w) (h.symm w) ≤ 1 / ((k : ℝ) + 1) - 1 / ((k' : ℝ) + 1)) : val g q k ≤ val h q k' := by
  refine P30.extremalLength_anti _ fun γ hγ => ?_
  have e : ∀ g : ST1.Sphere ≃ₜ ST1.Sphere, S12.curveRead
      ((⟨g.symm, g.symm.continuous⟩ : C(ST1.Sphere, ST1.Sphere)).comp γ) = fun t => g.symm (S12.curveRead γ t) :=
    fun g => by funext t; unfold S12.curveRead; first | rfl | (split_ifs <;> rfl)
  change (tests q k').Accepts _ at hγ
  change (tests q k).Accepts _
  rw [e] at hγ ⊢
  exact accepts_near q (fun t => hd (S12.curveRead γ t)) hγ

theorem low_eq (hc : Conv f) {F : ℕ → ST1.Sphere ≃ₜ ST1.Sphere} {s : ℕ → ℕ} (hs : StrictMono s)
    (hF : ∀ n q k, val (F n) q k = val (f (s n)) q k)
    (hu : TendstoUniformly (fun n => F n) (Homeomorph.refl ST1.Sphere) atTop) (q : ℕ) : low f q = round q := by
  have hi := inverses_converge hu
  rw [Metric.tendstoUniformly_iff] at hi
  have pos : ∀ k : ℕ, 0 < 1 / ((k : ℝ) + 1) - 1 / (((k + 1 : ℕ) : ℝ) + 1) := fun k => by
    rw [sub_pos]; apply one_div_lt_one_div_of_lt <;> push_cast <;> [positivity; linarith]
  choose c hk using hc q
  have hlow : low f q = ⨆ k, c k := iSup_congr fun k => (hk k).liminf_eq
  have hs' : ∀ k, Tendsto (fun n => val (F n) q k) atTop (𝓝 (c k)) := fun k =>
    ((hk k).comp hs.tendsto_atTop).congr fun n => (hF n q k).symm
  rw [hlow]
  refine le_antisymm (iSup_le fun k => ?_) (iSup_le fun k => ?_)
  · refine le_trans (le_of_tendsto (hs' k) ?_) (le_iSup (fun k => val (Homeomorph.refl _) q k) (k + 1))
    filter_upwards [hi _ (pos k)] with n hn
    exact val_le q fun w => by rw [dist_comm]; exact (hn w).le
  · refine le_trans (ge_of_tendsto (hs' (k + 1)) ?_) (le_iSup c (k + 1))
    filter_upwards [hi _ (pos k)] with n hn
    exact val_le q fun w => (hn w).le

theorem round_of_near (hc : Conv f) (h : Near f (Homeomorph.refl _)) (q : ℕ) : low f q = round q := by
  obtain ⟨s, hs, hu | hu⟩ := h id strictMono_id
  · exact low_eq hc hs (fun _ _ _ => rfl) hu q
  · exact low_eq hc hs (fun n q k => val_conj _ q k) hu q

theorem near_of_round {a : ℕ → Fin 3 → ST2.Sphere} (ha : ∀ i, Tendsto (fun n => a n i) atTop (𝓝 (ST2.standardMarks i)))
    (hm : ∀ n i, f n (a n i) = ST2.standardMarks i) (hc : Conv f) (hf : IsRound f) : Near f (Homeomorph.refl _) := by
  have h := near_of (planeBudgets hf) marks_injective ha hm hc
    (Eventually.of_forall fun z i => by rw [reader_one hc hf, reader_one hc hf])
  have e : Homeomorph.refl ST2.Sphere = S16.prescribedNormalization ST2.standardMarks :=
    mobius_unique const_limit.mobius marks_injective fun i => rfl
  rw [e]; exact h

/-- **The conclusion of Gap5 for one sample**: convergence along ONE subsequence is enough. -/
theorem reader_of_limit (hc : Conv f) {s : ℕ → ℕ} (hs : StrictMono s) {N : ST2.Sphere ≃ₜ ST2.Sphere}
    (hN : ST2.IsMobius N) (hu : TendstoUniformly (fun n => f (s n)) N atTop ∨
      TendstoUniformly (fun n => (f (s n)).trans conjSphere) N atTop) (z : ℂ) (i : Fin 4) :
    S16.directionalReader (S16.rectangleProfile f z) i = 1 := by
  have key : ∀ F : ℕ → ST2.Sphere ≃ₜ ST2.Sphere, Conv F → TendstoUniformly (fun n => F (s n)) N atTop →
      S16.directionalReader (S16.rectangleProfile F z) i = 1 := by
    intro F hF hu
    have hl : PlaneLimit (fun n => F (s n)) N.symm fun z => z := by
      refine ⟨P46.isMobius_symm _ hN, continuous_id, Function.injective_id, fun K _ => ?_, ⟨N.symm, N.symm.continuous⟩,
        inverses_converge hu⟩
      have h1 := (CompactSpace.uniformContinuous_of_continuous N.symm.continuous).comp_tendstoUniformly hu
      have h2 := (h1.comp fun z : ℂ => (pt z : ST2.Sphere)).tendstoUniformlyOn (s := K)
      refine h2.congr_right fun z _ => ?_
      exact N.symm_apply_apply _
    have h := P1383.reader_eq hF hs hl (z := z) (hasFDerivAt_id z) (by rw [det_id]; exact one_ne_zero) i
    rw [h, det_id]
    simp [P30.norm_axis i]
  rcases hu with hu | hu
  · exact key f hc hu
  · have h := key (fun n => (f n).trans conjSphere) (fun q k => by simp only [val_conj]; exact hc q k) hu
    have e : S16.rectangleProfile (fun n => (f n).trans conjSphere) z = S16.rectangleProfile f z := by
      funext k N i
      exact congrArg (fun u : ℕ → ℝ≥0∞ => limsup u atTop) (funext fun n => P1383.imageEL_conj (f n) _ _ _)
    rwa [e] at h

/-- Precomposition with a fixed homeomorphism. -/
theorem near_comp {φ : ST1.Sphere ≃ₜ ST1.Sphere} (h : Near f φ) : Near (fun n => φ.symm.trans (f n)) (Homeomorph.refl _) := by
  intro r hr
  obtain ⟨s, hs, hu⟩ := h r hr
  have e : (⇑(Homeomorph.refl ST1.Sphere)) = φ ∘ φ.symm := funext fun p => (φ.apply_symm_apply p).symm
  refine ⟨s, hs, hu.imp (fun hu => ?_) fun hu => ?_⟩ <;> rw [e] <;> exact hu.comp φ.symm

end CriticalFK.P1386
