import CriticalFK.P521Metric
import CriticalFK.P364Join
import CriticalFK.P372Prob
import CriticalFK.P365March
import CriticalFK.P365Shadow

/-! P521: E9.9 localization at one sample. A curve is cut into short steps, each step is a safe local
test, and the certificates are joined at small circuits. -/
noncomputable section
open Set MeasureTheory Filter Topology IGBlueprint
open scoped ENNReal NNReal
namespace CriticalFK.P521
open S17

variable {Ω : Type} {O : Window} {W : ℕ → Type} {E : PassageData Ω O W} {ω : Ω}

/-- Steps of one fixed size along a curve; only the last one may be shorter. -/
theorem exists_steps (γ : C(unitInterval, O)) {ρ : ℝ} (hρ : 0 < ρ) :
    ∃ (n : ℕ) (T : ℕ → unitInterval), Monotone T ∧ T 0 = 0 ∧ T (n + 1) = 1 ∧
      (∀ i, ∀ u ∈ Icc (T i) (T (i + 1)), dist (γ u) (γ (T i)) ≤ ρ) ∧
      ∀ i < n, ρ ≤ dist (γ (T (i + 1))) (γ (T i)) := by
  classical
  choose F h1 h2 h3 using fun t => P365.one_step γ (γ t).1 ρ t (by simpa using hρ.le)
  let T : ℕ → unitInterval := fun n => F^[n] 0
  have hT : ∀ n, T (n + 1) = F (T n) := fun n => Function.iterate_succ_apply' F n 0
  have hfar : ∀ n, T (n + 1) ≠ 1 → ρ ≤ dist (γ (T (n + 1))) (γ (T n)) := fun n hn => by
    rw [hT] at hn ⊢
    exact (h3 (T n)).resolve_left hn
  have hmono : Monotone T := monotone_nat_of_le_succ fun n => hT n ▸ h1 (T n)
  have hex : ∃ n, T (n + 1) = 1 := by
    by_contra hcon
    push Not at hcon
    obtain ⟨η, hη, hu⟩ := Metric.uniformContinuous_iff.1
      (CompactSpace.uniformContinuous_of_continuous γ.continuous) ρ hρ
    have hstep : ∀ n, (T n : ℝ) + η ≤ T (n + 1) := by
      intro n
      by_contra hlt
      refine absurd (hu (a := T (n + 1)) (b := T n) ?_) (not_lt.2 (hfar n (hcon n)))
      have : (T n : ℝ) ≤ T (n + 1) := hmono n.le_succ
      rw [Subtype.dist_eq, Real.dist_eq, abs_of_nonneg (by linarith)]
      linarith
    have hn : ∀ n : ℕ, (n : ℝ) * η ≤ T n := by
      intro n
      induction n with
      | zero => simpa using (T 0).2.1
      | succ n ih => push_cast; linarith [hstep n]
    obtain ⟨n, hn'⟩ := exists_nat_gt (1 / η)
    have := (div_lt_iff₀ hη).1 hn'
    linarith [hn n, (T n).2.2]
  refine ⟨Nat.find hex, T, hmono, rfl, Nat.find_spec hex, ?_, fun i hi => hfar i (Nat.find_min hex hi)⟩
  intro i u hu
  rw [hT] at hu
  exact h2 (T i) u hu

/-- Certificates between successive distinct points are realized by one chain of walks. -/
theorem chain_of_certificates (hE : Splicing E) (hpos : E.PositiveUnits) (hS : SmallCircuitsAt E ω)
    {P : ℕ → O} {R : ℕ → Set O} {c : ℕ → ℝ≥0} (m : ℕ)
    (hc : ∀ i ≤ m, ProtectedCertificate E ω (R i) (P i) (P (i + 1)) (c i))
    (hne : ∀ i ≤ m, P i ≠ P (i + 1)) : P364.ChainRealized E ω (m + 1) P R c := by
  have base : ∀ i ≤ m, P364.ChainRealized E ω (0 + 1) (fun k => P (i + k)) (fun k => R (i + k))
      (fun k => c (i + k)) := by
    intro i hi V hV ε η hε hη
    obtain ⟨hV0, hRV⟩ := hV 0 (by omega)
    filter_upwards [((P363.certificate_iff_free hE.1.1 ω _ _ _ _).1 (hc i hi)).2.2.2 _ hV0 hRV
      ε η hε hη] with j ⟨w, hw⟩
    refine ⟨fun _ => w, fun k hk => ?_, fun k hk => by omega⟩
    obtain rfl : k = 0 := by omega
    exact hw
  have hglue : ∀ {α : Type} (k : ℕ) (f : ℕ → α), P364.glue k f (fun l => f (k + l)) = f := by
    intro α k f
    funext i
    by_cases h : i < k
    · exact P364.glue_lt h
    · obtain ⟨l, rfl⟩ := Nat.exists_eq_add_of_le (not_lt.1 h)
      exact P364.glue_ge l
  induction m with
  | zero => simpa using base 0 le_rfl
  | succ m ih =>
    have h1 := ih (fun i hi => hc i (by omega)) (fun i hi => hne i (by omega))
      (fun i hi => base i (by omega))
    have h2 := P364.chain_join hE hpos hS (P := P) (Q := fun k => P (m + 1 + k)) (m := m) (n := 0)
      (R := R) (S := fun k => R (m + 1 + k)) (c := c) (d := fun k => c (m + 1 + k)) rfl
      (hne m (by omega)) (hne (m + 1) le_rfl).symm
      ((P363.certificate_iff_free hE.1.1 ω _ _ _ _).1 (hc m (by omega))).2.2.1 h1
      (base (m + 1) le_rfl)
    rwa [hglue, hglue, hglue] at h2

/-- A chain of walks near the steps of a curve is one walk which shadows the curve. -/
theorem shadow_of_chain (hE : Splicing E) (hpos : E.PositiveUnits) {j : ℕ} {γ : C(unitInterval, O)}
    {r : ℝ} (hr : 0 < r) {n : ℕ} (hn : 0 < n) {T : ℕ → unitInterval} (hT : Monotone T) (h0 : T 0 = 0)
    (h1 : T (n + 1) = 1) (hstep : ∀ i, ∀ u ∈ Icc (T i) (T (i + 1)), dist (γ u) (γ (T i)) ≤ r / 4)
    {v : ℕ → W j} (hv : ∀ i < n, E.available ω j (v i) ∧ dist (E.draw ω j (v i) 0) (γ (T i)) < r / 4 ∧
      dist (E.draw ω j (v i) 1) (γ (T (i + 1))) < r / 4 ∧
      range (E.draw ω j (v i)) ⊆ Metric.ball (γ (T i)) (r / 2))
    (hvv : ∀ i, i + 1 < n → E.draw ω j (v i) 1 = E.draw ω j (v (i + 1)) 0) :
    ∃ w : W j, E.available ω j w ∧ P365.Shadow E ω j γ r 1 w ∧
      E.cost ω j w ≤ ∑ i ∈ Finset.range n, E.cost ω j (v i) := by
  have key : ∀ k ≤ n, ∃ w : W j, E.available ω j w ∧ P365.Shadow E ω j γ r (T k) w ∧
      E.cost ω j w ≤ ∑ i ∈ Finset.range k, E.cost ω j (v i) ∧
      dist (E.draw ω j w 1) (γ (T k)) ≤ r / 4 ∧
      (k < n → E.draw ω j w 1 = E.draw ω j (v k) 0) := by
    intro k
    induction k with
    | zero =>
      intro _
      obtain ⟨hv0, hd0, -, -⟩ := hv 0 hn
      obtain ⟨p1, p2, p3, p4, -⟩ := (hE.1.1 ω j _ hv0).2.2.1 0 0 le_rfl (Nat.zero_le _)
      have hs := (hE.1.1 ω j _ hv0).1
      refine ⟨_, p1, P365.Shadow.start (by simpa using p2) ?_, ?_, ?_, fun _ => p4.trans hs⟩
      · intro t ht
        rw [h0] at ht
        obtain rfl : t = 0 := le_antisymm ht t.2.1
        rw [(hE.1.1 ω j _ p1).1, p3, hs]
        rw [h0] at hd0
        linarith
      · simp [PassageData.cost, p2]
      · rw [p4, hs]; exact hd0.le
    | succ k ih =>
      intro hk
      obtain ⟨w, w1, w2, w3, w4, w5⟩ := ih (by omega)
      obtain ⟨u1, -, u3, u4⟩ := hv k (by omega)
      have hx := w2.extend hE.1 w1 (hT k.le_succ) (fun t ht => by
        have := hstep k t ht
        linarith [dist_triangle_right (E.draw ω j w 1) (γ t) (γ (T k))])
      obtain ⟨u, a1, a2, a3, a4⟩ := hx.append hE w1 u1 (w5 (by omega)) (fun x hx => by
        have hx' : dist x (γ (T k)) < r / 2 := u4 hx
        have := hstep k (T (k + 1)) ⟨hT k.le_succ, le_rfl⟩
        linarith [dist_triangle_right x (γ (T (k + 1))) (γ (T k))])
      refine ⟨u, a1, a4, ?_, a3 ▸ u3.le, fun h => a3.trans (hvv k h)⟩
      rw [Finset.sum_range_succ]
      refine le_trans (le_of_eq ?_) (add_le_add_left w3 _)
      rw [P372.cost_eq hpos, P372.cost_eq hpos, P372.cost_eq hpos, a2, Nat.cast_add, ENNReal.add_div]
  obtain ⟨w, w1, w2, w3, w4, -⟩ := key n le_rfl
  refine ⟨w, w1, h1 ▸ w2.extend hE.1 w1 (hT n.le_succ) (fun t ht => ?_), w3⟩
  have := hstep n t ht
  linarith [dist_triangle_right (E.draw ω j w 1) (γ t) (γ (T n))]

/-- The localization step of p. 167 at every sample with small circuits. -/
theorem localization_at (hE : Splicing E) (hpos : E.PositiveUnits) {d : P02.Distance O}
    (hd : P02.IsLocalLengthMetric d) (hS : SmallCircuitsAt E ω) : S18.E9_9_localization E ω d := by
  intro C η hη _ hF γ hγ _ p hp ε hε
  obtain ⟨-, r, hr, hfol⟩ := hp
  have hK : IsCompact (range γ) := isCompact_range γ.continuous
  obtain ⟨ρ, hρ, hloc⟩ := local_certificate hd hK hF (half_pos hr)
  obtain ⟨u, hu⟩ : ∃ u, γ u ≠ γ 0 := by
    by_contra h
    push Not at h
    obtain ⟨s, t, hst⟩ := hγ
    exact hst ((h s).trans (h t).symm)
  have hu' : 0 < dist (γ u) (γ 0) := dist_pos.2 hu
  set σ := min (min (ρ / 2) (r / 4)) (dist (γ u) (γ 0) / 2) with hσ
  have hσ0 : 0 < σ := lt_min (lt_min (by linarith) (by linarith)) (by linarith)
  have hσ1 : σ ≤ ρ / 2 := (min_le_left _ _).trans (min_le_left _ _)
  have hσ2 : σ ≤ r / 4 := (min_le_left _ _).trans (min_le_right _ _)
  have hσ3 : σ ≤ dist (γ u) (γ 0) / 2 := min_le_right _ _
  obtain ⟨n, T, hT, h0, h1, hstep, hfar⟩ := exists_steps γ hσ0
  have hn : 0 < n := by
    rcases Nat.eq_zero_or_pos n with rfl | h
    · have := hstep 0 u ⟨h0 ▸ u.2.1, h1 ▸ u.2.2⟩
      rw [h0] at this
      linarith
    · exact h
  have hne : ∀ i < n, γ (T i) ≠ γ (T (i + 1)) := fun i hi h => by
    have := hfar i hi
    rw [h, dist_self] at this
    linarith
  let e : ℝ≥0 := ε / (2 * n)
  have he : 0 < e := by positivity
  let c : ℝ≥0 := (C - η).toNNReal
  have hbud : ∀ i < n, ∃ t : ℝ≥0, CertificateBudget E ω (Metric.ball (γ (T i)) (r / 2)) (γ (T i))
      (γ (T (i + 1))) t ∧ (t : ℝ≥0∞) ≤ c * d (γ (T i), γ (T (i + 1))) + e := by
    intro i hi
    obtain ⟨hfin, hle⟩ := hloc _ (mem_range_self (T i)) _ (mem_range_self (T (i + 1))) (hne i hi) (by
      have := hstep i (T (i + 1)) ⟨hT i.le_succ, le_rfl⟩
      rw [dist_comm]
      linarith)
    have hlt := lt_of_le_of_lt hle (ENNReal.lt_add_right (b := (e : ℝ≥0∞))
      (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hfin.ne) (by exact_mod_cast he.ne'))
    simp only [F_U, ite_eq_right (hne i hi), iInf_lt_iff] at hlt
    obtain ⟨t, ht, htl⟩ := hlt
    exact ⟨t, ht, htl.le⟩
  choose! t ht htl using hbud
  choose! K hKc hKs hKt using ht
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  have hch := chain_of_certificates hE hpos hS (P := fun i => γ (T i)) (R := K) (c := t) m
    (fun i hi => hKt i (by omega)) (fun i hi => hne i (by omega))
  filter_upwards [hch (fun i => Metric.ball (γ (T i)) (r / 2))
    (fun i hi => ⟨Metric.isOpen_ball, hKs i hi⟩) ⟨r / 4, by positivity⟩ e
    (show (0 : ℝ) < r / 4 by positivity) he] with j ⟨v, hv, hvv⟩
  obtain ⟨w, w1, w2, w3⟩ := shadow_of_chain hE hpos hr hn hT h0 h1
    (fun i u hu => (hstep i u hu).trans hσ2) (v := v)
    (fun i hi => ⟨(hv i hi).1, (hv i hi).2.1, (hv i hi).2.2.1, (hv i hi).2.2.2.1⟩) hvv
  refine ⟨w, w1, w2.follows hE.1 w1 le_rfl hfol, w3.trans ?_⟩
  have hlen : ∑ i ∈ Finset.range (m + 1), d (γ (T i), γ (T (i + 1))) ≤ P02.curveLength d γ := by
    refine le_trans (Finset.sum_le_sum_of_subset (Finset.range_mono (m + 1).le_succ)) ?_
    exact le_iSup_of_le (m + 1 + 1) (le_iSup_of_le T (le_iSup_of_le hT
      (le_iSup_of_le h0 (le_iSup_of_le h1 le_rfl))))
  have hee : ∑ _i ∈ Finset.range (m + 1), ((e : ℝ≥0∞) + e) = ε := by
    rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    have : ((m + 1 : ℕ) : ℝ≥0) * (e + e) = ε := by
      change ((m + 1 : ℕ) : ℝ≥0) * (ε / (2 * (m + 1 : ℕ)) + ε / (2 * (m + 1 : ℕ))) = ε
      have : ((m + 1 : ℕ) : ℝ≥0) ≠ 0 := by positivity
      field_simp
      ring
    exact_mod_cast this
  have hcc : (c : ℝ≥0∞) ≤ ((C - η / 2).toNNReal : ℝ≥0∞) := by
    exact_mod_cast Real.toNNReal_le_toNNReal (by linarith)
  calc ∑ i ∈ Finset.range (m + 1), E.cost ω j (v i)
      ≤ ∑ i ∈ Finset.range (m + 1), ((c : ℝ≥0∞) * d (γ (T i), γ (T (i + 1))) + (e + e)) := by
        refine Finset.sum_le_sum fun i hi => ?_
        have hi' := Finset.mem_range.1 hi
        refine (hv i hi').2.2.2.2.trans ?_
        rw [← add_assoc]
        exact add_le_add_left (htl i hi') _
    _ = c * ∑ i ∈ Finset.range (m + 1), d (γ (T i), γ (T (i + 1))) + ε := by
        rw [Finset.sum_add_distrib, hee, Finset.mul_sum]
    _ ≤ _ := add_le_add_left (mul_le_mul' hcc hlen) _

end CriticalFK.P521
