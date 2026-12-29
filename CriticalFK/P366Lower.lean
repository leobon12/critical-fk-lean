import CriticalFK.P366Walk
import CriticalFK.S17StatementsChains
import Mathlib.Data.Set.Finite.List

/-! P366: U9.lower-chain, proved without hypotheses. -/
noncomputable section
open Set Filter MeasureTheory Topology IGBlueprint
open scoped ENNReal NNReal
namespace CriticalFK.P366
open CriticalFK.S17

theorem dist_le_internal {O : Window} (D : P02.Distance O) (A : Set O) (x y : O) :
    D (x, y) ≤ P02.internalDistance D A x y := by
  refine le_iInf fun p => le_iInf fun h0 => le_iInf fun h1 => le_iInf fun _ => ?_
  let t : ℕ → unitInterval := fun n => if n = 0 then 0 else 1
  have ht : Monotone t := by
    intro m n hmn
    by_cases hm : m = 0
    · simp [t, hm]
    · have hn : n ≠ 0 := by omega
      simp [t, hm, hn]
  refine le_trans ?_ (le_iSup_of_le 1 (le_iSup_of_le t (le_iSup_of_le ht
    (le_iSup_of_le (by simp [t]) (le_iSup_of_le (by simp [t]) le_rfl)))))
  simp [t, h0, h1]

theorem modulus {O : Window} {D : P02.Distance O} (hD : P02.IsLocalLengthMetric D) (x : O)
    {ε : ℝ} (hε : 0 < ε) : ∃ ρ : ℝ, 0 < ρ ∧ ∀ z : O, dist z x < ρ → D (x, z) ≤ ENNReal.ofReal ε := by
  have hc : Continuous fun z : O => D (x, z) := D.continuous.comp (by fun_prop)
  have h := hc.tendsto x
  simp only [hD.metric.1 x] at h
  exact Metric.eventually_nhds_iff.1 (h.eventually_le_const (ENNReal.ofReal_pos.2 hε))

theorem positive_floor {α : Type*} {S : Finset α} (hS : S.Nonempty) {f : α → ℝ}
    (hf : ∀ s ∈ S, 0 < f s) : ∃ m, 0 < m ∧ ∀ s ∈ S, m ≤ f s := by
  obtain ⟨s, hs, h⟩ := S.exists_min_image f hS
  exact ⟨f s, hf s hs, h⟩

def wsum (ξ : ℝ) {S : Finset S15.Shell} (l : List S) : ℝ :=
  (l.map fun t => S18.weight ξ t.1.label).sum

theorem weight_pos' (ξ : ℝ) (i : ℤ) : 0 < S18.weight ξ i := Real.rpow_pos_of_pos two_pos _

theorem wsum_nonneg (ξ : ℝ) {S : Finset S15.Shell} (l : List S) : 0 ≤ wsum ξ l := by
  apply List.sum_nonneg
  simp only [List.mem_map]
  rintro _ ⟨t, -, rfl⟩
  exact (weight_pos' ξ _).le

theorem ofReal_wsum {b : ℝ} (hb : 0 ≤ b) (ξ : ℝ) {S : Finset S15.Shell} (l : List S) :
    (l.map fun t => ENNReal.ofReal (b * S18.weight ξ t.1.label)).sum =
      ENNReal.ofReal (b * wsum ξ l) := by
  induction l with
  | nil => simp [wsum]
  | cons t l ih =>
    have h : wsum ξ (t :: l) = S18.weight ξ t.1.label + wsum ξ l := by simp [wsum]
    rw [List.map_cons, List.sum_cons, ih, h, mul_add, ENNReal.ofReal_add
      (mul_nonneg hb (weight_pos' ξ _).le) (mul_nonneg hb (wsum_nonneg ξ l))]

theorem charge_sum (k η ξ : ℝ) {S : Finset S15.Shell} (l : List S) :
    (l.map fun t => k * S18.weight ξ t.1.label - η).sum = k * wsum ξ l - l.length * η := by
  induction l with
  | nil => simp [wsum]
  | cons t l ih =>
    have h : wsum ξ (t :: l) = S18.weight ξ t.1.label + wsum ξ l := by simp [wsum]
    rw [List.map_cons, List.sum_cons, ih, h, List.length_cons]
    push_cast; ring

theorem length_wsum {ξ m : ℝ} {S : Finset S15.Shell}
    (hm : ∀ s ∈ S, m ≤ S18.weight ξ s.label) (l : List S) : l.length * m ≤ wsum ξ l := by
  induction l with
  | nil => simp [wsum]
  | cons t l ih =>
    have h : wsum ξ (t :: l) = S18.weight ξ t.1.label + wsum ξ l := by simp [wsum]
    have := hm t.1 t.2
    rw [h, List.length_cons]
    push_cast; linarith

variable {Ω : Type} {O : Window} {W : ℕ → Type} {E : PassageData Ω O W} {ω : Ω}
  {D : P02.Distance O} {g : S15.ShellGeometry} {K : Set O} {b k ξ : ℝ}
  {u : ℕ → ℕ} {w : (j : ℕ) → W (u j)} {x y : O}

/-- One cover, one walk far along the sequence: a chain of complete steps. -/
theorem fixed_cover (hsp : Splicing E) (hpu : E.PositiveUnits)
    (hD : P02.IsLocalLengthMetric D) (hmesh : VanishingEdgeMesh E ω)
    (hg : g.Valid) (hgo : g.outer + 2 * g.clearance < g.enlargement) (hb : 0 < b)
    {S : Finset S15.Shell} {r : ℝ} (hcov : LowerCover E ω D g K S r b k ξ)
    (hP : Protected E ω u w K x y) {ε ρ : ℝ} (hε : 0 < ε)
    (hρx : ∀ z : O, dist z x < ρ → D (x, z) ≤ ENNReal.ofReal ε)
    (hρy : ∀ z : O, dist z y < ρ → D (y, z) ≤ ENNReal.ofReal ε)
    (hr : (2 * (g.outer + 2 * g.clearance) + 1) * r < ρ) {η : ℝ} (hη : 0 < η) :
    ∀ᶠ n in atTop, ∃ l : List S, D (x, y) ≤ ENNReal.ofReal (b * wsum ξ l + 2 * ε) ∧
      k * wsum ξ l - l.length * η ≤
        (E.edges ω (u n) (w n) : ℝ) / E.denominator (u n) := by
  classical
  obtain ⟨hu, -, hx, hy, hav, h0, h1, hV⟩ := hP
  obtain ⟨⟨hhole, hrad⟩, hlow⟩ := hcov
  obtain ⟨hc, hci, hio, hoe, -⟩ := id hg
  obtain ⟨s₀, hs₀, hxs₀⟩ := hhole x hx
  have hrpos : 0 < r := (hrad s₀ hs₀).1.trans_le (hrad s₀ hs₀).2.1
  have hA : 0 < g.outer + 2 * g.clearance := by linarith
  have hatt : ∀ s ∈ S, att g s ≤ (g.outer + 2 * g.clearance) * r := fun s hs =>
    mul_le_mul_of_nonneg_left (hrad s hs).2.1 hA.le
  have hopen : ∀ s, IsOpen (hole (O := O) g s) := fun s =>
    Metric.isOpen_ball.preimage continuous_subtype_val
  have hinner : ∀ s ∈ S, (g.inner - g.clearance) * s.radius ≤ att g s := fun s hs =>
    mul_le_mul_of_nonneg_right (by linarith) (hrad s hs).1.le
  obtain ⟨m, hm0, hm⟩ := positive_floor ⟨s₀, hs₀⟩ (f := fun s => g.clearance * s.radius)
    (fun s hs => mul_pos hc (hrad s hs).1)
  have hut := hu.tendsto_atTop
  have e1 := hut.eventually (hmesh m hm0)
  have e2 : ∀ᶠ n in atTop, ∀ s ∈ S, ∀ v : W (u n), E.available ω (u n) v →
      Traverses g s (E.draw ω (u n) v) →
        ENNReal.ofReal (k * S18.weight ξ s.label - η) ≤ E.cost ω (u n) v :=
    hut.eventually ((Filter.eventually_all_finset S).2 fun s hs => (hlow s hs).1 η hη)
  have e3 := hV (⋃ s ∈ S, hole g s) (isOpen_biUnion fun s _ => hopen s)
    (fun z hz => by obtain ⟨s, hs, h⟩ := hhole z hz; exact mem_biUnion hs h)
  have e4 := h0.eventually ((hopen s₀).mem_nhds hxs₀)
  have e5 := h1.eventually (Metric.ball_mem_nhds y hrpos)
  let F : ℂ → ℝ≥0∞ := fun z => if h : z ∈ (O : Set ℂ) then D (x, ⟨z, h⟩) else 0
  have hF : ∀ z (h : z ∈ (O : Set ℂ)), F z = D (x, ⟨z, h⟩) := fun z h => dite_eq_left h
  have hin : ∀ s ∈ S, ∀ p : ℂ, dist p s.center = att g s → p ∈ (O : Set ℂ) := fun s hs p hp =>
    (hrad s hs).2.2 (by
      rw [Metric.mem_closedBall, hp]
      exact mul_le_mul_of_nonneg_right hgo.le (hrad s hs).1.le)
  have he : ∀ s ∈ S, x.1 ∈ Metric.closedBall s.center (att g s) →
      ∀ p, dist p s.center = att g s → F p ≤ ENNReal.ofReal ε := by
    intro s hs hxs p hp
    rw [hF p (hin s hs p hp)]
    refine hρx _ ?_
    have t1 := dist_triangle_right p x.1 s.center
    have t2 : dist x.1 s.center ≤ att g s := hxs
    have t3 := hatt s hs
    change dist p x.1 < ρ
    linarith
  have hW : ∀ s ∈ S, ∀ p q, dist p s.center = att g s → dist q s.center = att g s →
      F p ≤ F q + ENNReal.ofReal (b * S18.weight ξ s.label) := by
    intro s hs p q hp hq
    rw [hF p (hin s hs p hp), hF q (hin s hs q hq)]
    exact (hD.metric.2.2.2 _ ⟨q, hin s hs q hq⟩ _).trans (add_le_add le_rfl
      ((dist_le_internal D _ _ _).trans ((hlow s hs).2 ⟨q, hin s hs q hq⟩ hq ⟨p, hin s hs p hp⟩ hp)))
  filter_upwards [e1, e2, e3, e4, e5] with n i1 i2 i3 i4 i5
  have hlaws := hsp.1.1 ω (u n) (w n) (hav n)
  have hholes : ∀ a ≤ E.edges ω (u n) (w n), ∃ s ∈ S, E.vertex ω (u n) (w n) a ∈ hole g s := by
    intro a ha
    obtain ⟨-, -, j0, -, js⟩ := hlaws.2.2.1 a a le_rfl ha
    have : E.vertex ω (u n) (w n) a ∈ ⋃ s ∈ S, hole g s := i3 (js ⟨0, j0⟩)
    simpa using this
  have hxatt : x.1 ∈ Metric.closedBall s₀.center (att g s₀) := by
    have t : dist x.1 s₀.center < (g.inner - g.clearance) * s₀.radius := hxs₀
    exact t.le.trans (hinner s₀ hs₀)
  obtain ⟨l, s', hs', l1, l2, l3⟩ := march hsp.1 hg (hpu _) (hav n) (fun s hs => (hrad s hs).1)
    hholes i1 hm i2 he hW _ 0 rfl (Nat.zero_le _) s₀ hs₀ (by rw [hlaws.1]; exact i4)
    _ le_rfl (inv_start hxatt)
  refine ⟨l, ?_, by rw [charge_sum] at l3; simpa using l3⟩
  rw [ofReal_wsum hb.le] at l2
  have hW0 : 0 ≤ b * wsum ξ l := mul_nonneg hb.le (wsum_nonneg ξ l)
  rw [hlaws.2.1] at l1
  have i5' : dist (E.draw ω (u n) (w n) 1).1 y.1 < r := i5
  have hyatt : dist y.1 s'.center < att g s' + r := by
    have := dist_triangle_left y.1 s'.center (E.draw ω (u n) (w n) 1).1
    linarith
  have hatt' := hatt s' hs'
  rcases l2 s'.center (att g s') Subset.rfl with hxs | ⟨q, hq, hq'⟩
  · refine (hρx y ?_).trans (ENNReal.ofReal_le_ofReal (by linarith))
    have t1 := dist_triangle_right y.1 x.1 s'.center
    have t2 : dist x.1 s'.center ≤ att g s' := hxs
    change dist y.1 x.1 < ρ
    linarith
  · have hqO := hin s' hs' q hq
    rw [hF q hqO] at hq'
    have hyq : D (y, ⟨q, hqO⟩) ≤ ENNReal.ofReal ε := by
      refine hρy _ ?_
      have t1 := dist_triangle_right q y.1 s'.center
      change dist q y.1 < ρ
      linarith
    rw [hD.metric.2.2.1] at hyq
    calc D (x, y) ≤ _ := hD.metric.2.2.2 x ⟨q, hqO⟩ y
      _ ≤ ENNReal.ofReal ε + ENNReal.ofReal (b * wsum ξ l) + ENNReal.ofReal ε := add_le_add hq' hyq
      _ = ENNReal.ofReal (b * wsum ξ l + 2 * ε) := by
        rw [← ENNReal.ofReal_add hε.le hW0, ← ENNReal.ofReal_add (by linarith) hε.le]
        congr 1; ring

/-- One chain serves all walks: bounded length leaves finitely many chains. -/
theorem fixed_chain {S : Finset S15.Shell} (hSne : S.Nonempty) (hk : 0 < k)
    {c : ℕ → ℝ} {B : ℝ≥0} (hB : ∀ᶠ n in atTop, c n ≤ B) {Q : List S → Prop}
    (h : ∀ η : ℝ, 0 < η → ∀ᶠ n in atTop, ∃ l : List S, Q l ∧
      k * wsum ξ l - l.length * η ≤ c n) :
    ∃ l : List S, Q l ∧ ENNReal.ofReal (k * wsum ξ l) ≤
      liminf (fun n => ENNReal.ofReal (c n)) atTop := by
  obtain ⟨m, hm0, hm⟩ := positive_floor hSne (f := fun s => S18.weight ξ s.label)
    (fun s _ => weight_pos' ξ _)
  have hη₀ : 0 < k * m / 2 := by positivity
  obtain ⟨M, hM⟩ : ∃ M : ℕ, (B : ℝ) / (k * m / 2) ≤ M := exists_nat_ge _
  have hlen : ∀ η : ℝ, η ≤ k * m / 2 → ∀ (l : List S) (t : ℝ), t ≤ B →
      k * wsum ξ l - l.length * η ≤ t → l.length ≤ M := by
    intro η hη l t ht hl
    have h1 := mul_le_mul_of_nonneg_left (length_wsum hm l) hk.le
    have h2 : (l.length : ℝ) * η ≤ l.length * (k * m / 2) :=
      mul_le_mul_of_nonneg_left hη (Nat.cast_nonneg _)
    have h3 : (l.length : ℝ) ≤ (B : ℝ) / (k * m / 2) := by
      rw [le_div_iff₀ hη₀]; nlinarith
    exact_mod_cast h3.trans hM
  have hfin : {l : List S | l.length ≤ M ∧ Q l}.Finite :=
    (List.finite_length_le S M).subset fun l hl => hl.1
  have hne : {l : List S | l.length ≤ M ∧ Q l}.Nonempty := by
    obtain ⟨n, ⟨l, hl, hl'⟩, hn⟩ := ((h _ hη₀).and hB).exists
    exact ⟨l, hlen _ le_rfl l _ hn hl', hl⟩
  obtain ⟨l, ⟨-, hl⟩, hmin⟩ := exists_min_image _ (fun l : List S => wsum ξ l) hfin hne
  refine ⟨l, hl, ENNReal.le_of_forall_pos_le_add fun δ hδ _ => ?_⟩
  have hδ' : (0 : ℝ) < δ := hδ
  have hM1 : (0 : ℝ) < M + 1 := by positivity
  have hη : 0 < min (k * m / 2) (δ / (M + 1)) := lt_min hη₀ (by positivity)
  have key : ENNReal.ofReal (k * wsum ξ l - δ) ≤
      liminf (fun n => ENNReal.ofReal (c n)) atTop := by
    apply le_liminf_of_le (by isBoundedDefault)
    filter_upwards [h _ hη, hB] with n ⟨l', hQ, hl'⟩ hn
    apply ENNReal.ofReal_le_ofReal
    have h1 := hlen _ (min_le_left _ _) l' _ hn hl'
    have h2 := mul_le_mul_of_nonneg_left (hmin l' ⟨h1, hQ⟩) hk.le
    have h3 : (l'.length : ℝ) * min (k * m / 2) (δ / (M + 1)) ≤ (M + 1) * (δ / (M + 1)) := by
      apply mul_le_mul _ (min_le_right _ _) hη.le hM1.le
      have : (l'.length : ℝ) ≤ M := by exact_mod_cast h1
      linarith
    rw [mul_div_cancel₀ _ hM1.ne'] at h3
    linarith
  calc ENNReal.ofReal (k * wsum ξ l)
      = ENNReal.ofReal ((k * wsum ξ l - δ) + δ) := by rw [sub_add_cancel]
    _ ≤ ENNReal.ofReal (k * wsum ξ l - δ) + ENNReal.ofReal δ := ENNReal.ofReal_add_le
    _ ≤ _ := add_le_add key (by rw [ENNReal.ofReal_coe_nnreal])

/-- Choose errors tending to zero from an eventual statement at each tolerance. -/
theorem diagonal {P : ℕ → ℝ → Prop} (hmono : ∀ N s t, s ≤ t → P N s → P N t)
    (h0 : ∀ N, ∃ t, P N t) (h : ∀ ε : ℝ, 0 < ε → ∀ᶠ N in atTop, P N ε) :
    ∃ e : ℕ → ℝ, Tendsto e atTop (𝓝 0) ∧ ∀ N, P N (e N) := by
  let A : ℕ → Set ℝ := fun N => {t | 0 ≤ t ∧ P N t}
  have hbdd : ∀ N, BddBelow (A N) := fun N => ⟨0, fun t ht => ht.1⟩
  have hne : ∀ N, (A N).Nonempty := fun N => by
    obtain ⟨t, ht⟩ := h0 N
    exact ⟨max t 0, le_max_right _ _, hmono N _ _ (le_max_left _ _) ht⟩
  have hpos : ∀ N : ℕ, (0 : ℝ) < 1 / ((N : ℝ) + 1) := fun N => by positivity
  have hs : Tendsto (fun N => sInf (A N)) atTop (𝓝 0) := by
    rw [tendsto_order]
    refine ⟨fun a ha => Eventually.of_forall fun N =>
      ha.trans_le (le_csInf (hne N) fun t ht => ht.1), fun a ha => ?_⟩
    filter_upwards [h (a / 2) (half_pos ha)] with N hN
    exact (csInf_le (hbdd N) ⟨(half_pos ha).le, hN⟩).trans_lt (half_lt_self ha)
  refine ⟨fun N => sInf (A N) + 1 / ((N : ℝ) + 1), ?_, fun N => ?_⟩
  · simpa using hs.add tendsto_one_div_add_atTop_nhds_zero_nat
  · obtain ⟨t, ht, htl⟩ := exists_lt_of_csInf_lt (hne N) (lt_add_of_pos_right (sInf (A N)) (hpos N))
    exact hmono N _ _ htl.le ht.2

def ledger {S : Finset S15.Shell} (l : List S) : ChainLedger :=
  ⟨l.length, fun i => (l[i]).1, fun _ => 0, fun _ => 0, fun _ => 0⟩

theorem ledger_weight (ξ : ℝ) {S : Finset S15.Shell} (l : List S) :
    (ledger l).weightSum ξ = wsum ξ l :=
  Fin.sum_univ_fun_getElem l fun t => S18.weight ξ t.1.label

/-- U9.lower-chain. -/
theorem U9_lower_chain_of : S17.U9_lower_chain := by
  intro Ω O W E hsp hpu ω D hD hmesh g K S r b k ξ hg hgo hb hk hξ hr _ hcov u w x y B hP hB
  set Λ := liminf (fun j => E.cost ω (u j) (w j)) atTop with hΛ
  have hΛB : Λ ≤ B := liminf_le_of_frequently_le' hB.frequently
  have hB' : ∀ᶠ n in atTop, (E.edges ω (u n) (w n) : ℝ) / E.denominator (u n) ≤ B := by
    filter_upwards [hB] with n hn
    rw [PassageData.cost, ← ENNReal.ofReal_coe_nnreal,
      ENNReal.ofReal_le_ofReal_iff B.coe_nonneg] at hn
    exact hn
  let P : ℕ → ℝ → Prop := fun N ε => ∃ l : List (S N),
    D (x, y) ≤ ENNReal.ofReal (b * wsum ξ l + ε) ∧ ENNReal.ofReal (k * wsum ξ l) ≤ Λ
  have hP' : ∀ ε : ℝ, 0 < ε → ∀ᶠ N in atTop, P N ε := by
    intro ε hε
    obtain ⟨ρ, hρ, h1⟩ := modulus hD x (half_pos hε)
    obtain ⟨ρ', hρ', h2⟩ := modulus hD y (half_pos hε)
    have hr' := hr.const_mul (2 * (g.outer + 2 * g.clearance) + 1)
    rw [mul_zero] at hr'
    filter_upwards [hr'.eventually_lt_const (lt_min hρ hρ')] with N hN
    have hSne : (S N).Nonempty := by
      obtain ⟨s, hs, -⟩ := (hcov N).1.1 x hP.2.2.1
      exact ⟨s, hs⟩
    obtain ⟨l, hl, hl'⟩ := fixed_chain (ξ := ξ) hSne hk hB'
      (Q := fun l => D (x, y) ≤ ENNReal.ofReal (b * wsum ξ l + 2 * (ε / 2)))
      (fun η hη => fixed_cover hsp hpu hD hmesh hg hgo hb (hcov N) hP (half_pos hε)
        (fun z hz => h1 z (hz.trans_le (min_le_left _ _)))
        (fun z hz => h2 z (hz.trans_le (min_le_right _ _))) hN hη)
    exact ⟨l, by rwa [mul_div_cancel₀ _ two_ne_zero] at hl, hl'⟩
  have hfin : D (x, y) ≠ ∞ := by
    obtain ⟨N, l, hl, -⟩ := (hP' 1 one_pos).exists
    exact ne_top_of_le_ne_top ENNReal.ofReal_ne_top hl
  obtain ⟨e, he, hPe⟩ := diagonal (P := P)
    (fun N s t hst ⟨l, hl, hl'⟩ => ⟨l, hl.trans (ENNReal.ofReal_le_ofReal (by linarith)), hl'⟩)
    (fun N => ⟨(D (x, y)).toReal, [], by simp [wsum, ENNReal.ofReal_toReal hfin], by simp [wsum]⟩)
    hP'
  choose l hl hl' using hPe
  refine ⟨fun N => ledger (l N), e, he, fun N => ⟨?_, fun i => ((l N)[i]).2, ?_, ?_, ?_⟩, ?_⟩
  · exact ⟨fun _ => le_rfl, fun _ _ _ => le_rfl⟩
  · rw [ledger_weight]; exact hl N
  · rw [ledger_weight]; exact hl' N
  · intro m hm hmS
    have h1 := (hl' N).trans hΛB
    rw [← ENNReal.ofReal_coe_nnreal, ENNReal.ofReal_le_ofReal_iff B.coe_nonneg] at h1
    have h2 := mul_le_mul_of_nonneg_left (length_wsum hmS (l N)) hk.le
    rw [le_div_iff₀ (mul_pos hk hm)]
    change ((l N).length : ℝ) * (k * m) ≤ B
    linarith
  · have hlim : Tendsto (fun N => Λ + ENNReal.ofReal (k / b * e N)) atTop (𝓝 Λ) := by
      have h1 := ENNReal.tendsto_ofReal (he.const_mul (k / b))
      rw [mul_zero, ENNReal.ofReal_zero] at h1
      simpa using (tendsto_const_nhds (x := Λ)).add h1
    refine ge_of_tendsto' hlim fun N => ?_
    have hkb : 0 ≤ k / b := (div_pos hk hb).le
    calc ENNReal.ofReal (k / b) * D (x, y)
        ≤ ENNReal.ofReal (k / b) * ENNReal.ofReal (b * wsum ξ (l N) + e N) := by gcongr; exact hl N
      _ = ENNReal.ofReal (k * wsum ξ (l N) + k / b * e N) := by
        rw [← ENNReal.ofReal_mul hkb]; congr 1; field_simp
      _ ≤ ENNReal.ofReal (k * wsum ξ (l N)) + ENNReal.ofReal (k / b * e N) := ENNReal.ofReal_add_le
      _ ≤ _ := add_le_add (hl' N) le_rfl

end CriticalFK.P366
