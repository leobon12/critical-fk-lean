import CriticalFK.P526Mesh
import CriticalFK.P526Ascoli
import CriticalFK.I01StatementsTrunks
import CriticalFK.P1434Repair

/-! P526: at one sample point every vertex has a cheap neighbour which stays away from the limit
of its places (p. 179, "available side of a positive lifetime"). -/
noncomputable section
open MeasureTheory Filter Set Topology
open scoped ENNReal NNReal Classical
namespace CriticalFK.P526
open I01

variable {Ω : Type} [MeasurableSpace Ω]

theorem segment_word_length (p t : ℕ) (d : F14.DiskCode) : (F14.runSegment p t d).word.length ≤ t := by
  induction t generalizing d with
  | zero => simp [F14.runSegment]
  | succ t ih =>
    simp only [F14.runSegment]
    split
    · simpa only [F14.SegmentOutput.prepend, List.length_cons] using Nat.add_le_add_right (ih _) 1
    · simp

theorem trunk_lifetime {n : ℕ} (s : ST1.Sample (ST4.size n)) (z : EmbeddedCode (ST1.representative s.1)) :
    (originalTrunk s z).lifetime ∈ Icc (0:ℝ) 1 := by
  have h := segment_word_length z.1.perimeter (F14.segmentBudget z.1.perimeter) z.1
  constructor
  · exact div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
  · exact div_le_one_of_le₀ (Nat.cast_le.mpr h) (Nat.cast_nonneg _)

/-- The i-th trunk of the j-th map at this sample point. -/
def trk (x : SpatialData Ω) (ω : Ω) (j : ℕ) (i : Fin (sphereTrunks (x.finite j ω)).length) : S19.Trunk :=
  (sphereTrunks (x.finite j ω))[i]

theorem trk_lifetime (x : SpatialData Ω) (ω : Ω) (j : ℕ) (i) : (trk x ω j i).lifetime ∈ Icc (0:ℝ) 1 := by
  have h : trk x ω j i ∈ sphereTrunks (x.finite j ω) := List.getElem_mem _
  obtain ⟨z, _, hz⟩ := List.mem_map.mp h
  rw [← hz]
  exact trunk_lifetime _ z

/-- Trunks are constant before 0 and after their lifetime. -/
def AllPadded (x : SpatialData Ω) (ω : Ω) : Prop := ∀ j i, (trk x ω j i).Padded

/-- Chronological modulus in the graph distance, along the subsequence `r`. -/
def CostModulus (x : SpatialData Ω) (ω : Ω) (r : ℕ → ℕ) (K : ℕ) : Prop :=
  ∀ ε > 0, ∃ δ > 0, ∀ᶠ k in atTop, ∀ i, (trk x ω (r k) i).band ≤ K →
    ∀ s ∈ Icc 0 (trk x ω (r k) i).lifetime, ∀ t ∈ Icc 0 (trk x ω (r k) i).lifetime, |s - t| ≤ δ →
      cost x ω (r k) (rep (samp x ω (r k)) ((trk x ω (r k) i).curve s))
        (rep (samp x ω (r k)) ((trk x ω (r k) i).curve t)) ≤ ε

theorem CostModulus.comp {x : SpatialData Ω} {ω : Ω} {r : ℕ → ℕ} {K : ℕ} (h : CostModulus x ω r K)
    {φ : ℕ → ℕ} (hφ : StrictMono φ) : CostModulus x ω (r ∘ φ) K := fun ε hε => by
  obtain ⟨δ, hδ, h⟩ := h ε hε
  exact ⟨δ, hδ, hφ.tendsto_atTop.eventually h⟩

/-- Cheap in the graph forces near on the sphere. -/
theorem space_modulus {x : SpatialData Ω} {D : ST2.DGMetric} {c : ℝ≥0} {ω : Ω} (hc : 0 < c)
    (hd : IsDist (refd x D ω)) (hf : FlagFine x ω) (hl : LowerAll x D c ω)
    {r : ℕ → ℕ} (hr : StrictMono r) {K : ℕ} (hm : CostModulus x ω r K)
    (i : (k : ℕ) → Fin (sphereTrunks (x.finite (r k) ω)).length)
    (hi : ∀ k, (trk x ω (r k) (i k)).band ≤ K) :
    ∀ ε > 0, ∃ δ > 0, ∀ᶠ k in atTop, ∀ s ∈ Icc 0 (trk x ω (r k) (i k)).lifetime,
      ∀ t ∈ Icc 0 (trk x ω (r k) (i k)).lifetime, |s - t| ≤ δ →
        dist ((trk x ω (r k) (i k)).curve s) ((trk x ω (r k) (i k)).curve t) < ε := by
  intro ε hε
  by_contra hcon
  push Not at hcon
  have hstep : ∀ m N : ℕ, ∃ k ≥ N, ∃ s ∈ Icc 0 (trk x ω (r k) (i k)).lifetime,
      ∃ t ∈ Icc 0 (trk x ω (r k) (i k)).lifetime, |s - t| ≤ 1 / ((m:ℝ) + 1) ∧
        ε ≤ dist ((trk x ω (r k) (i k)).curve s) ((trk x ω (r k) (i k)).curve t) := by
    intro m N
    have h := hcon (1 / ((m:ℝ) + 1)) (by positivity)
    exact (frequently_atTop.mp h) N
  obtain ⟨ψ, hψ, hψ'⟩ := extraction_forall_of_frequently
    (fun m => frequently_atTop.mpr (hstep m))
  choose s hs t ht hst hfar using hψ'
  let u : (m : ℕ) → S19.FiniteDart (x.index (r (ψ m))) := fun m =>
    rep (samp x ω (r (ψ m))) ((trk x ω (r (ψ m)) (i (ψ m))).curve (s m))
  let v : (m : ℕ) → S19.FiniteDart (x.index (r (ψ m))) := fun m =>
    rep (samp x ω (r (ψ m))) ((trk x ω (r (ψ m)) (i (ψ m))).curve (t m))
  obtain ⟨⟨p, q⟩, _, φ, hφ, hpq⟩ := (isCompact_univ (X := ST1.Sphere × ST1.Sphere)).tendsto_subseq
    (x := fun m => (loc x ω (r (ψ m)) (u m), loc x ω (r (ψ m)) (v m))) (fun _ => mem_univ _)
  have hp : Tendsto (fun m => loc x ω (r (ψ (φ m))) (u (φ m))) atTop (𝓝 p) :=
    (continuous_fst.tendsto _).comp hpq
  have hq : Tendsto (fun m => loc x ω (r (ψ (φ m))) (v (φ m))) atTop (𝓝 q) :=
    (continuous_snd.tendsto _).comp hpq
  have hsub : StrictMono fun m => r (ψ (φ m)) := hr.comp (hψ.comp hφ)
  have hzero : (c:ℝ) * refd x D ω (p,q) ≤ 0 := by
    refine le_of_forall_pos_le_add fun e he => ?_
    obtain ⟨δ, hδ, hev⟩ := hm e he
    have h1 : ∀ᶠ m in atTop, 1 / (((φ m : ℕ):ℝ) + 1) ≤ δ :=
      (tendsto_one_div_add_atTop_nhds_zero_nat.comp hφ.tendsto_atTop).eventually_le_const hδ
    obtain ⟨N, hN⟩ := eventually_atTop.mp
      (h1.and ((hψ.comp hφ).tendsto_atTop.eventually hev))
    rw [zero_add]
    refine hl (fun m => r (ψ (φ (m + N)))) (fun a b h => hsub (by omega))
      (fun m => u (φ (m+N))) (fun m => v (φ (m+N))) p q
      (hp.comp (tendsto_add_atTop_nat N)) (hq.comp (tendsto_add_atTop_nat N)) e fun m => ?_
    obtain ⟨h2, h3⟩ := hN (m+N) (Nat.le_add_left _ _)
    exact h3 (i _) (hi _) _ (hs _) _ (ht _) ((hst _).trans h2)
  have hpq0 : refd x D ω (p,q) = 0 := by
    have h0 := hd.nonneg p q
    have hc' : (0:ℝ) < c := hc
    nlinarith
  have hpq' := hd.2.1 p q hpq0
  subst hpq'
  have hu := (hsub.tendsto_atTop.eventually (hf.rep_near (ε := ε/4) (by linarith)))
  have h1 := (Metric.tendsto_nhds.mp hp (ε/4) (by linarith))
  have h2 := (Metric.tendsto_nhds.mp hq (ε/4) (by linarith))
  obtain ⟨m, hm1, hm2, hm3⟩ := (hu.and (h1.and h2)).exists
  have e1 := hm1 ((trk x ω (r (ψ (φ m))) (i (ψ (φ m)))).curve (s (φ m)))
  have e2 := hm1 ((trk x ω (r (ψ (φ m))) (i (ψ (φ m)))).curve (t (φ m)))
  have e3 := hfar (φ m)
  have e4 := dist_triangle4 ((trk x ω (r (ψ (φ m))) (i (ψ (φ m)))).curve (s (φ m)))
    (loc x ω (r (ψ (φ m))) (u (φ m))) (loc x ω (r (ψ (φ m))) (v (φ m)))
    ((trk x ω (r (ψ (φ m))) (i (ψ (φ m)))).curve (t (φ m)))
  have e5 := dist_triangle_right (loc x ω (r (ψ (φ m))) (u (φ m))) (loc x ω (r (ψ (φ m))) (v (φ m))) p
  rw [dist_comm] at e1
  linarith

/-- The statement `U10_10_nonconstant` at one sample point along the CHOSEN sizes `r`: for every
`m` the trunks of band at most `K` finally do not rest for a time `1/(m+1)` in a set of diameter
`δ m`. The bad events of every size have small probability; `r` is chosen so that they stop. -/
def MovesAlong (x : SpatialData Ω) (ω : Ω) (r : ℕ → ℕ) (K : ℕ) : Prop :=
  ∃ δ : ℕ → ℝ, (∀ m, 0 < δ m) ∧ ∀ m : ℕ, ∀ᶠ k in atTop, ∀ i, (trk x ω (r k) i).band ≤ K →
    ¬ ∃ a b : ℝ, 0 ≤ a ∧ a + 1/((m:ℝ)+1) ≤ b ∧ b ≤ (trk x ω (r k) i).lifetime ∧
      ∀ u ∈ Icc a b, ∀ v ∈ Icc a b, ST1.rho ((trk x ω (r k) i).curve u) ((trk x ω (r k) i).curve v) ≤ δ m

theorem MovesAlong.comp {x : SpatialData Ω} {ω : Ω} {r : ℕ → ℕ} {K : ℕ} (h : MovesAlong x ω r K)
    {φ : ℕ → ℕ} (hφ : StrictMono φ) : MovesAlong x ω (r ∘ φ) K := by
  obtain ⟨δ, hδ, h⟩ := h
  exact ⟨δ, hδ, fun m => hφ.tendsto_atTop.eventually (h m)⟩

/-- Limits of the trunks along further subsequences are not constant (P1434Repair). -/
theorem MovesAlong.nonconstant {x : SpatialData Ω} {ω : Ω} {r : ℕ → ℕ} {K : ℕ} (h : MovesAlong x ω r K)
    (i : (k : ℕ) → Fin (sphereTrunks (x.finite (r k) ω)).length) (hi : ∀ k, (trk x ω (r k) (i k)).band ≤ K)
    {t : S19.Trunk} (ht : S19.TrunkConverges (fun k => trk x ω (r k) (i k)) t) : t.Nonconstant := by
  obtain ⟨δ, hδ, h⟩ := h
  exact P1434.nonconstant_of_good _ t hδ (fun m => (h m).mono fun k hk => hk (i k) (hi k)) ht

/-- Every vertex sequence has cheap companions which do not converge to its limit place. -/
theorem escape {x : SpatialData Ω} {D : ST2.DGMetric} {c : ℝ≥0} {ω : Ω} (hc : 0 < c)
    (hd : IsDist (refd x D ω)) (hf : FlagFine x ω) (hl : LowerAll x D c ω)
    (hpad : AllPadded x ω)
    {r : ℕ → ℕ} (hr : StrictMono r) {K : ℕ} (hmove : MovesAlong x ω r K) (hm : CostModulus x ω r K) {ρ ε : ℝ} (hρ : 0 < ρ)
    (hε : 0 < ε) (hlife : ∀ k i, (trk x ω (r k) i).band ≤ K → ρ ≤ (trk x ω (r k) i).lifetime)
    (u : (k : ℕ) → S19.FiniteDart (x.index (r k)))
    (hu : ∀ k, ∃ i, (trk x ω (r k) i).band ≤ K ∧ ∃ t ∈ Icc 0 (trk x ω (r k) i).lifetime,
      cost x ω (r k) (u k) (rep (samp x ω (r k)) ((trk x ω (r k) i).curve t)) ≤ ε)
    (z : ST1.Sphere) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ y, y ≠ z ∧ ∃ w : (k : ℕ) → S19.FiniteDart (x.index (r (φ k))),
      Tendsto (fun k => loc x ω (r (φ k)) (w k)) atTop (𝓝 y) ∧
      ∀ k, S19.primalDistance (samp x ω (r (φ k))) (u (φ k)) (w k) ≤ 2 * ε * b (x.index (r (φ k))) := by
  choose i hi t ht hut using hu
  have hmod := space_modulus hc hd hf hl hr hm i hi
  obtain ⟨φ, hφ, g, l, hlim, hg⟩ := ascoli (fun k => (trk x ω (r k) (i k)).curve)
    (fun k => (trk x ω (r k) (i k)).lifetime) (fun k => trk_lifetime x ω (r k) (i k))
    (fun k => (hpad (r k) (i k)).1) (fun k => (hpad (r k) (i k)).2) hmod
  have hl0 : ρ ≤ l := ge_of_tendsto' hlim fun k => hlife (φ k) (i (φ k)) (hi (φ k))
  have hnc : (⟨g, l, 0⟩ : S19.Trunk).Nonconstant :=
    (hmove.comp hφ).nonconstant (fun k => i (φ k)) (fun k => hi (φ k))
      ⟨hlim, fun R _ e he => (hg e he).mono fun k hk a _ => hk a⟩
  -- a limit time
  obtain ⟨τ, _, ψ, hψ, hτ⟩ := (isCompact_Icc (a := (0:ℝ)) (b := 1)).tendsto_subseq
    (x := fun k => t (φ k)) (fun k => ⟨(ht (φ k)).1, (ht (φ k)).2.trans (trk_lifetime x ω _ _).2⟩)
  have hτ' : Tendsto (fun k => t (φ (ψ k))) atTop (𝓝 τ) := hτ
  have hlψ : Tendsto (fun k => (trk x ω (r (φ (ψ k))) (i (φ (ψ k)))).lifetime) atTop (𝓝 l) :=
    hlim.comp hψ.tendsto_atTop
  have hτl : τ ∈ Icc 0 l := ⟨ge_of_tendsto' hτ' fun k => (ht _).1,
    le_of_tendsto_of_tendsto' hτ' hlψ fun k => (ht _).2⟩
  obtain ⟨δ, hδ, hcost⟩ := hm ε hε
  -- a second time near the first one, at which the limit curve is elsewhere
  have hσ : ∃ σ ∈ Icc 0 l, |σ - τ| < δ ∧ g σ ≠ z := by
    by_contra hno
    push Not at hno
    have hl' : 0 < l := hρ.trans_le hl0
    let a := max 0 (τ - min (δ/2) (l/2)); let e := min l (τ + min (δ/2) (l/2))
    have hm0 : 0 < min (δ/2) (l/2) := lt_min (by linarith) (by linarith)
    have hm1 : min (δ/2) (l/2) ≤ δ/2 := min_le_left _ _
    have hm2 : min (δ/2) (l/2) ≤ l/2 := min_le_right _ _
    have hae : a < e := by
      refine max_lt (lt_min hl' (by linarith [hτl.1])) (lt_min (by linarith [hτl.2]) (by linarith))
    obtain ⟨p, hp, q, hq, hpq⟩ := hnc a e (le_max_left _ _) hae (min_le_left _ _)
    have hall : ∀ σ ∈ Icc a e, g σ = z := by
      intro σ hσ
      have h1 := (le_max_right (0:ℝ) _).trans hσ.1
      have h2 := hσ.2.trans (min_le_right l _)
      refine hno σ ⟨(le_max_left _ _).trans hσ.1, hσ.2.trans (min_le_left _ _)⟩ ?_
      rw [abs_lt]; constructor <;> linarith
    exact hpq ((hall p hp).trans (hall q hq).symm)
  obtain ⟨σ, hσl, hσδ, hσz⟩ := hσ
  let L : ℕ → ℝ := fun k => (trk x ω (r (φ (ψ k))) (i (φ (ψ k)))).lifetime
  let σ' : ℕ → ℝ := fun k => min σ (L k)
  have hσ' : Tendsto σ' atTop (𝓝 σ) := by
    have := (tendsto_const_nhds (x := σ)).min hlψ
    rwa [min_eq_left hσl.2] at this
  have hclose : ∀ᶠ k in atTop, |t (φ (ψ k)) - σ' k| ≤ δ := by
    have h1 : Tendsto (fun k => |t (φ (ψ k)) - σ' k|) atTop (𝓝 |τ - σ|) := (hτ'.sub hσ').abs
    exact h1.eventually_le_const (by rwa [abs_sub_comm])
  have hsub : StrictMono fun k => φ (ψ k) := hφ.comp hψ
  obtain ⟨N, hN⟩ := eventually_atTop.mp (hclose.and (hsub.tendsto_atTop.eventually hcost))
  let w : (k : ℕ) → S19.FiniteDart (x.index (r (φ (ψ k)))) := fun k =>
    rep (samp x ω (r (φ (ψ k)))) ((trk x ω (r (φ (ψ k))) (i (φ (ψ k)))).curve (σ' k))
  have hw : Tendsto (fun k => loc x ω (r (φ (ψ k))) (w k)) atTop (𝓝 (g σ)) := by
    rw [Metric.tendsto_nhds]
    intro e he
    have h1 := (hr.comp hsub).tendsto_atTop.eventually (hf.rep_near (ε := e/3) (by linarith))
    have h2 := hψ.tendsto_atTop.eventually (hg (e/3) (by linarith))
    have h3 := (Metric.tendsto_nhds.mp ((g.continuous.tendsto σ).comp hσ')) (e/3) (by linarith)
    filter_upwards [h1, h2, h3] with k h1 h2 h3
    have e1 := h1 ((trk x ω (r (φ (ψ k))) (i (φ (ψ k)))).curve (σ' k))
    have e2 := h2 (σ' k)
    have e3 : dist (g (σ' k)) (g σ) < e/3 := h3
    have e4 := dist_triangle4 (loc x ω (r (φ (ψ k))) (w k))
      ((trk x ω (r (φ (ψ k))) (i (φ (ψ k)))).curve (σ' k)) (g (σ' k)) (g σ)
    have e1' : dist (loc x ω (r (φ (ψ k))) (w k))
      ((trk x ω (r (φ (ψ k))) (i (φ (ψ k)))).curve (σ' k)) < e/3 := e1
    have e2' : dist ((trk x ω (r (φ (ψ k))) (i (φ (ψ k)))).curve (σ' k)) (g (σ' k)) < e/3 := e2
    linarith
  refine ⟨fun k => φ (ψ (k+N)), fun a b h => hsub (by omega), g σ, hσz, fun k => w (k+N),
    hw.comp (tendsto_add_atTop_nat N), fun k => ?_⟩
  obtain ⟨h1, h2⟩ := hN (k+N) (Nat.le_add_left _ _)
  have hσk : σ' (k+N) ∈ Icc 0 (L (k+N)) :=
    ⟨le_min hσl.1 (trk_lifetime x ω _ _).1, min_le_right _ _⟩
  have c1 := hut (φ (ψ (k+N)))
  have c2 := h2 _ (hi _) _ (ht _) _ hσk h1
  have hb := b_pos (x.index (r (φ (ψ (k+N)))))
  have c1' := (div_le_iff₀ hb).mp c1
  have c2' := (div_le_iff₀ hb).mp c2
  have c3 := primal_triangle (samp x ω (r (φ (ψ (k+N))))) (u (φ (ψ (k+N))))
    (rep (samp x ω (r (φ (ψ (k+N)))))
      ((trk x ω (r (φ (ψ (k+N)))) (i (φ (ψ (k+N))))).curve (t (φ (ψ (k+N)))))) (w (k+N))
  refine c3.trans ((add_le_add c1' c2').trans_eq ?_)
  ring

end CriticalFK.P526
