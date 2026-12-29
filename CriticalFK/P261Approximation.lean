import CriticalFK.F06Definitions
import Mathlib.Analysis.Convex.PartitionOfUnity
import Mathlib.Topology.Connected.LocallyPathConnected
import Mathlib.Topology.MetricSpace.Thickening
import Mathlib.Tactic.Linarith

/-! # Deterministic topology for U5.16b and E5.3 (pp. 80 and 81)

`Z` is the common compact space, `q : Z → S` the limiting quotient, `s : Z → X` a finite quotient.
-/

noncomputable section
open Set Filter Topology
namespace CriticalFK.P261

/-- A map `q` which varies by less than `η` on the fibres of a quotient `s` is uniformly close
to a continuous function of `s`. The accuracy does not depend on the source spaces. -/
theorem approx_factor {S : Type*} [MetricSpace S] [CompactSpace S] (e : S ≃ₜ F06.Sphere)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ η > 0, ∀ (Z X : Type) [TopologicalSpace Z] [CompactSpace Z] [TopologicalSpace X]
      [CompactSpace X] [T2Space X] (s : C(Z, X)) (q : C(Z, S)), Function.Surjective s →
      (∀ u v, s u = s v → dist (q u) (q v) < η) →
      ∃ G : X → S, Continuous G ∧ ∀ u, dist (G (s u)) (q u) < ε := by
  have uc' : UniformContinuous e.symm := CompactSpace.uniformContinuous_of_continuous e.symm.continuous
  have uc : UniformContinuous e := CompactSpace.uniformContinuous_of_continuous e.continuous
  obtain ⟨a, ha, hsymm⟩ := Metric.uniformContinuous_iff.1 uc' ε hε
  let δ := min (a / 2) (1 / 2)
  have hδ : 0 < δ := by dsimp [δ]; positivity
  have hδa : δ ≤ a / 2 := min_le_left _ _
  have hδ1 : δ ≤ 1 / 2 := min_le_right _ _
  obtain ⟨η, hη, he⟩ := Metric.uniformContinuous_iff.1 uc δ hδ
  refine ⟨η, hη, ?_⟩
  intro Z X _ _ _ _ _ s q hs hmesh
  let E := EuclideanSpace ℝ (Fin 3)
  let f : Z → E := fun u => (e (q u) : E)
  have hf : Continuous f := continuous_subtype_val.comp (e.continuous.comp q.continuous)
  let t : X → Set E := fun x => ⋂ u ∈ {u | s u = x}, Metric.ball (f u) δ
  have ht : ∀ x, Convex ℝ (t x) := fun x => convex_iInter₂ fun u _ => convex_ball _ _
  have hloc : ∀ x, ∃ c : E, ∀ᶠ y in 𝓝 x, c ∈ t y := by
    intro x
    obtain ⟨u₀, hu₀⟩ := hs x
    refine ⟨f u₀, ?_⟩
    have hC : IsClosed (s '' {u | δ ≤ dist (f u₀) (f u)}) :=
      ((isClosed_le continuous_const (continuous_const.dist hf)).isCompact.image s.continuous).isClosed
    have hx : x ∈ (s '' {u | δ ≤ dist (f u₀) (f u)})ᶜ := by
      rintro ⟨u, hu, hux⟩
      exact (not_lt.2 hu) (he (hmesh u₀ u (hu₀.trans hux.symm)))
    filter_upwards [hC.isOpen_compl.mem_nhds hx] with y hy
    refine mem_iInter₂.2 fun u hu => ?_
    by_contra hn
    exact hy ⟨u, not_lt.1 (show ¬ dist (f u₀) (f u) < δ from hn), hu⟩
  obtain ⟨g, hg⟩ := exists_continuous_forall_mem_convex_of_local_const ht hloc
  have hnear : ∀ u, ‖g (s u) - f u‖ < δ := fun u => by
    rw [← dist_eq_norm]
    exact mem_iInter₂.1 (hg (s u)) u rfl
  have hfn : ∀ u, ‖f u‖ = 1 := fun u => mem_sphere_zero_iff_norm.1 (e (q u)).2
  have hnorm : ∀ u, |‖g (s u)‖ - 1| < δ := fun u => by
    have := abs_norm_sub_norm_le (g (s u)) (f u)
    rw [hfn] at this
    exact this.trans_lt (hnear u)
  have hpos : ∀ x, 0 < ‖g x‖ := fun x => by
    obtain ⟨u, rfl⟩ := hs x
    have := (abs_lt.1 (hnorm u)).1
    linarith
  let r : X → F06.Sphere := fun x => ⟨(‖g x‖)⁻¹ • g x, by
    rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (hpos x).ne']⟩
  have hr : Continuous r := by
    refine Continuous.subtype_mk ?_ _
    exact (g.continuous.norm.inv₀ fun x => (hpos x).ne').smul g.continuous
  refine ⟨fun x => e.symm (r x), e.symm.continuous.comp hr, fun u => ?_⟩
  have hrg : ‖(r (s u) : E) - g (s u)‖ < δ := by
    have h1 : (r (s u) : E) - g (s u) = ((‖g (s u)‖)⁻¹ - 1) • g (s u) := by
      rw [sub_smul, one_smul]
    have h2 : ((‖g (s u)‖)⁻¹ - 1) * ‖g (s u)‖ = 1 - ‖g (s u)‖ := by
      rw [sub_mul, inv_mul_cancel₀ (hpos _).ne', one_mul]
    calc ‖(r (s u) : E) - g (s u)‖ = |((‖g (s u)‖)⁻¹ - 1) * ‖g (s u)‖| := by
          rw [h1, norm_smul, Real.norm_eq_abs, abs_mul, abs_norm]
      _ = |‖g (s u)‖ - 1| := by rw [h2, abs_sub_comm]
      _ < δ := hnorm u
  have hd : dist (r (s u)) (e (q u)) < a := by
    change dist (r (s u) : E) (f u) < a
    have := dist_triangle (r (s u) : E) (g (s u)) (f u)
    rw [dist_eq_norm (r (s u) : E) (g (s u)), dist_eq_norm (g (s u)) (f u)] at this
    linarith [hnear u]
  simpa using hsymm hd

/-- Eventual existence at every fixed accuracy gives one sequence of maps. -/
theorem diagonal_choice {X : ℕ → Type*} {S : Type*} [Nonempty S]
    (P : ∀ n, ℝ → (X n → S) → Prop)
    (hmono : ∀ n a b G, a ≤ b → P n a G → P n b G)
    (h : ∀ ε > 0, ∀ᶠ n in atTop, ∃ G, P n ε G) (C : ∀ n, (X n → S) → Prop)
    (hC : ∀ n ε G, P n ε G → C n G) (hconst : ∀ n (z : S), C n (fun _ => z)) :
    ∃ G : ∀ n, X n → S, (∀ n, C n (G n)) ∧ ∀ ε > 0, ∀ᶠ n in atTop, P n ε (G n) := by
  classical
  have h' : ∀ k : ℕ, ∃ N : ℕ, ∀ n ≥ N, ∃ G, P n (1 / ((k : ℝ) + 1)) G :=
    fun k => eventually_atTop.1 (h _ (by positivity))
  choose N hN using h'
  let k (n : ℕ) := Nat.findGreatest (fun j => N j ≤ n) n
  have hk : ∀ n, N 0 ≤ n → N (k n) ≤ n :=
    fun n hn => Nat.findGreatest_spec (P := fun j => N j ≤ n) (Nat.zero_le n) hn
  have key : ∀ n, ∃ G : X n → S, C n G ∧ (N 0 ≤ n → P n (1 / ((k n : ℝ) + 1)) G) := by
    intro n
    by_cases hn : N 0 ≤ n
    · obtain ⟨G, hG⟩ := hN (k n) n (hk n hn)
      exact ⟨G, hC _ _ _ hG, fun _ => hG⟩
    · exact ⟨_, hconst n (Classical.arbitrary S), fun h => (hn h).elim⟩
  choose G hG hGP using key
  refine ⟨G, hG, fun ε hε => ?_⟩
  obtain ⟨j, hj⟩ := exists_nat_one_div_lt hε
  filter_upwards [eventually_ge_atTop (N 0), eventually_ge_atTop (N j), eventually_ge_atTop j]
    with n h0 h1 h2
  have hjk : j ≤ k n := Nat.le_findGreatest h2 h1
  refine hmono n _ _ _ ?_ (hGP n h0)
  refine le_trans ?_ hj.le
  apply one_div_le_one_div_of_le (by positivity)
  exact_mod_cast Nat.add_le_add_right hjk 1

/-- Points close to a connected fibre of `q` join inside the preimage of a small ball. -/
theorem fibre_joining {Z S : Type*} [TopologicalSpace Z] [CompactSpace Z]
    [LocallyPathConnectedSpace Z] [MetricSpace S] (q : C(Z, S)) (z : S)
    (hz : IsConnected (q ⁻¹' {z})) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, ∀ u v, dist (q u) z < δ → dist (q v) z < δ →
      ∃ p : Path u v, ∀ t, dist (q (p t)) z < ε := by
  obtain ⟨u₀, hu₀⟩ := hz.nonempty
  let W : Set Z := q ⁻¹' Metric.ball z ε
  have hW : IsOpen W := Metric.isOpen_ball.preimage q.continuous
  have hKW : q ⁻¹' {z} ⊆ W := fun u hu => by
    have hu' : q u = z := hu
    simpa [W, hu'] using hε
  let W₀ := connectedComponentIn W u₀
  have hW₀ : IsOpen W₀ := hW.connectedComponentIn
  have hK₀ : q ⁻¹' {z} ⊆ W₀ := hz.isPreconnected.subset_connectedComponentIn hu₀ hKW
  have hpc : IsPathConnected W₀ :=
    hW₀.isConnected_iff_isPathConnected.1 (isConnected_connectedComponentIn_iff.2 (hKW hu₀))
  have hC : IsClosed (q '' W₀ᶜ) := (hW₀.isClosed_compl.isCompact.image q.continuous).isClosed
  have hzC : z ∈ (q '' W₀ᶜ)ᶜ := by
    rintro ⟨u, hu, huz⟩
    exact hu (hK₀ huz)
  obtain ⟨δ, hδ, hsub⟩ := Metric.isOpen_iff.1 hC.isOpen_compl z hzC
  have hin : ∀ u, dist (q u) z < δ → u ∈ W₀ := fun u hu => by
    by_contra hn
    exact hsub (show q u ∈ Metric.ball z δ from hu) ⟨u, hn, rfl⟩
  refine ⟨δ, hδ, fun u v hu hv => ?_⟩
  obtain ⟨p, hp⟩ := hpc.joinedIn u (hin u hu) v (hin v hv)
  exact ⟨p, fun t => connectedComponentIn_subset W u₀ (hp t)⟩

end CriticalFK.P261
