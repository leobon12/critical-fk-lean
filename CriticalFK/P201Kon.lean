import CriticalFK.P201Branches
import CriticalFK.P201Pock

/-! P201: **almost surely only finitely many final cells have a large image in the disc.** -/
set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology Metric TopologicalSpace IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N5_3Fin (shore)
open scoped ENNReal Classical
namespace CriticalFK.P201
open CriticalFK.P25 hiding Typed
open CriticalFK.P25.Tr (rs)

variable {T : Tr} {τ : Nd → Ty} {B α C : ℝ}

theorem ex_tail {ω : Om} {ν : Nd} : ∀ {l : Nd}, ω ∈ T.ex (l ++ ν) → ω ∈ T.ex ν
  | [], h => h
  | _ :: _, h => ex_tail h.1

theorem Big.up {r : ℝ} {ω : Om} {l ν : Nd} (hB : Big T Xs τ r ω (l ++ ν)) : Big T Xs τ r ω ν := by
  obtain ⟨l', h⟩ := hB
  rw [← List.append_assoc] at h
  exact ⟨l' ++ l, h⟩

theorem Big.ex {r : ℝ} {ω : Om} {ν : Nd} (hB : Big T Xs τ r ω ν) : ω ∈ T.ex ν := by
  obtain ⟨l', h, -⟩ := hB
  exact ex_tail h.2

/-- **Late nodes with a constant value have no large cells below.** -/
theorem no_big (hE : Est α C) (hT : Typed T Xs τ 0) (h : T.Ok B)
    (hN : ∀ ν, ∀ᵐ c ∂(T.S ν).law, NI H ((T.S ν).reg c)) {ρ : ℝ} (hρ : 0 < ρ) :
    ∀ᵐ ω ∂T.P, ∃ n, ∀ ν : Nd, n ≤ ν.length → (τ ν).k = .P → ¬ Xs.Leaf (τ ν) → ¬ Big T Xs τ ρ ω ν := by
  let K : ℕ → Set Nd := fun n => {ν | (¬ Xs.Leaf (τ ν) ∧ n ≤ ν.length) ∧ (τ ν).k = .P ∧
    ∀ l κ : Nd, l ≠ [] → ν = l ++ κ → n ≤ κ.length → (τ κ).k ≠ .P}
  have hb : ∀ n, T.P {ω | ∃ ν ∈ K n, ω ∈ T.ex ν ∧ Big T Xs τ ρ ω ν} ≤
      ENNReal.ofReal (9 * Kc α C / (ρ / 2) ^ 2) * ∫⁻ ω, mu0 (Un T Xs τ n ω) ∂T.P := fun n =>
    anti_int hT h (E := fun ν => {ω | ω ∈ T.ex ν ∧ Big T Xs τ ρ ω ν}) (fun ν hν => hν.1)
      (fun ν hν l hl hlν => hlν.2.2 l ν hl rfl hν.1.2 hν.2.1)
      fun ν hν => big_le hE hT h hN hν.2.1 hν.1.1 hρ
  have hlim := ENNReal.Tendsto.const_mul (lim_Un hT h)
    (a := ENNReal.ofReal (9 * Kc α C / (ρ / 2) ^ 2)) (Or.inr ENNReal.ofReal_ne_top)
  rw [mul_zero] at hlim
  rw [ae_iff]
  refine le_antisymm (ge_of_tendsto' hlim fun n => (measure_mono fun ω hω => ?_).trans (hb n)) zero_le
  have hω : ¬ ∃ n, ∀ ν : Nd, n ≤ ν.length → (τ ν).k = .P → ¬ Xs.Leaf (τ ν) → ¬ Big T Xs τ ρ ω ν := hω
  push Not at hω
  obtain ⟨ν, h1, h2, h3, h4⟩ := hω n
  have key : ∀ (m : ℕ) (ν : Nd), ν.length = m → n ≤ ν.length → (τ ν).k = .P → ¬ Xs.Leaf (τ ν) →
      Big T Xs τ ρ ω ν → ∃ ν ∈ K n, ω ∈ T.ex ν ∧ Big T Xs τ ρ ω ν := by
    intro m
    induction m using Nat.strong_induction_on with
    | _ m ih =>
      intro ν hm h1 h2 h3 h4
      by_cases hK : ν ∈ K n
      · exact ⟨ν, hK, h4.ex, h4⟩
      · have : ∃ l κ : Nd, l ≠ [] ∧ ν = l ++ κ ∧ n ≤ κ.length ∧ (τ κ).k = .P := by
          by_contra hcon
          push Not at hcon
          exact hK ⟨⟨h3, h1⟩, h2, fun l κ g1 g2 g3 => hcon l κ g1 g2 g3⟩
        obtain ⟨l, κ, g1, rfl, g3, g4⟩ := this
        refine ih κ.length ?_ κ rfl g3 g4 (fun hl => h3 ?_) h4.up
        · rw [← hm, List.length_append]
          have := List.length_pos_iff.2 g1
          omega
        · rw [hT.leaf_app hl l]; exact hl
  exact key _ ν rfl h1 h2 h3 h4

/-- **Along the nodes with an old ray some generation has only small children on the side of the ray.** -/
theorem small_gen (hE : Est α C) (hT : Typed T Xs τ 0) (h : T.Ok B) {ν : Nd} {σ : Side} (hk : sk (τ ν).k = some σ)
    {r : ℝ} (hr : 0 < r) : ∀ᵐ ω ∂T.P, Geo T Xs τ ω → ∃ k, ∀ ι : Nd, ι.length = k → PL σ ι → ∀ i : Ix, i.1 = σ →
      ¬ Big T Xs τ r ω (i :: (ι ++ ν)) := by
  have hr8 : 0 < r / 8 := by linarith
  have hnl : ∀ {ι : Nd}, PL σ ι → ¬ Xs.Leaf (τ (ι ++ ν)) := fun hι => sk_nonleaf (sk_app hT hk hι)
  -- the line stays near to the ray in infinitely many generations
  have h1 : ∀ᵐ ω ∂T.P, ∀ N, ∃ k, N ≤ k ∧ ∀ ι : Nd, ι.length = k → PL σ ι → ω ∈ T.ex (ι ++ ν) →
      ¬ FarE T σ (r / 8) ω (ι ++ ν) := by
    refine ae_all_iff.2 fun N => ?_
    have hb : ∀ k, T.P {ω | ∃ κ ∈ {κ : Nd | ∃ ι : Nd, κ = ι ++ ν ∧ ι.length = k ∧ PL σ ι},
        ω ∈ T.ex κ ∧ FarE T σ (r / 8) ω κ} ≤
        ENNReal.ofReal (Kf α C / (r / 8 / 2) ^ 2) * ∫⁻ ω, mu0 (Un T Xs τ k ω) ∂T.P := fun k => by
      refine anti_int hT h (E := fun κ => {ω | ω ∈ T.ex κ ∧ FarE T σ (r / 8) ω κ}) ?_ ?_ ?_
      · rintro _ ⟨ι, rfl, g1, g2⟩
        exact ⟨hnl g2, by rw [List.length_append]; omega⟩
      · rintro _ ⟨ι, rfl, g1, g2⟩ l hl ⟨ι', e, g3, -⟩
        have := congrArg List.length e
        simp only [List.length_append] at this
        have := List.length_pos_iff.2 hl
        omega
      · rintro _ ⟨ι, rfl, g1, g2⟩
        have hs := node_side hT (hnl g2) (sk_app hT hk g2)
        exact far_le hE h (wt_w σ) hs.1 σ hr8
    have hlim := ENNReal.Tendsto.const_mul (lim_Un hT h)
      (a := ENNReal.ofReal (Kf α C / (r / 8 / 2) ^ 2)) (Or.inr ENNReal.ofReal_ne_top)
    rw [mul_zero] at hlim
    rw [ae_iff]
    refine le_antisymm (ge_of_tendsto (hlim.comp (tendsto_add_atTop_nat N)) (Eventually.of_forall fun k =>
      (measure_mono fun ω hω => ?_).trans (hb (k + N)))) zero_le
    have hω : ¬ ∃ k, N ≤ k ∧ ∀ ι : Nd, ι.length = k → PL σ ι → ω ∈ T.ex (ι ++ ν) →
      ¬ FarE T σ (r / 8) ω (ι ++ ν) := hω
    push Not at hω
    obtain ⟨ι, g1, g2, g3, g4⟩ := hω (k + N) (by omega)
    exact ⟨ι ++ ν, ⟨ι, rfl, g1, g2⟩, g3, g4⟩
  -- the arcs shrink
  have hP := pure_sub hT h hk
  have hw := wt_w σ
  have hl2 : -2 < w1 σ := by cases σ <;> norm_num [w1]
  have hr2 : -2 < w2 σ := by cases σ <;> norm_num [w2]
  have h2 := hP.arcs (sub_ok h ν) hl2 hr2 (w_touch σ)
  rw [← map_sb h ν] at h2
  have h3 := ae_of_ae_map (meas_sb ν).aemeasurable h2
  filter_upwards [h1, h3] with ω g1 g2 hGeo
  have hG := h.gd ν ω
  have hcont : ContinuousOn (fun x => cayley (T.ch ν ω (fl σ x))) (shore .left) :=
    (MoT.S26TR7.continuousOn_cayley.comp hG.cont fun _ hx => maps_cl hG hx).comp (fl_cont σ).continuousOn
      fun x hx => fl_closed σ (N5_3Fin.shore_subset hx)
  obtain ⟨n₀, hn⟩ := g2 _ hcont (r / 8) hr8
  obtain ⟨k, hk1, hk2⟩ := g1 n₀
  refine ⟨k, fun ι hι hp i hi hB => ?_⟩
  obtain ⟨hex, z, hz, z', hz', hzz⟩ := Big.tail h hB
  have hs := node_side hT (hnl hp) (sk_app hT hk hp)
  have hm : Miss (T.S (ι ++ ν)) σ.opp (ω (ι ++ ν)) := (hGeo _ (hnl hp)).2 _ (sk_ms (sk_app hT hk hp))
  have hray : ∀ u u' : ℝ, 0 < σ.sign * u → 0 < σ.sign * u' →
      dist (Gb (T.ch (ι ++ ν) ω) u) (Gb (T.ch (ι ++ ν) ω) u') ≤ r / 8 := by
    have e : ∀ u : ℝ, Gb (T.ch (ι ++ ν) ω) u =
        cayley (T.ch ν ω (fl σ (clf (sub T ν) σ ι (sb ν ω) (realPt (-σ.sign * u))))) := fun u => by
      show cayley (T.ch (ι ++ ν) ω (realPt u)) = _
      rw [sub_ch T ν ω ι]
      show _ = cayley (T.ch ν ω (fl σ (fl σ ((sub T ν).ch ι (sb ν ω) (fl σ (realPt (-σ.sign * u)))))))
      rw [fl_fl, fl_real, ← mul_assoc, sg_sq, one_mul]; rfl
    intro u u' hu hu'
    rw [e, e]
    exact (hn ι (by omega) hp ((sub_ex T ν ω ι).1 hex.1).2 (-σ.sign * u) (-σ.sign * u')
      (by linarith) (by linarith)).le
  have hfin := pocket_small h hs.2.1 hs.2.2 hm hi hex hr8.le hr8.le (hk2 ι hι hp hex.1) hray z hz z' hz'
  linarith

/-- **Finitely many large final cells.** -/
theorem fin_large (hT : Typed T Xs τ 0) (h : T.Ok B)
    (hN : ∀ ν, ∀ᵐ c ∂(T.S ν).law, NI H ((T.S ν).reg c)) : ∀ᵐ ω ∂T.P, ∀ r : ℝ, 0 < r →
      {ν : Nd | T.bd (Typed.Nf Xs τ 0) ω ν ∧ ∃ z ∈ V (T.ch ν ω), ∃ z' ∈ V (T.ch ν ω), r ≤ ‖F0 z - F0 z'‖}.Finite := by
  obtain ⟨α, C, hE⟩ := exists_est
  have hpos : ∀ n : ℕ, 0 < 1 / ((n : ℝ) + 1) := fun n => by positivity
  have h1 : ∀ᵐ ω ∂T.P, ∀ m : ℕ, ∃ n, ∀ ν : Nd, n ≤ ν.length → (τ ν).k = .P → ¬ Xs.Leaf (τ ν) →
      ¬ Big T Xs τ (1 / ((m : ℝ) + 1)) ω ν := ae_all_iff.2 fun m => no_big hE hT h hN (hpos m)
  have h2 : ∀ᵐ ω ∂T.P, ∀ (m : ℕ) (ν : Nd) (σ : Side), sk (τ ν).k = some σ → Geo T Xs τ ω → ∃ k, ∀ ι : Nd,
      ι.length = k → PL σ ι → ∀ i : Ix, i.1 = σ → ¬ Big T Xs τ (1 / ((m : ℝ) + 1)) ω (i :: (ι ++ ν)) := by
    refine ae_all_iff.2 fun m => ae_all_iff.2 fun ν => ?_
    have : ∀ σ : Side, ∀ᵐ ω ∂T.P, sk (τ ν).k = some σ → Geo T Xs τ ω → ∃ k, ∀ ι : Nd,
        ι.length = k → PL σ ι → ∀ i : Ix, i.1 = σ → ¬ Big T Xs τ (1 / ((m : ℝ) + 1)) ω (i :: (ι ++ ν)) := fun σ => by
      by_cases hk : sk (τ ν).k = some σ
      · exact (small_gen hE hT h hk (hpos m)).mono fun ω h _ => h
      · exact ae_of_all _ fun ω h => absurd h hk
    filter_upwards [this .left, this .right] with ω g1 g2 σ
    cases σ
    · exact g1
    · exact g2
  filter_upwards [h1, h2, ae_geo hT h] with ω g1 g2 g3 r hr
  obtain ⟨m, hm⟩ := exists_nat_one_div_lt hr
  set ρ := 1 / ((m : ℝ) + 1) with hρ
  let S : Nd → Set Nd := fun ν => {κ | (∃ l : Nd, κ = l ++ ν) ∧ T.bd (Typed.Nf Xs τ 0) ω κ ∧
    ∃ z ∈ V (T.ch κ ω), ∃ z' ∈ V (T.ch κ ω), ρ ≤ ‖F0 z - F0 z'‖}
  have hSB : ∀ {ν κ}, κ ∈ S ν → Big T Xs τ ρ ω ν := by
    rintro ν _ ⟨⟨l, rfl⟩, hb, h5⟩
    exact ⟨l, hb, h5⟩
  suffices hS : (S []).Finite by
    refine hS.subset ?_
    rintro κ ⟨hb, z, hz, z', hz', h5⟩
    exact ⟨⟨κ, by simp⟩, hb, z, hz, z', hz', hm.le.trans h5⟩
  by_contra hinf
  -- a node with infinitely many large cells is not final and has a child of this kind
  have hleaf : ∀ {ν}, (S ν).Infinite → ¬ Xs.Leaf (τ ν) := by
    intro ν hi hl
    refine hi ((finite_singleton ν).subset ?_)
    rintro _ ⟨⟨l, rfl⟩, hb, -⟩
    by_cases hl0 : l = []
    · subst hl0; rfl
    · exact absurd (tl_mem hl0 hb.1.1) (Typed.mem_nf.2 hl)
  have hnext : ∀ ν : {ν // (S ν).Infinite}, ∃ i : Ix, (S (i :: ν.1)).Infinite := by
    rintro ⟨ν, hi⟩
    by_contra hcon
    push Not at hcon
    have hl := hleaf hi
    refine hi (((fin_kids hT h hl (g3 ν hl).1.good (hpos m)).biUnion fun i _ => hcon i).subset ?_)
    rintro κ ⟨⟨l, rfl⟩, hb, h5⟩
    rcases List.eq_nil_or_concat l with rfl | ⟨l, i, rfl⟩
    · exact absurd (Typed.mem_nf.1 hb.1.2) hl
    rw [show l.concat i ++ ν = l ++ i :: ν by simp] at hb h5 ⊢
    have h6 : l ++ i :: ν ∈ S (i :: ν) := ⟨⟨l, rfl⟩, hb, h5⟩
    exact mem_biUnion (show i ∈ {i | Big T Xs τ (1 / ((m : ℝ) + 1)) ω (i :: ν)} from hSB h6) h6
  choose nx hnx using hnext
  let pa : ℕ → {ν // (S ν).Infinite} := fun n => Nat.rec ⟨[], hinf⟩ (fun _ ν => ⟨nx ν :: ν.1, hnx ν⟩) n
  have pa1 : ∀ n, (pa (n + 1)).1 = nx (pa n) :: (pa n).1 := fun n => rfl
  have palen : ∀ n, (pa n).1.length = n := by
    intro n
    induction n with
    | zero => rfl
    | succ n ih => rw [pa1, List.length_cons, ih]
  have hbig : ∀ n, Big T Xs τ ρ ω (pa n).1 := fun n => by
    obtain ⟨κ, hκ⟩ := (pa n).2.nonempty
    exact hSB hκ
  obtain ⟨n₀, hn⟩ := g1 m
  have hnP : ∀ n, n₀ ≤ n → (τ (pa n).1).k ≠ .P := fun n hn' hP =>
    hn _ (by rw [palen]; exact hn') hP (hleaf (pa n).2) (hbig n)
  obtain ⟨σ, hσ⟩ : ∃ σ, sk (τ (pa n₀).1).k = some σ := by
    rcases e : sk (τ (pa n₀).1).k with _ | σ
    · exact absurd (sk_P.1 e) (hnP n₀ le_rfl)
    · exact ⟨σ, rfl⟩
  have hpure : ∀ k, ∃ ι : Nd, (pa (n₀ + k)).1 = ι ++ (pa n₀).1 ∧ ι.length = k ∧ PL σ ι := by
    intro k
    induction k with
    | zero => exact ⟨[], rfl, rfl, fun _ hj => by simp at hj⟩
    | succ k ih =>
      obtain ⟨ι, e1, e2, e3⟩ := ih
      refine ⟨nx (pa (n₀ + k)) :: ι, ?_, by rw [List.length_cons, e2], ?_⟩
      · show (pa (n₀ + k + 1)).1 = _
        rw [pa1, e1]; rfl
      · have h7 : sk (τ (pa (n₀ + k)).1).k = some σ := by rw [e1]; exact sk_app hT hσ e3
        have h8 := sk_back hT h7 (i := nx (pa (n₀ + k)))
          (by rw [← pa1]; exact hnP (n₀ + k + 1) (by omega))
        intro j hj
        rcases List.mem_cons.1 hj with rfl | hj
        · exact h8
        · exact e3 j hj
  obtain ⟨k, hk⟩ := g2 m (pa n₀).1 σ hσ g3
  obtain ⟨ι, e1, e2, e3⟩ := hpure (k + 1)
  rcases ι with _ | ⟨i, ι⟩
  · simp at e2
  refine hk ι (by simpa using e2) e3.tail.2 i e3.tail.1 ?_
  have h9 := hbig (n₀ + (k + 1))
  rw [e1] at h9
  exact h9

end CriticalFK.P201
