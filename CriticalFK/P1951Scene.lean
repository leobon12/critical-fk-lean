import CriticalFK.P1951Core
import CriticalFK.P1877Plan
import CriticalFK.P376Geometry

/-! P1951: the scene of one recipe around two given cores (`Scales` lists the small numbers), and `P1877.Gap1`. -/
noncomputable section
open Set Filter Topology
open scoped Classical
namespace CriticalFK.P1951
open P1877

theorem thickening_connected {K : Set ℂ} (hK : IsConnected K) {δ : ℝ} (hδ : 0 < δ) : IsConnected (Metric.thickening δ K) := by
  obtain ⟨x, hx⟩ := hK.nonempty
  refine ⟨⟨x, Metric.self_subset_thickening hδ K hx⟩, isPreconnected_of_forall x fun y hy => ?_⟩
  obtain ⟨z, hz, hd⟩ := Metric.mem_thickening_iff.1 hy
  exact ⟨K ∪ Metric.ball z δ, union_subset (Metric.self_subset_thickening hδ K) (Metric.ball_subset_thickening hz δ), Or.inl hx,
    Or.inr hd, hK.isPreconnected.union z hz (Metric.mem_ball_self hδ) (convex_ball z δ).isPreconnected⟩

theorem mem_cth {K : Set ℂ} (hK : IsCompact K) {δ : ℝ} (hδ : 0 ≤ δ) {w : ℂ} : w ∈ Metric.cthickening δ K ↔ ∃ z ∈ K, dist w z ≤ δ := by
  rw [hK.cthickening_eq_biUnion_closedBall hδ]; simp

/-- The chamber with both closed tip balls. -/
def chamber (r : Room) : Set ℂ := closure r.V ∪ ⋃ j, Metric.closedBall (r.tip j) r.Q

theorem chamber_compact {r : Room} (hr : r.Good) : IsCompact (chamber r) :=
  hr.compact.union (isCompact_iUnion fun _ => isCompact_closedBall _ _)

theorem chamber_sub {r : Room} (hr : r.Good) : chamber r ⊆ r.Bd := union_subset hr.sub (iUnion_subset hr.tips)

/-- The small numbers: κ (the hole), ρ (gates), σ (tubes). -/
structure Scales (r : Room) (x : Fin 2 → ℂ) (d r₁ μ : ℝ) (K : Fin 2 → Set ℂ) (κ ρ σ : ℝ) : Prop where
  κ_pos : 0 < κ
  κ_le : κ ≤ 1/8
  σ_pos : 0 < σ
  σ_ρ : σ ≤ ρ
  ρ_μ : ρ ≤ μ
  σ_μ : 3 * σ ≤ μ
  σ_κ : σ < κ
  σ_d : σ ≤ d
  σ_r : r₁ + σ < 2
  band : Metric.cthickening (2 * μ) (chamber r) ⊆ r.Bd
  cores : ∀ v ∈ K 0, ∀ w ∈ K 1, 3 * ρ ≤ dist v w
  off : ∀ j, Disjoint (Metric.cthickening (4 * σ) (K j)) (closure r.V)
  other : ∀ i j, i ≠ j → Disjoint (Metric.cthickening (4 * σ) (K j)) (Metric.closedBall (r.tip i) r.Q)
  low : ∀ j, ∀ w ∈ Metric.cthickening (4 * σ) (K j), 1 + κ < ‖w‖
  high : ∀ j, ∀ w ∈ Metric.cthickening (4 * σ) (K j), r₁ ≤ ‖w‖ → dist w (x j) ≤ 3 * d

/-- The candidates: a net of the part of each core near its tip ball. -/
structure Net (r : Room) (K : Fin 2 → Set ℂ) (ρ σ : ℝ) (q : Gates) : Prop where
  ρ_eq : q.ρ = ρ
  h_eq : q.h = 4 * σ
  δ_eq : q.δ = σ / 4
  core : ∀ i, q.at' i ∈ K (q.side i)
  near : ∀ i, q.at' i ∈ Metric.cthickening (3 * σ) (chamber r)
  net : ∀ j, ∀ w ∈ K j, w ∈ Metric.cthickening (3 * σ) (Metric.closedBall (r.tip j) r.Q) → ∃ i, q.side i = j ∧ dist w (q.at' i) ≤ σ

theorem exists_net {r : Room} {K : Fin 2 → Set ℂ} (hK : ∀ j, IsCompact (K j)) (ρ : ℝ) {σ : ℝ} (hσ : 0 < σ) :
    ∃ q : Gates, Net r K ρ σ q := by
  have (j : Fin 2) := ((hK j).inter_right (Metric.isClosed_cthickening (δ := 3 * σ)
    (E := Metric.closedBall (r.tip j) r.Q))).finite_cover_balls hσ
  choose F hF hfin hcov using this
  let G : Set (ℂ × Fin 2) := ⋃ j, (fun w => (w, j)) '' F j
  have hG : G.Finite := finite_iUnion fun j => (hfin j).image _
  obtain ⟨n, f, -, hf⟩ := hG.fin_param
  have hm (i : Fin n) : (f i).1 ∈ F (f i).2 := by
    have : f i ∈ G := hf ▸ mem_range_self i
    obtain ⟨j, w, hw, he⟩ := mem_iUnion.1 this
    rw [← he]; exact hw
  refine ⟨⟨n, fun i => (f i).1, fun i => (f i).2, ρ, 4 * σ, σ / 4⟩, rfl, rfl, rfl, fun i => (hF _ (hm i)).1, fun i => ?_,
    fun j w hw hw' => ?_⟩
  · exact Metric.cthickening_subset_of_subset _ (subset_union_of_subset_right (subset_iUnion (fun j =>
      Metric.closedBall (r.tip j) r.Q) (f i).2) _) (hF _ (hm i)).2
  · obtain ⟨z, hz, hd⟩ := mem_iUnion₂.1 (hcov j ⟨hw, hw'⟩)
    have : (z, j) ∈ range f := hf ▸ mem_iUnion.2 ⟨j, z, hz, rfl⟩
    obtain ⟨i, hi⟩ := this
    exact ⟨i, by simp only [hi], by simp only [hi]; exact (Metric.mem_ball.1 hd).le⟩

theorem scene {r : Room} {x t : Fin 2 → ℂ} {d δ₀ r₁ ε μ κ ρ σ : ℝ} {K : Fin 2 → Set ℂ} (hr : r.Good)
    (hC : Cores r x t d δ₀ r₁ K) (hε : 2 - ε < r₁) (h74 : 7/4 < r₁)
    (s : Scales r x d r₁ μ K κ ρ σ) {q : Gates} (hq : Net r K ρ σ q) (I : Finset (Fin q.n)) (b T : ℝ) :
    ∃ a : Scene, a.Good r x t d δ₀ ε q I b T := by
  have hσ := s.σ_pos
  have hρ : 0 < ρ := hσ.trans_le s.σ_ρ
  let C := chamber r
  let S₀ : Set ℂ := Metric.thickening σ C ∩ ⋂ j, (Metric.cthickening (2 * σ) (K j))ᶜ
  let S₁ : Set ℂ := ⋃ i ∈ I, Metric.ball (q.at' i) ρ
  let S : Set ℂ := S₀ ∪ S₁
  let O : Set ℂ := {w | ‖w‖ < 1 + κ} ∪ {w | r₁ < ‖w‖}
  let Z : Set ℂ := (O ∪ S)ᶜ
  let U (j : Fin 2) : Set ℂ := Metric.thickening σ (K j)
  let M (j : Fin 2) : Set ℂ := Metric.cthickening (3 * σ) (K j)
  have oO : IsOpen O := (isOpen_lt continuous_norm continuous_const).union (isOpen_lt continuous_const continuous_norm)
  have oS : IsOpen S := (Metric.isOpen_thickening.inter (isOpen_iInter_of_finite fun j =>
    Metric.isClosed_cthickening.isOpen_compl)).union (isOpen_biUnion fun _ _ => Metric.isOpen_ball)
  have oU (j) : IsOpen (U j) := Metric.isOpen_thickening
  have near (i) {w : ℂ} (hw : dist w (q.at' i) ≤ μ) : w ∈ r.Bd := by
    obtain ⟨z, hz, h⟩ := (mem_cth (chamber_compact hr) (by linarith)).1 (hq.near i)
    refine s.band (Metric.mem_cthickening_of_dist_le w z _ _ hz ?_)
    linarith [dist_triangle w (q.at' i) z, s.σ_μ]
  have cS₁ : closure S₁ ⊆ ⋃ i ∈ I, Metric.closedBall (q.at' i) ρ :=
    closure_minimal (iUnion₂_mono fun _ _ => Metric.ball_subset_closedBall)
      (I.finite_toSet.isClosed_biUnion fun _ _ => Metric.isClosed_closedBall)
  have band : closure S ⊆ r.Bd := by
    change closure (S₀ ∪ S₁) ⊆ _
    rw [closure_union]
    refine union_subset ?_ fun w hw => ?_
    · refine (closure_mono inter_subset_left).trans ((Metric.closure_thickening_subset_cthickening _ _).trans
        ((Metric.cthickening_mono ?_ _).trans s.band))
      linarith [s.σ_μ]
    · obtain ⟨i, -, h⟩ := mem_iUnion₂.1 (cS₁ hw)
      exact near i ((Metric.mem_closedBall.1 h).trans s.ρ_μ)
  have OBd {w : ℂ} (hw : w ∈ O) : w ∉ r.Bd := by
    intro h
    have h1 := ring_of_Bd hr h
    rcases hw with hw | hw
    · have : ‖w‖ < 1 + κ := hw
      linarith [s.κ_le]
    · have : r₁ < ‖w‖ := hw
      linarith
  have Zring {w : ℂ} (hw : w ∈ Z) : 1 + κ ≤ ‖w‖ ∧ ‖w‖ ≤ r₁ := by
    have h1 : w ∉ O := fun h => hw (Or.inl h)
    exact ⟨not_lt.1 fun h => h1 (Or.inl h), not_lt.1 fun h => h1 (Or.inr h)⟩
  have cZ : IsCompact Z := (isCompact_closedBall (0:ℂ) r₁).of_isClosed_subset (oO.union oS).isClosed_compl
    fun w hw => mem_closedBall_zero_iff.2 (Zring hw).2
  have cclS : IsCompact (closure S) := by
    obtain ⟨z, R, -, h1, -⟩ := hr.inside
    exact (isCompact_closedBall z R).of_isClosed_subset isClosed_closure
      (band.trans (h1.trans Metric.ball_subset_closedBall))
  obtain ⟨φ, φs, φc, φt, φ1, W, -, hW, hφ⟩ := P376.exists_plateau_neighborhood cclS hr.open_Bd band
  obtain ⟨ψ, ψs, ψc, ψt, ψ1, W', -, hW', hψ⟩ := P376.exists_plateau_neighborhood (K := Metric.cthickening (σ / 4) Z)
    (U := Metric.thickening (σ / 2) Z) cZ.cthickening Metric.isOpen_thickening
    (Metric.cthickening_subset_thickening' (by linarith) (by linarith) Z)
  obtain ⟨χ, χU, χs, χ1⟩ := (isOpen_iUnion oU).exists_contDiff_support_eq (n := (⊤ : ℕ∞))
  let H : ℝ := max T 0 + |b|
  have hH : 0 ≤ H := add_nonneg (le_max_right _ _) (abs_nonneg _)
  let g : ℂ → ℝ := fun w => b * φ w + H * ψ w
  have φO {w : ℂ} (hw : w ∈ O) : φ w = 0 := image_eq_zero_of_notMem_tsupport fun h => OBd hw (φt h)
  have φS {w : ℂ} (hw : w ∈ S) : φ w = 1 := hφ w (hW (subset_closure hw))
  -- deep inside S the function g is b
  have deepS {w : ℂ} (h : Metric.ball w (σ / 2) ⊆ S) : g w = b := by
    have h1 : ψ w = 0 := image_eq_zero_of_notMem_tsupport fun h' => by
      obtain ⟨z, hz, hd⟩ := Metric.mem_thickening_iff.1 (ψt h')
      exact hz (Or.inr (h (by rw [Metric.mem_ball, dist_comm]; exact hd)))
    simp only [g, h1, φS (h (Metric.mem_ball_self (by linarith)))]; ring
  have ψring {w : ℂ} (hw : w ∈ tsupport ψ) : 1 < ‖w‖ ∧ ‖w‖ < r₁ + σ / 2 := by
    obtain ⟨z, hz, hd⟩ := Metric.mem_thickening_iff.1 (ψt hw)
    have h1 := Zring hz
    have h2 := abs_le.1 (abs_norm_sub_norm_le w z)
    rw [dist_eq_norm] at hd
    constructor <;> linarith [s.σ_κ]
  have clU (j) : closure (U j) ⊆ Metric.cthickening σ (K j) := Metric.closure_thickening_subset_cthickening _ _
  have clU4 (j) : closure (U j) ⊆ Metric.cthickening (4 * σ) (K j) := (clU j).trans (Metric.cthickening_mono (by linarith) _)
  have Kd {i j : Fin 2} (hij : i ≠ j) {v w : ℂ} (hv : v ∈ K i) (hw : w ∈ K j) : 3 * ρ ≤ dist v w := by
    fin_cases i <;> fin_cases j
    · exact absurd rfl hij
    · exact s.cores v hv w hw
    · rw [dist_comm]; exact s.cores w hw v hv
    · exact absurd rfl hij
  have cU : closure (⋃ j, U j) ⊆ {w | 1 < ‖w‖ ∧ ‖w‖ < 2} := by
    rw [closure_iUnion_of_finite]
    refine iUnion_subset fun j w hw => ⟨by linarith [s.low j w (clU4 j hw), s.κ_pos], ?_⟩
    obtain ⟨z, hz, hd⟩ := (mem_cth (hC.compact j) hσ.le).1 (clU j hw)
    have h2 := (abs_le.1 (abs_norm_sub_norm_le w z)).2
    rw [dist_eq_norm] at hd
    linarith [hC.high j z hz, s.σ_r]
  have gs : tsupport g ⊆ tsupport φ ∪ tsupport ψ := by
    refine closure_minimal (fun z hz => ?_) ((isClosed_tsupport φ).union (isClosed_tsupport ψ))
    by_contra hn
    have h1 : φ z = 0 := image_eq_zero_of_notMem_tsupport fun h => hn (Or.inl h)
    have h2 : ψ z = 0 := image_eq_zero_of_notMem_tsupport fun h => hn (Or.inr h)
    exact hz (by simp [g, h1, h2])
  have gs' : tsupport g ⊆ {w | 1 < ‖w‖ ∧ ‖w‖ < 2} := fun w hw => by
    rcases gs hw with h | h
    · have := ring_of_Bd hr (φt h)
      exact ⟨by linarith, by linarith⟩
    · have := ψring h
      exact ⟨this.1, by linarith [s.σ_r]⟩
  have big {A : Set ℂ} (hA : A ⊆ {w : ℂ | 1 < ‖w‖ ∧ ‖w‖ < 2}) (hA' : IsClosed A) : IsCompact A :=
    (isCompact_closedBall (0:ℂ) 2).of_isClosed_subset hA' fun w hw => mem_closedBall_zero_iff.2 (hA hw).2.le
  have ts : tsupport χ ⊆ {w | 1 < ‖w‖ ∧ ‖w‖ < 2} := by rw [tsupport, χU]; exact cU
  have χ0 (w) : 0 ≤ χ w := (χ1 (mem_range_self w)).1
  -- points of the chamber away from the cores are deep inside S
  have deepC {w : ℂ} (hw : w ∈ C) (h : ∀ j, w ∉ M j) {v : ℂ} (hv : dist v w < σ) : v ∈ S := by
    refine Or.inl ⟨Metric.mem_thickening_iff.2 ⟨w, hw, hv⟩, mem_iInter.2 fun j h' => h j ?_⟩
    obtain ⟨z, hz, hd⟩ := (mem_cth (hC.compact j) (by linarith)).1 h'
    exact Metric.mem_cthickening_of_dist_le w z _ _ hz (by linarith [dist_triangle_left w z v])
  have MM (j) : M j ⊆ Metric.cthickening (4 * σ) (K j) := Metric.cthickening_mono (by linarith) _
  refine ⟨⟨g, χ, U, O, S, M⟩, ?_⟩
  constructor
  case smooth_g => exact (contDiff_const.mul φs).add (contDiff_const.mul ψs)
  case smooth_χ => exact χs
  case compact_g => exact big gs' (isClosed_tsupport g)
  case compact_χ => exact big ts (isClosed_tsupport χ)
  case supp_g => exact gs'
  case supp_χ => exact ts
  case plateau =>
    refine ⟨Metric.thickening (σ / 2) (closure r.V), Metric.isOpen_thickening, Metric.self_subset_thickening (by linarith) _,
      fun w hw => ?_⟩
    obtain ⟨z, hz, hd⟩ := Metric.mem_thickening_iff.1 hw
    have hz' (j) : z ∉ M j := fun h => Set.disjoint_left.1 (s.off j) (MM j h) hz
    refine ⟨deepS fun v hv => deepC (Or.inl hz) hz' ?_, ?_⟩
    · linarith [dist_triangle v w z, Metric.mem_ball.1 hv]
    · by_contra h
      have : w ∈ ⋃ j, U j := χU ▸ h
      obtain ⟨j, hj⟩ := mem_iUnion.1 this
      obtain ⟨u, hu, hd'⟩ := Metric.mem_thickening_iff.1 hj
      exact hz' j (Metric.mem_cthickening_of_dist_le z u _ _ hu (by linarith [dist_triangle_left z u w]))
  case nonneg => exact χ0
  case positive =>
    intro w
    rw [← mem_iUnion, ← χU, Function.mem_support]
    exact (χ0 w).lt_iff_ne'
  case tube => exact fun j => ⟨oU j, thickening_connected (hC.conn j) hσ⟩
  case far =>
    intro v hv w hw
    obtain ⟨v', hv', h1⟩ := (mem_cth (hC.compact 0) hσ.le).1 (clU 0 hv)
    obtain ⟨w', hw', h2⟩ := (mem_cth (hC.compact 1) hσ.le).1 (clU 1 hw)
    rw [hq.δ_eq]
    linarith [s.cores v' hv' w' hw', dist_triangle4 v' v w w', dist_comm v v', s.σ_ρ]
  case open_O => exact oO
  case open_S => exact oS
  case disjoint => exact Set.disjoint_left.2 fun w hw hw' => OBd hw (band (subset_closure hw'))
  case outside =>
    intro w hw
    exact Or.inr (show r₁ < ‖w‖ by linarith [s.σ_r])
  case inside =>
    intro w hw
    exact Or.inl (show ‖w‖ < 1 + κ by linarith [s.κ_pos])
  case band => exact band
  case g_O =>
    intro w hw
    simp only [g, φO hw]
    linarith [mul_nonneg hH (ψ1 w).1]
  case g_S =>
    intro w hw
    simp only [g, φS hw]
    linarith [mul_nonneg hH (ψ1 w).1]
  case wall =>
    intro w _ hO hS v hv
    rw [hq.δ_eq] at hv
    have h1 : ψ v = 1 := hψ v (hW' (Metric.mem_cthickening_of_dist_le v w _ _ (fun h => h.elim hO hS) hv))
    have h2 : -|b| ≤ b * φ v := by
      have := φ1 v
      nlinarith [neg_abs_le b, abs_nonneg b]
    simp only [g, h1, H]
    linarith [le_max_left T 0]
  case cap_out =>
    rintro j w ⟨h1, h2⟩
    have h3 : closure O ⊆ {w | ‖w‖ ≤ 1 + κ} ∪ {w | r₁ ≤ ‖w‖} := closure_minimal
      (union_subset_union (fun v (h : ‖v‖ < 1 + κ) => h.le) fun v (h : r₁ < ‖v‖) => h.le)
      ((isClosed_le continuous_norm continuous_const).union (isClosed_le continuous_const continuous_norm))
    rcases h3 h2 with h | h
    · exact absurd (s.low j w (clU4 j h1)) (not_lt.2 h)
    · exact s.high j w (clU4 j h1) h
  case cap_in =>
    refine ⟨r₁ + σ / 2, by linarith, by linarith [s.σ_r], fun w hw => ?_, fun j w hw hn => subset_closure ?_⟩
    · have h1 : φ w = 0 := φO (Or.inr (show r₁ < ‖w‖ by linarith))
      have h2 : ψ w = 0 := image_eq_zero_of_notMem_tsupport fun h => absurd (ψring h).2 (not_lt.2 hw)
      simp [g, h1, h2]
    · have h0 : 0 < ‖w‖ := by linarith
      have hd : dist w ((r₁ / ‖w‖ : ℝ) • w) = σ / 2 := by
        have h3 : w - (r₁ / ‖w‖ : ℝ) • w = (1 - r₁ / ‖w‖ : ℝ) • w := by rw [sub_smul, one_smul]
        have h4 : r₁ / ‖w‖ ≤ 1 := (div_le_one h0).2 (by linarith)
        rw [dist_eq_norm, h3, norm_smul, Real.norm_of_nonneg (by linarith)]
        field_simp; linarith
      refine Metric.mem_thickening_iff.2 ⟨_, hC.arc j _ ?_ ?_, by rw [hd]; linarith⟩
      · rw [norm_smul, Real.norm_of_nonneg (div_nonneg (by linarith) h0.le)]; field_simp
      · linarith [dist_triangle_left ((r₁ / ‖w‖ : ℝ) • w) (x j) w, s.σ_d]
  case gate_out =>
    rintro j w ⟨h1, h2⟩
    obtain ⟨z, hz, hd⟩ := (mem_cth (hC.compact j) hσ.le).1 (clU j h1)
    have h3 : w ∈ closure (S₀ ∪ S₁) := h2
    rw [closure_union] at h3
    rcases h3 with h3 | h3
    · exfalso
      obtain ⟨v, hv, hv'⟩ := Metric.mem_closure_iff.1 h3 σ hσ
      exact mem_iInter.1 hv.2 j (Metric.mem_cthickening_of_dist_le v z _ _ hz (by linarith [dist_triangle_left v z w]))
    · obtain ⟨i, hi, h⟩ := mem_iUnion₂.1 (cS₁ h3)
      refine ⟨i, hi, ?_, by rw [hq.ρ_eq]; exact h⟩
      by_contra hij
      have := Kd hij (hq.core i) hz
      linarith [dist_triangle_left (q.at' i) z w, Metric.mem_closedBall.1 h, s.σ_ρ]
  case gate_tube => exact fun i => subset_closure (Metric.self_subset_thickening hσ _ (hq.core i))
  case gate_free =>
    intro i hi w hw
    rw [hq.ρ_eq] at hw
    refine (deepS fun v hv => Or.inr (mem_iUnion₂.2 ⟨i, hi, ?_⟩)).le
    exact Metric.mem_ball.2 (by linarith [dist_triangle v w (q.at' i), Metric.mem_ball.1 hv, Metric.mem_ball.1 hw, s.σ_ρ])
  case closed_M => exact fun j => Metric.isClosed_cthickening
  case room_M => exact fun j => (s.off j).mono_left (MM j)
  case free =>
    intro j w hw hM
    have hw' := Metric.ball_subset_closedBall hw
    refine (deepS fun v hv => deepC (Or.inr (mem_iUnion.2 ⟨j, hw'⟩)) (fun i => ?_) (by linarith [Metric.mem_ball.1 hv])).le
    by_cases hij : i = j
    · exact hij ▸ hM
    · exact fun h => Set.disjoint_left.1 (s.other j i (Ne.symm hij)) (MM i h) hw'
  case deep => exact fun j => (Metric.ball_subset_closedBall.trans (hC.deep j)).trans (Metric.self_subset_cthickening _)
  case rim =>
    rintro j w ⟨⟨h1, -⟩, h2⟩
    obtain ⟨z, hz, hd⟩ := (mem_cth (hC.compact j) (by linarith)).1 h1
    obtain ⟨i, hi, h⟩ := hq.net j z hz (Metric.mem_cthickening_of_dist_le z w _ _ (Metric.ball_subset_closedBall h2)
      (by rw [dist_comm]; exact hd))
    exact ⟨i, hi, by rw [hq.h_eq]; linarith [dist_triangle w z (q.at' i)]⟩

/-- **The functions of one recipe** (`P1877.Gap1`). -/
theorem Gap1_of : CriticalFK.P1877.Gap1 := by
  intro r x P d hr hx hP hd hd1 hxx
  obtain ⟨δ₀, hδ₀, H⟩ := exists_cores hr hx hP hd hd1 hxx
  obtain ⟨μ, hμ, hband⟩ := (chamber_compact hr).exists_cthickening_subset_open hr.open_Bd (chamber_sub hr)
  refine ⟨fun j => P j 1, δ₀, μ / 2, hδ₀, by linarith, hP.stop, fun ε hε => ?_⟩
  obtain ⟨r₁, K, h1, h2, h3, hC⟩ := H ε hε
  obtain ⟨ρ₀, hρ₀, hK⟩ : ∃ ρ₀ : ℝ, 0 < ρ₀ ∧ ∀ v ∈ K 0, ∀ w ∈ K 1, ρ₀ ≤ dist v w := by
    obtain ⟨ρ₀, h, hd'⟩ := (hC.compact 0).exists_cthickening_subset_open (hC.compact 1).isClosed.isOpen_compl
      (Set.disjoint_left.1 hC.disjoint)
    refine ⟨ρ₀, h, fun v hv w hw => (not_lt.1 fun hlt => ?_)⟩
    exact hd' (Metric.mem_cthickening_of_dist_le w v _ _ hv (by rw [dist_comm]; exact hlt.le)) hw
  let ρ := min ε (min (μ / 2) (ρ₀ / 3))
  have hρ : 0 < ρ := lt_min hε (lt_min (by linarith) (by linarith))
  have hρ1 : ρ ≤ μ / 2 := (min_le_right _ _).trans (min_le_left _ _)
  have hρ2 : ρ ≤ ρ₀ / 3 := (min_le_right _ _).trans (min_le_right _ _)
  refine ⟨ρ, hρ, min_le_left _ _, fun h₀ hh₀ => ?_⟩
  -- the hole
  have hole (j : Fin 2) : ∃ a < (-1:ℝ), ∀ w ∈ K j, -‖w‖ ≤ a :=
    bound_lt (hC.compact j) (by fun_prop) fun w hw => by linarith [hC.low j w hw]
  choose a ha hKa using hole
  obtain ⟨κ, hκ, hκ'⟩ : ∃ κ, 0 < κ ∧ κ < min (1/8) (min (-a 0 - 1) (-a 1 - 1)) :=
    exists_between (lt_min (by norm_num) (lt_min (by linarith [ha 0]) (by linarith [ha 1])))
  simp only [lt_min_iff] at hκ'
  have hκa (j : Fin 2) : 1 + κ < -a j :=
    Fin.forall_fin_two (p := fun j => 1 + κ < -a j) |>.2 ⟨by linarith [hκ'.2.1], by linarith [hκ'.2.2]⟩ j
  -- the open set around the core
  let G (j : Fin 2) : Set ℂ := ((closure r.V)ᶜ ∩ ⋂ i, ⋂ _ : i ≠ j, (Metric.closedBall (r.tip i) r.Q)ᶜ) ∩
    ({w | 1 + κ < ‖w‖} ∩ ({w | ‖w‖ < r₁} ∪ Metric.ball (x j) (3 * d)))
  have oG (j) : IsOpen (G j) := (isClosed_closure.isOpen_compl.inter (isOpen_iInter_of_finite fun i =>
    isOpen_iInter_of_finite fun _ => Metric.isClosed_closedBall.isOpen_compl)).inter
    ((isOpen_lt continuous_const continuous_norm).inter ((isOpen_lt continuous_norm continuous_const).union Metric.isOpen_ball))
  have KG (j) : K j ⊆ G j := fun w hw => by
    refine ⟨⟨hC.off j w hw, mem_iInter₂.2 fun i hij => hC.other i j hij w hw⟩,
      show 1 + κ < ‖w‖ by linarith [hκa j, hKa j w hw], ?_⟩
    rcases (hC.high j w hw).lt_or_eq with h | h
    · exact Or.inl h
    · exact Or.inr (Metric.mem_ball.2 (by linarith [hC.top j w hw h]))
  have this (j : Fin 2) := (hC.compact j).exists_cthickening_subset_open (oG j) (KG j)
  choose η hη hηG using this
  obtain ⟨σ, hσ, hσ'⟩ : ∃ σ, 0 < σ ∧ σ < min (min (η 0 / 4) (η 1 / 4)) (min (min ρ (μ / 6)) (min (min κ d) (min (2 - r₁) (h₀ / 4)))) := by
    refine exists_between ?_
    simp only [lt_min_iff]
    exact ⟨⟨by linarith [hη 0], by linarith [hη 1]⟩, ⟨hρ, by linarith⟩, ⟨hκ, hd⟩, by linarith, by linarith⟩
  simp only [lt_min_iff] at hσ'
  obtain ⟨⟨s1, s2⟩, ⟨s3, s4⟩, ⟨s5, s6⟩, s7, s8⟩ := hσ'
  have hG (j) : Metric.cthickening (4 * σ) (K j) ⊆ G j := by
    refine (Metric.cthickening_mono ?_ _).trans (hηG j)
    exact Fin.forall_fin_two (p := fun j => 4 * σ ≤ η j) |>.2 ⟨by linarith, by linarith⟩ j
  have s : Scales r x d r₁ (μ / 2) K κ ρ σ :=
    { κ_pos := hκ
      κ_le := hκ'.1.le
      σ_pos := hσ
      σ_ρ := s3.le
      ρ_μ := hρ1
      σ_μ := by linarith
      σ_κ := s5
      σ_d := s6.le
      σ_r := by linarith
      band := by rw [mul_div_cancel₀ μ two_ne_zero]; exact hband
      cores := fun v hv w hw => by linarith [hK v hv w hw]
      off := fun j => Set.disjoint_left.2 fun w hw => (hG j hw).1.1
      other := fun i j hij => Set.disjoint_left.2 fun w hw => mem_iInter₂.1 (hG j hw).1.2 i hij
      low := fun j w hw => (hG j hw).2.1
      high := fun j w hw h => by
        rcases (hG j hw).2.2 with h' | h'
        · exact absurd h (not_le.2 h')
        · exact (Metric.mem_ball.1 h').le }
  obtain ⟨q, hq⟩ := exists_net (r := r) hC.compact ρ hσ
  refine ⟨q, hq.ρ_eq, ⟨by rw [hq.h_eq]; linarith, by rw [hq.h_eq]; linarith, by rw [hq.δ_eq]; linarith, fun i => ?_⟩,
    fun I b T => scene hr hC h1 h2 s hq I b T⟩
  have near {w : ℂ} (hw : dist w (q.at' i) ≤ μ / 2) : w ∈ r.Bd := by
    obtain ⟨z, hz, h⟩ := (mem_cth (chamber_compact hr) (by linarith)).1 (hq.near i)
    exact hband (Metric.mem_cthickening_of_dist_le w z _ _ hz (by linarith [dist_triangle w (q.at' i) z]))
  exact ⟨fun w hw => near (by rw [hq.ρ_eq] at hw; exact (Metric.mem_closedBall.1 hw).trans hρ1),
    fun w hw => near (Metric.mem_ball.1 hw).le⟩

end CriticalFK.P1951

#print axioms CriticalFK.P1951.Gap1_of
