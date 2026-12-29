import CriticalFK.P104Lip
import QuantumZipper.Proofs.Complex.KernelTheorem

/-! P104: conformal charts of an increasing sequence of domains converge, and so do the inverse charts. -/
noncomputable section
open Set Filter Topology Metric
open scoped ComplexOrder
namespace CriticalFK.P104

/-- Subdomains which fill the domain converge to it as kernels. -/
theorem kernel_of_fill {Un : ℕ → Set ℂ} {U : Set ℂ} {w : ℂ} (hU : IsOpen U) (hUc : IsConnected U) (hUb : U ≠ univ) (hw : w ∈ U)
    (hne : ∀ n, (Un n).Nonempty) (hsub : ∀ n, Un n ⊆ U) (hfill : ∀ p ∈ U, ∃ V ∈ 𝓝 p, ∀ᶠ n in atTop, V ⊆ Un n) :
    QuantumZipper.CA.Kernel.KernelConvergesTo Un U w := by
  refine ⟨Or.inr ⟨hU, hUc, hUb, hw, hfill⟩, fun v hv => ?_⟩
  have hvU : v ∉ U := fun h => by rw [hU.frontier_eq] at hv; exact hv.2 h
  have hfr : ∀ n, (frontier (Un n)).Nonempty := fun n =>
    nonempty_frontier_iff.2 ⟨hne n, fun h => hUb (univ_subset_iff.1 (h ▸ hsub n))⟩
  choose u hu hd using fun n => isClosed_frontier.exists_infDist_eq_dist (hfr n) v
  refine ⟨u, hu, ?_⟩
  rw [Metric.tendsto_nhds]
  intro δ hδ
  obtain ⟨p, hpU, hp⟩ := Metric.mem_closure_iff.1 (frontier_subset_closure hv) δ hδ
  obtain ⟨V, hV, hev⟩ := hfill p hpU
  filter_upwards [hev] with n hn
  have hpn : p ∈ Un n := hn (mem_of_mem_nhds hV)
  obtain ⟨x, hx, hxf⟩ : ∃ x ∈ segment ℝ v p, x ∈ frontier (Un n) := by
    by_contra hno
    push Not at hno
    have hint : ∀ x ∈ segment ℝ v p, x ∈ closure (Un n) → x ∈ interior (Un n) := fun x hx hc => by
      by_contra hi; exact hno x hx ⟨hc, hi⟩
    obtain ⟨x, -, hx1, hx2⟩ := (convex_segment v p).isPreconnected (interior (Un n)) (closure (Un n))ᶜ isOpen_interior
      isClosed_closure.isOpen_compl
      (fun x hx => (em (x ∈ closure (Un n))).imp (hint x hx) id)
      ⟨p, right_mem_segment ℝ v p, hint p (right_mem_segment ℝ v p) (subset_closure hpn)⟩
      ⟨v, left_mem_segment ℝ v p, fun h => hvU (hsub n (interior_subset (hint v (left_mem_segment ℝ v p) h)))⟩
    exact hx2 (interior_subset_closure hx1)
  rw [dist_comm, ← hd n]
  have h1 : dist v x ≤ dist v p := by
    have := (convex_closedBall v (dist v p)).segment_subset (mem_closedBall_self dist_nonneg) (mem_closedBall'.2 le_rfl) hx
    exact mem_closedBall'.1 this
  exact (infDist_le_dist_of_mem hxf).trans_lt (h1.trans_lt hp)

/-- A normalized conformal chart of `U` with its inverse. -/
structure NChart (f g : ℂ → ℂ) (U : Set ℂ) (w : ℂ) : Prop where
  diff : DifferentiableOn ℂ f (ball 0 1)
  bij : BijOn f (ball 0 1) U
  zero : f 0 = w
  pos : 0 < deriv f 0
  left : ∀ z ∈ ball (0 : ℂ) 1, g (f z) = z
  gdiff : DifferentiableOn ℂ g U

variable {fn gn : ℕ → ℂ → ℂ} {f g : ℂ → ℂ} {Un : ℕ → Set ℂ} {U : Set ℂ} {w : ℂ}

theorem NChart.right (H : NChart f g U w) {p : ℂ} (hp : p ∈ U) : g p ∈ ball (0 : ℂ) 1 ∧ f (g p) = p := by
  obtain ⟨z, hz, rfl⟩ := H.bij.surjOn hp
  rw [H.left z hz]; exact ⟨hz, rfl⟩

theorem NChart.open (H : NChart f g U w) : IsOpen U :=
  H.bij.image_eq ▸ QuantumZipper.CA.isOpen_image_of_injOn isOpen_ball H.diff H.bij.injOn isOpen_ball Subset.rfl

theorem NChart.conn (H : NChart f g U w) : IsConnected U :=
  H.bij.image_eq ▸ ((convex_ball (0 : ℂ) 1).isConnected ⟨0, by simp⟩).image f H.diff.continuousOn

/-- **The charts converge.** -/
theorem chart_tendsto (H : NChart f g U w) (Hn : ∀ n, NChart (fn n) (gn n) (Un n) w) (hUb : U ⊆ ball 0 1)
    (hsub : ∀ n, Un n ⊆ U) (hfill : ∀ p ∈ U, ∃ V ∈ 𝓝 p, ∀ᶠ n in atTop, V ⊆ Un n) :
    TendstoLocallyUniformlyOn fn f atTop (ball 0 1) := by
  have hz : (0 : ℂ) ∈ ball (0 : ℂ) 1 := by simp
  refine QuantumZipper.CA.Kernel.caratheodory_kernel_theorem (fun n => (Hn n).diff) (fun n => (Hn n).bij.injOn)
    (fun n => (Hn n).bij.image_eq) (fun n => (Hn n).zero) (fun n => (Hn n).pos) H.diff H.bij.injOn H.bij.image_eq H.zero H.pos
    (kernel_of_fill H.open H.conn (fun h => ?_) (H.zero ▸ H.bij.mapsTo hz) (fun n => ⟨w, (Hn n).zero ▸ (Hn n).bij.mapsTo hz⟩) hsub hfill)
  have : (1 : ℂ) ∈ ball (0 : ℂ) 1 := hUb (h ▸ mem_univ _)
  simp at this

/-- **The inverse charts converge.** -/
theorem inverse_tendsto (H : NChart f g U w) (Hn : ∀ n, NChart (fn n) (gn n) (Un n) w)
    (hfill : ∀ p ∈ U, ∃ V ∈ 𝓝 p, ∀ᶠ n in atTop, V ⊆ Un n) (hc : TendstoLocallyUniformlyOn fn f atTop (ball 0 1))
    {p : ℂ} (hp : p ∈ U) : Tendsto (fun n => gn n p) atTop (𝓝 (g p)) := by
  obtain ⟨hz, e⟩ := H.right hp
  obtain ⟨V, hV, hev⟩ := hfill p hp
  obtain ⟨r, hr, hrV⟩ := Metric.mem_nhds_iff.1 hV
  have h1 : Tendsto (fun n => fn n (g p)) atTop (𝓝 p) := by
    have := hc.tendsto_at hz; rwa [e] at this
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have h2 : Tendsto (fun n => 4 / (r / 2) * ‖p - fn n (g p)‖) atTop (𝓝 0) := by
    simpa using ((h1.const_sub p).norm).const_mul (4 / (r / 2))
  refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ h2
  filter_upwards [hev, h1.eventually (ball_mem_nhds p (half_pos hr))] with n hn hd
  have hB : ball p r ⊆ Un n := hrV.trans hn
  have hder : ∀ x ∈ ball p (r / 2), ‖deriv (gn n) x‖ ≤ 4 / (r / 2) := fun x hx => by
    have hx' : ball x (r / 2) ⊆ ball p r := ball_subset_ball' (by have := (mem_ball.1 hx).le; linarith)
    refine (deriv_bd (half_pos hr) ((Hn n).gdiff.mono (hx'.trans hB)) fun y hy => ((Hn n).right (hB (hx' hy))).1).trans ?_
    refine div_le_div_of_nonneg_right ?_ (half_pos hr).le
    linarith [norm_nonneg (gn n x)]
  have hd1 : ∀ x ∈ ball p (r / 2), DifferentiableAt ℂ (gn n) x := fun x hx =>
    ((Hn n).gdiff.mono hB).differentiableAt (isOpen_ball.mem_nhds (ball_subset_ball (by linarith) hx))
  have h3 := (convex_ball p (r / 2)).norm_image_sub_le_of_norm_deriv_le hd1 hder hd (mem_ball_self (half_pos hr))
  rwa [(Hn n).left _ hz] at h3

/-- A chart whose image contains a cap gives the data of `P104Lip`. -/
theorem NChart.cap (H : NChart f g U w) (hUb : U ⊆ ball 0 1) {q : ℂ} {ε : ℝ} (hε : 0 < ε) (hq : ‖q‖ = 1) (hc : P104.cap q ε ⊆ U) :
    CapMap f g q ε where
  pos := hε
  unit := hq
  diff := H.diff
  maps := fun _ hz => hUb (H.bij.mapsTo hz)
  gdiff := H.gdiff.mono hc
  gmaps := fun _ hp => (H.right (hc hp)).1
  right := fun _ hp => (H.right (hc hp)).2
  left := fun z hz _ => H.left z hz

end CriticalFK.P104
