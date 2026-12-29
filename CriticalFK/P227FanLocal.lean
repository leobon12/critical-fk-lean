import CriticalFK.P222Fan
import CriticalFK.P222Prefix
import CriticalFK.P227DiskChord
import CriticalFK.S10DefsSweep
import CriticalFK.S11DefsTargetReadout
import IGBlueprint.Lib.N31_6

/-! Near a target of a fan all branches hit the same interior points. This is
the openness of the target interval of an interior marker, from the separation
of the targets alone. Everything is read in the unit disk. -/
noncomputable section
open Set Filter Topology IGBlueprint IGBlueprint.Lib
open scoped Classical
namespace CriticalFK.P227

theorem dWin_sphere : onSphere dWin = disc := by
  show pt '' (interior D) = pt '' D
  rw [show interior D = D from Metric.isOpen_ball.interior_eq]

theorem disc_open : IsOpen (disc : Set Sph) := SphereRiemann.isRegion_disc.1

theorem prefix_trace {a c : Curve} (h : a.Prefix c) :
    ∃ t ∈ unitInterval, c.part 0 t = a ∧ a.trace = c.run '' Icc 0 t := by
  obtain ⟨t, ht, rfl⟩ := h
  exact ⟨t, ht, rfl, N15_1.trace_part c le_rfl ht.1 ht.2⟩

theorem prefix_trace_subset {a c : Curve} (h : a.Prefix c) : a.trace ⊆ c.trace := by
  obtain ⟨t, ht, _, he⟩ := prefix_trace h
  rw [he]; exact image_mono (Icc_subset_Icc_right ht.2)

/-- The continuation after a prefix ends where the whole curve ends. -/
theorem finish_after {a c : Curve} (h : a.Prefix c) : (c.after a).finish = c.finish := by
  obtain ⟨t, ht, he⟩ := h
  have hs := Classical.epsilon_spec
    (p := fun b => ∃ t ∈ unitInterval, c.part 0 t = a ∧ c.part t 1 = b) ⟨_, t, ht, he, rfl⟩
  obtain ⟨u, _, _, hb⟩ := hs
  exact (congrArg Curve.finish hb).symm.trans (N31_6.finish_part c u 1)

theorem finish_mem (c : Curve) : c.finish ∈ c.trace := mem_image_of_mem _ ⟨zero_le_one, le_rfl⟩

/-- Small neighbourhoods of a circle point cut the disk in a connected set. -/
theorem disc_locally_connected {y : ℂ} {O : Set Sph} (hO : O ∈ 𝓝 (pt y)) :
    ∃ N ∈ 𝓝 (pt y), N ⊆ O ∧ IsOpen N ∧ IsPreconnected (N ∩ disc) := by
  have hc : pt ⁻¹' O ∈ 𝓝 y := OnePoint.continuous_coe.continuousAt.preimage_mem_nhds hO
  obtain ⟨r, hr, hb⟩ := Metric.mem_nhds_iff.1 hc
  have ho : IsOpen (pt '' Metric.ball y r) :=
    OnePoint.isOpenEmbedding_coe.isOpenMap _ Metric.isOpen_ball
  refine ⟨pt '' Metric.ball y r, ho.mem_nhds ⟨y, Metric.mem_ball_self hr, rfl⟩,
    image_subset_iff.2 hb, ho, ?_⟩
  have he : pt '' Metric.ball y r ∩ disc = pt '' (Metric.ball y r ∩ D) :=
    (image_inter OnePoint.coe_injective).symm
  rw [he]
  exact (((convex_ball y r).inter (convex_ball 0 1)).isPreconnected).image _
    OnePoint.continuous_coe.continuousOn

/-- What the marker argument needs of a fan in the disk. The last clause: no
target lies on the way to another target. -/
structure FanFacts (p : ℕ → Curve) : Prop where
  simple : ∀ i, (p i).Simple
  finish_circle : ∀ i, ∃ y : ℂ, ‖y‖ = 1 ∧ (p i).finish = pt y
  meets : ∀ i j, S10.MeetsOnlyOnCommonPrefix (p i) (p j)
  separated : ∀ i j, i ≠ j → S10.TargetSeparation dWin (p i) (p j)
  off : ∀ i j, i ≠ j → (p i).finish ∉ (p j).trace

/-- Two separated branches cannot end near each other away from their prefix. -/
theorem separated_far {c d : Curve} (h : S10.TargetSeparation dWin c d) {N : Set Sph}
    (hN : IsOpen N) (hNc : IsPreconnected (N ∩ disc)) (hc : c.finish ∈ N) (hd : d.finish ∈ N) :
    ∃ a : Curve, a.Prefix c ∧ a.Prefix d ∧ (N ∩ a.trace).Nonempty := by
  obtain ⟨a, hac, had, V, W, hV, hW, hne, hcV, hdW⟩ := h
  refine ⟨a, hac, had, ?_⟩
  by_contra hempty
  rw [not_nonempty_iff_eq_empty] at hempty
  rw [dWin_sphere] at hV hW
  have hsub : N ∩ disc ⊆ disc \ a.trace := fun z hz =>
    ⟨hz.2, fun hza => (eq_empty_iff_forall_notMem.1 hempty) z ⟨hz.1, hza⟩⟩
  have hVN : (V ∩ N).Nonempty := by
    have := hcV (finish_after hac ▸ finish_mem (c.after a))
    obtain ⟨z, hz⟩ := mem_closure_iff.1 this N hN hc
    exact ⟨z, hz.2, hz.1⟩
  have hWN : (W ∩ N).Nonempty := by
    have := hdW (finish_after had ▸ finish_mem (d.after a))
    obtain ⟨z, hz⟩ := mem_closure_iff.1 this N hN hd
    exact ⟨z, hz.2, hz.1⟩
  obtain ⟨v, hv, rfl⟩ := hV
  obtain ⟨u, hu, rfl⟩ := hW
  obtain ⟨z, hzV, hzN⟩ := hVN
  obtain ⟨t, htW, htN⟩ := hWN
  have hz' := connectedComponentIn_subset _ _ hzV
  have ht' := connectedComponentIn_subset _ _ htW
  have hm : t ∈ connectedComponentIn (disc \ a.trace) z :=
    hNc.subset_connectedComponentIn ⟨hzN, hz'.1⟩ hsub ⟨htN, ht'.1⟩
  apply hne
  rw [connectedComponentIn_eq hzV, connectedComponentIn_eq htW, connectedComponentIn_eq hm]

/-- A common prefix of a branch through m and of one which misses m is a part
of the way to m. -/
theorem prefix_before {a c d : Curve} (hac : a.Prefix c) (had : a.Prefix d)
    {m : Sph} {r : ℝ} (hr : r ∈ unitInterval) (hrm : c.run r = m) (hd : m ∉ d.trace) :
    a.trace ⊆ c.run '' Icc 0 r := by
  obtain ⟨t, ht, _, he⟩ := prefix_trace hac
  have hma : m ∉ a.trace := fun h => hd (prefix_trace_subset had h)
  have htr : t < r := by
    by_contra hn
    exact hma (he ▸ ⟨r, ⟨hr.1, not_lt.1 hn⟩, hrm⟩)
  rw [he]
  exact image_mono (Icc_subset_Icc_right htr.le)

theorem way_closed (c : Curve) (r : ℝ) : IsClosed (c.run '' Icc 0 r) :=
  (isCompact_Icc.image (P222.continuous_run c)).isClosed

/-- The branches which end near one target pass the same interior points. -/
theorem near_target {p : ℕ → Curve} (h : FanFacts p) (i : ℕ) {m : Sph} (hm : m ∈ disc) :
    ∃ O ∈ 𝓝 (p i).finish, ∀ j, (p j).finish ∈ O → (m ∈ (p j).trace ↔ m ∈ (p i).trace) := by
  obtain ⟨y, hy, hyf⟩ := h.finish_circle i
  have hnd : ∀ j, (p j).finish ∉ disc := by
    intro j hj
    obtain ⟨z, hz, hzf⟩ := h.finish_circle j
    rw [hzf, disc_iff, hz] at hj
    exact lt_irrefl _ hj
  by_cases hi : m ∈ (p i).trace
  · obtain ⟨r, hr, hrm⟩ := hi
    have hr1 : r < 1 := lt_of_le_of_ne hr.2 fun h1 => hnd i (by
      rw [show (p i).finish = (p i).run r by rw [h1]; rfl, hrm]; exact hm)
    have hB : (p i).finish ∉ (p i).run '' Icc 0 r := by
      rintro ⟨s, hs, he⟩
      have := h.simple i ⟨hs.1, hs.2.trans hr.2⟩ ⟨zero_le_one, le_rfl⟩ he
      linarith [hs.2]
    obtain ⟨N, hN, hNO, hNo, hNc⟩ := disc_locally_connected (y := y)
      (hyf ▸ (way_closed (p i) r).isOpen_compl.mem_nhds hB)
    rw [← hyf] at hN
    refine ⟨N, hN, fun j hj => ⟨fun _ => ⟨r, hr, hrm⟩, fun _ => ?_⟩⟩
    by_contra hmj
    have hij : i ≠ j := by rintro rfl; exact hmj ⟨r, hr, hrm⟩
    obtain ⟨a, hai, haj, z, hzN, hza⟩ :=
      separated_far (h.separated i j hij) hNo hNc (mem_of_mem_nhds hN) hj
    exact hNO hzN (prefix_before hai haj hr hrm hmj hza)
  · by_cases hex : ∃ k, m ∈ (p k).trace
    · obtain ⟨k, r, hr, hrm⟩ := hex
      have hik : i ≠ k := by rintro rfl; exact hi ⟨r, hr, hrm⟩
      have hB : (p i).finish ∉ (p k).run '' Icc 0 r := fun hb =>
        h.off i k hik (image_mono (Icc_subset_Icc_right hr.2) hb)
      obtain ⟨N, hN, hNO, hNo, hNc⟩ := disc_locally_connected (y := y)
        (hyf ▸ (way_closed (p k) r).isOpen_compl.mem_nhds hB)
      rw [← hyf] at hN
      refine ⟨N, hN, fun j hj => ⟨fun hmj => False.elim ?_, fun hmi => False.elim (hi hmi)⟩⟩
      have hij : i ≠ j := by rintro rfl; exact hi hmj
      obtain ⟨s, hs, hsm⟩ := hmj
      obtain ⟨a, haj, hai, z, hzN, hza⟩ :=
        separated_far (h.separated j i hij.symm) hNo hNc hj (mem_of_mem_nhds hN)
      have hz := prefix_before haj hai hs hsm hi hza
      have he := P222.common_prefix_eq (h.simple j) (h.simple k) (h.meets j k) hs hr
        (hsm.trans hrm.symm)
      rw [← N15_1.trace_part _ le_rfl hs.1 hs.2, he, N15_1.trace_part _ le_rfl hr.1 hr.2] at hz
      exact hNO hzN hz
    · exact ⟨univ, univ_mem, fun j _ => ⟨fun hj => absurd ⟨j, hj⟩ hex, fun hj => absurd hj hi⟩⟩

/-- The same for a finite list of interior points. -/
theorem near_target_list {p : ℕ → Curve} (h : FanFacts p) (i : ℕ) (M : List Sph)
    (hM : ∀ m ∈ M, m ∈ disc) :
    ∃ O ∈ 𝓝 (p i).finish, ∀ j, (p j).finish ∈ O →
      ∀ m ∈ M, (m ∈ (p j).trace ↔ m ∈ (p i).trace) := by
  induction M with
  | nil => exact ⟨univ, univ_mem, by simp⟩
  | cons a M ih =>
    obtain ⟨O, hO, h1⟩ := ih fun m hm => hM m (List.mem_cons_of_mem _ hm)
    obtain ⟨O', hO', h2⟩ := near_target h i (hM a List.mem_cons_self)
    refine ⟨O ∩ O', inter_mem hO hO', fun j hj m hm => ?_⟩
    rcases List.mem_cons.1 hm with rfl | hm
    · exact h2 j hj.2
    · exact h1 j hj.1 m hm

/-- Openness of the set of targets which use one interior directed arc. -/
theorem near_target_uses {p : ℕ → Curve} (h : FanFacts p) (i : ℕ) {a : Curve}
    {s t : ℝ} (hs : 0 ≤ s) (hst : s < t) (ht : t ≤ 1) (ha : (p i).part s t = a)
    (hin : a.finish ∈ disc) :
    ∃ O ∈ 𝓝 (p i).finish, ∀ j, (p j).finish ∈ O → S11.UsesAnchor (p j) a := by
  have hf : a.finish = (p i).run t := by rw [← ha]; exact N31_6.finish_part _ s t
  have hti : t ∈ unitInterval := ⟨hs.trans hst.le, ht⟩
  obtain ⟨O, hO, hO'⟩ := near_target h i hin
  refine ⟨O, hO, fun j hj => ?_⟩
  obtain ⟨r, hr, hrf⟩ := (hO' j hj).2 (hf ▸ mem_image_of_mem _ hti)
  have ht0 : 0 < t := hs.trans_lt hst
  have he := P222.common_prefix_eq (h.simple i) (h.simple j) (h.meets i j) hti hr
    (hf.symm.trans hrf.symm)
  have hsi : s / t ∈ unitInterval := ⟨div_nonneg hs ht0.le, (div_le_one ht0).2 hst.le⟩
  have hr0 : 0 < r := by
    refine lt_of_le_of_ne hr.1 fun h0 => ?_
    have h1 : ((p i).part 0 t).run 0 = ((p i).part 0 t).run 1 := by
      rw [he, N1_1.part_run _ hr ⟨le_rfl, zero_le_one⟩, N1_1.part_run _ hr ⟨zero_le_one, le_rfl⟩,
        ← h0, zero_mul, zero_mul]
    rw [N1_1.part_run _ hti ⟨le_rfl, zero_le_one⟩, N1_1.part_run _ hti ⟨zero_le_one, le_rfl⟩,
      mul_zero, mul_one] at h1
    exact ht0.ne (h.simple i ⟨le_rfl, zero_le_one⟩ hti h1)
  refine ⟨r * (s / t), r, mul_nonneg hr.1 hsi.1, ?_, hr.2, ?_⟩
  · calc r * (s / t) < r * 1 := mul_lt_mul_of_pos_left ((div_lt_one ht0).2 hst) hr0
      _ = r := mul_one r
  · have h1 := congrArg (fun c : Curve => c.part (s / t) 1) he
    rw [P222.prefix_part _ hti hsi ⟨zero_le_one, le_rfl⟩,
      P222.prefix_part _ hr hsi ⟨zero_le_one, le_rfl⟩, mul_one, mul_one,
      mul_div_cancel₀ s ht0.ne'] at h1
    rw [← h1, ha]

end CriticalFK.P227
#print axioms CriticalFK.P227.near_target_list
#print axioms CriticalFK.P227.near_target_uses
