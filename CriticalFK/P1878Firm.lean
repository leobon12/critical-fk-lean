import CriticalFK.P1825Limit
import CriticalFK.P1666Stop
import CriticalFK.P1341Base
import CriticalFK.H21Reach
import CriticalFK.P1350

/-! P1878: `P1825.Firm` for one caller, a primary one or a stopped one. The number of the first label on the rim is constant
from some size on; the sides are long by `P1291.StepFirm`. -/
noncomputable section
open Set Filter Topology MeasureTheory
open scoped ENNReal NNReal Classical
namespace CriticalFK.P1878
open S03 S08 S48 I01 P656 P1153 P1291 P1825
open P1295 (nodePerim)

section finite
variable {k : ℕ} {x : FiniteSample k} {c d : FanCaller (ST1.representative x.1.1)}

/-- Label number n is the target; all earlier labels are outside of the rim. -/
def Aims (x : FiniteSample k) (n : ℕ) (c : FanCaller (ST1.representative x.1.1)) : Prop :=
  ∃ t, c.targetAt x n = some t ∧ t ∈ c.eligible ∧ t ≠ c.active ∧ ∀ m < n, ∀ s, c.targetAt x m = some s → s ∉ c.disk.boundary

theorem Aims.target (hv : CallerValid c) {n : ℕ} (h : Aims x n c) : ∃ t, c.target x = some t ∧ c.targetAt x n = some t := by
  obtain ⟨t, h1, h2, h3, h4⟩ := h
  have hex : ∃ j, ∃ t, c.targetAt x j = some t ∧ t ∈ c.eligible ∧ t ≠ c.active := ⟨n, t, h1, h2, h3⟩
  have e : Nat.find hex = n := by
    refine le_antisymm (Nat.find_min' hex ⟨t, h1, h2, h3⟩) (not_lt.1 fun hlt => ?_)
    obtain ⟨s, s1, s2, -⟩ := Nat.find_spec hex
    exact h4 _ hlt s s1 (hv.2.1 s s2)
  refine ⟨t, ?_, h1⟩
  unfold FanCaller.target
  rw [dite_eq_left hex, e]; exact h1

/-- A stopped caller has the same first label. -/
theorem Aims.stop (hc : P964.Clear x c) (hv : CallerValid c) {l : ℕ} {z : PeelState (ST1.representative x.1.1)}
    (hz : P872.before (P872.start x c) (callerTrace x c) l = some z) {n : ℕ} (h : Aims x n c) : Aims x n (stopped c z) := by
  obtain ⟨t, ht, hn⟩ := h.target hv
  obtain ⟨-, -, -, -, h4⟩ := h
  obtain ⟨h5, h6⟩ := target_spec (P1666.stopped_keeps hv hz ht)
  refine ⟨t, hn, h5, h6, fun m hm s hs hb => h4 m hm s hs ?_⟩
  have h7 := P1785.full_stopped hc hz s (P964.rim_of_target (c := c) hs) hb
  exact hv.2.1 s (List.mem_filter.1 (show s ∈ c.eligible.filter (· ∈ z.pointedDisk.boundary) from h7)).1

/-- Two callers with one list. -/
def Kin (d c : FanCaller (ST1.representative x.1.1)) : Prop := d.poolKey = c.poolKey ∧ d.originalRim = c.originalRim

theorem Kin.at (h : Kin d c) (n : ℕ) : d.targetAt x n = c.targetAt x n := by
  unfold FanCaller.targetAt; rw [h.1, h.2]

theorem Kin.kid (h : Kin d c) (e : PeelEvent (ST1.representative x.1.1)) (hf : (detachedCaller x c e).fresh = false) :
    Kin d (detachedCaller x c e) := by
  rcases P957.detached_shape x c e with ⟨pos, h1⟩ | ⟨-, h1⟩
  · rw [h1] at hf; cases hf
  · rw [h1]; exact h

/-- **One caller is firm.** -/
theorem firm_of (hv : CallerValid c) (hf : c.fresh = false) (hs : c.sourceIndex = 0) (hk : Kin d c) {n : ℕ} (hn : Aims x n c)
    {P δ : ℝ} {ε : ℝ≥0} (hP : 0 < P) (hδ : 0 < δ) (h : StepFirm x c P ε δ) (h1 : 1 ≤ ε * F05.peelingTime P)
    (h2 : ε * F05.peelingTime P ≤ (callerTrace x c).length) : P1825.Firm x P δ (2 * ε) (n + 1) d c where
  old := hf
  start := hs
  size := by
    obtain ⟨t, ht, -⟩ := hn.target hv
    have hm := hv.2.1 t (target_spec ht).1
    have hlt : c.disk.boundary.idxOf t < c.disk.boundary.length := List.idxOf_lt_length_iff.2 hm
    have h0 : 0 < c.disk.boundary.idxOf t := by
      refine Nat.pos_of_ne_zero fun h => (target_spec ht).2 ?_
      have h1 := List.getElem?_idxOf hm
      rw [h] at h1
      simp [FanCaller.active, hs, h1]
    have e : P661.callerSides x c 0 = ⟨c.disk.boundary.idxOf t - 1, c.disk.boundary.length - c.disk.boundary.idxOf t - 1⟩ := by
      rw [sides_zero]; unfold callerSplit
      rw [hs, ht, Option.getD_some, frame_lengths h0 hlt]
    have a1 := h 0 (by simpa using h2) .left
    have a2 := h 0 (by simpa using h2) .right
    rw [e] at a1 a2
    change δ * P ≤ ((c.disk.boundary.idxOf t - 1 : ℕ) : ℝ) at a1
    change δ * P ≤ ((c.disk.boundary.length - c.disk.boundary.idxOf t - 1 : ℕ) : ℝ) at a2
    rw [← boundary_length]
    have hpos : 0 < δ * P := mul_pos hδ hP
    have a3 : 0 < c.disk.boundary.length - c.disk.boundary.idxOf t - 1 := by exact_mod_cast hpos.trans_le a2
    have a4 : (c.disk.boundary.idxOf t - 1) + 2 ≤ c.disk.boundary.length := by omega
    have a5 : ((c.disk.boundary.idxOf t - 1 : ℕ) : ℝ) + 2 ≤ c.disk.boundary.length := by exact_mod_cast a4
    linarith
  first := by
    obtain ⟨t, t1, t2, -, t4⟩ := hn
    refine ⟨n, t, (hk.at n).trans t1, t2, fun m hm s hs => t4 m hm s ((hk.at m).symm.trans hs), ?_⟩
    exact Nat.lt_succ_of_le ((Finset.card_filter_le _ _).trans (Finset.card_range n).le)
  held s e he hlen := by
    have h3 := h (s + 1) (by push_cast; linarith)
    rw [sides_succ c he] at h3
    exact ⟨h3 .left, h3 .right⟩
end finite

/-! ### Primary callers at one sample -/

variable {Ω : Type} [MeasurableSpace Ω] {p : PrimaryData Ω} {ω : Ω}

theorem aims_ev (T : P1697.Typ p ω) (A : S12.Address) : ∃ n, ∀ᶠ j in atTop, ∀ c, finiteCaller (p.finite j ω) A = some c →
    Aims (p.finite j ω).2.1 n c := by
  obtain ⟨B, hB⟩ := P1697.rooted T A
  have hk := (T.keyed A).some
  refine ⟨Nat.find hk, ?_⟩
  have h1 : ∀ᶠ j in atTop, ∀ m ∈ Finset.range (Nat.find hk), ∀ c u, finiteCaller (p.finite j ω) A = some c →
      c.targetAt (p.finite j ω).2.1 m = some u → c.disk.boundary.idxOf u = c.disk.boundary.length := by
    refine (eventually_all_finset _).2 fun m hm => P1697.absent_ev T fun hp => ?_
    have h2 := not_not.1 (Nat.find_min hk (Finset.mem_range.1 hm))
    rw [(P1697.keyed_label T A m).1] at h2
    exact (ne_of_lt hp) (Sum.inr.inj h2)
  filter_upwards [h1, P964.pick_stable T.base.scale T.conv T.keyed hB (Nat.find hk)] with j h1 h2 c hc
  obtain ⟨t, t1, t2, t3⟩ := (h2 c hc).2 (Nat.find_spec hk)
  exact ⟨t, t1, t2, t3, fun m hm s hs => List.idxOf_eq_length_iff.1 (h1 m (Finset.mem_range.2 hm) c s hc hs)⟩

/-- The perimeter of a fixed primary node stays large. -/
theorem perim_ev (T : P1697.Typ p ω) (A : S12.Address) : ∃ κ : ℝ, 0 < κ ∧ ∀ᶠ j in atTop,
    κ ≤ nodePerim (finitePrimary (p.finite j ω) (p.scale j) (pairAreaUnit (p.scale j)) A) := by
  obtain ⟨v, hv, hg⟩ := P964.present T.conv.good A
  have h0 : 0 < nodePerim ((p.limit ω).tree A) := by rw [hv]; exact hg.start
  exact ⟨_, half_pos h0, (((P1295.continuous_nodePerim.tendsto _).comp (T.conv.node A)).eventually_const_lt
    (half_lt_self h0)).mono fun _ h => h.le⟩

/-- The source of a fixed primary node stays away from zero. -/
theorem seed_ev (T : P1697.Typ p ω) (A : S12.Address) : ∃ κ : ℝ, 0 < κ ∧ ∀ᶠ j in atTop, ∀ c,
    finiteCaller (p.finite j ω) A = some c → 0 < c.disk.filling.1 ∧ κ ≤ sourceSeed (p.finite j ω).2.1.2 c.disk.key := by
  have h0 := (T.keyed A).seed.1
  have h1 := (((continuous_fst.comp continuous_snd).tendsto _).comp (T.conv.fin A)).eventually_const_lt (half_lt_self h0)
  refine ⟨_, half_pos h0, ?_⟩
  filter_upwards [h1, P964.fin_val T.conv A] with j h1 ⟨c', b1, b2, b3⟩ c hc
  cases b1.symm.trans hc
  refine ⟨b2, ?_⟩
  simp only [Function.comp, b3] at h1
  have : (P964.valT (p.finite j ω).2.1 c').2.1 = sourceSeed (p.finite j ω).2.1.2 c'.disk.key := by
    unfold P964.valT; rw [ite_eq_left b2]; rfl
  rw [this] at h1
  exact h1.le

theorem trace_same {j : ℕ} {A : S12.Address} {c} (hc : finiteCaller (p.finite j ω) A = some c) :
    requestTrace (p.finite j ω) A = callerTrace (p.finite j ω).2.1 c := by simp [requestTrace, hc]

/-- The place of a child: step and time. -/
theorem kid_ev (T : P1697.Typ p ω) {A : S12.Address} {v} (hv : (p.limit ω).tree A = .inr v) (i : ℕ) :
    ∃ (I : ℕ → ℕ) (τ : ℝ≥0), (τ : ℝ) < (life v).toReal ∧ Tendsto (fun j => (I j : ℝ) / P1153.T p j) atTop (𝓝 τ) ∧
      ∀ᶠ j in atTop, ∃ e c, (callerTrace (p.finite j ω).2.1 c)[I j]? = some e ∧ finiteCaller (p.finite j ω) A = some c ∧
        finiteCaller (p.finite j ω) (P873.child A i) = some (detachedCaller (p.finite j ω).2.1 c e) := by
  obtain ⟨I, τ, h1, h2, h3⟩ := P1483.kid_step T.base (fun A => T.conv.caller A) hv i
  obtain ⟨v', hv', hg⟩ := P964.present T.conv.good A
  cases Sum.inr.inj (hv.symm.trans hv')
  refine ⟨I, τ, hg.last τ h1, P1374.at_tendsto T.base hv h2, h3.mono fun j ⟨e, c, q1, q2, q3⟩ => ?_⟩
  exact ⟨e, c, trace_same q2 ▸ q1, q2, q3⟩

/-- A step before time τ is earlier than θ before the end. -/
theorem room (T : P1697.Typ p ω) {A : S12.Address} {v} (hv : (p.limit ω).tree A = .inr v) {I : ℕ → ℕ} {τ θ : ℝ}
    (hI : Tendsto (fun j => (I j : ℝ) / P1153.T p j) atTop (𝓝 τ)) (h : τ + θ < (life v).toReal) : ∀ᶠ j in atTop,
      ∀ c, finiteCaller (p.finite j ω) A = some c →
        (I j : ℝ) + 1 + θ * F05.peelingTime (p.scale j) ≤ (callerTrace (p.finite j ω).2.1 c).length := by
  obtain ⟨-, hlen, -⟩ := node_parts T.base.scale hv (T.base.node A) (T.base.life A v hv)
  set η := ((life v).toReal - (τ + θ)) / 3 with hη
  have hη0 : 0 < η := by rw [hη]; linarith
  have hT : Tendsto (P1153.T p) atTop atTop := T_atTop T.base.scale
  filter_upwards [hI.eventually_lt_const (show τ < τ + η by linarith), hlen.eventually_const_lt
    (show (life v).toReal - η < (life v).toReal by linarith), hT.eventually_ge_atTop (1 / η), hT.eventually_gt_atTop 0]
    with j a1 a2 a3 a4 c hc
  rw [trace_same hc] at a2
  rw [div_lt_iff₀ a4] at a1
  rw [lt_div_iff₀ a4] at a2
  rw [div_le_iff₀ hη0] at a3
  change (I j : ℝ) + 1 + θ * P1153.T p j ≤ _
  have : (life v).toReal = τ + θ + 3 * η := by rw [hη]; ring
  rw [this] at a2
  nlinarith

end CriticalFK.P1878
