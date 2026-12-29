import CriticalFK.P2204Ev
import CriticalFK.P2204Shape
import CriticalFK.P2117Natural
import CriticalFK.P2180Defs
import CriticalFK.P2181Full

/-! P2204, part 12: from the three facts (`Facts`) to the statements about lists which `Pack` needs: last labels are far apart, a branch has no holes, close shifts are equal; the direction of the runs is the direction of the transport. -/
set_option autoImplicit false
noncomputable section
open Set MeasureTheory Filter Topology
open scoped Classical ENNReal NNReal
namespace CriticalFK.P2204
open I01 S08 S03 P799 P965 P1645 P1647 P2181
open P866 (pairValue)
open P1801 (Comm Ports mem_comm)
open P2117 (Natural Common way)

variable {S T : List (ℕ × ℕ)} {c : FiniteChartCode} {s t : BoundaryPort} {x : PalmSample} {P : ℝ} {m : MosaicMarks} {M : ℕ}

theorem hit_comm {d b : ℕ} (h : Hit (chartInterface x P c.key.requests m s) (chartInterface x P c.key.requests m t) d b) : ∃ v, ((v, d), (v, b)) ∈ Comm c s t x P m := by
  obtain ⟨v, h1, h2⟩ := h
  exact ⟨v, mem_comm.2 ⟨h1, h2, rfl⟩⟩

theorem comm_hit {y} (h : y ∈ Comm c s t x P m) : Hit (chartInterface x P c.key.requests m s) (chartInterface x P c.key.requests m t) y.1.2 y.2.2 := by
  obtain ⟨h1, h2, h3⟩ := mem_comm.1 h
  exact ⟨y.1.1, h1, by rw [← h3]; exact h2⟩

theorem val_pair (σ : Bool) (y : (ℕ × ℕ) × (ℕ × ℕ)) : val σ y.1.2 y.2.2 = pairValue σ y := rfl

/-- **The transport runs in the natural direction**, or all numbers of the consumer are 0. -/
theorem rev_of {k k' : ℕ} (H : Natural (way k k') S T) : transportReversed S T = P1684.nat k k' ∨ ∀ d b, Hit S T d b → b = 0 := by
  have hσ := P2117.way_or k k'
  have h1 := (P2117.carry_eq hσ H.1).1
  rw [← P2117.way_nat]
  by_cases hd : P2117.Double (way k k') S T
  · left
    rw [Bool.eq_iff_iff, h1, decide_eq_true_eq]
    exact ⟨fun h => h.1, fun h => ⟨h, hd⟩⟩
  · right
    rintro d b ⟨v, h2, h3⟩
    by_contra h0
    exact hd (H.2.2 ⟨d, b, ⟨v, d, b, h2, h3, rfl, rfl⟩, by exact_mod_cast h0⟩)

/-- The values are the natural ones, or the consumer is read at 0 only. -/
def Turned (σ : Bool) (s t : BoundaryPort) (S T : List (ℕ × ℕ)) : Prop := σ = P1684.nat s.2.2 t.2.2 ∨ ∀ d b, Hit S T d b → b = 0

theorem val_zero {σ : Bool} {d d' : ℕ} (h : val σ d 0 = val σ d' 0) : d = d' := by
  unfold val sg at h; split_ifs at h <;> push_cast at h <;> omega

theorem Facts.last_far (H : Facts c s t M x P m) {σ : Bool} (hσ : Turned σ s t (chartInterface x P c.key.requests m s) (chartInterface x P c.key.requests m t)) {d b d' b' : ℕ}
    (h : Last (chartInterface x P c.key.requests m s) (chartInterface x P c.key.requests m t) σ d b) (h' : Last (chartInterface x P c.key.requests m s) (chartInterface x P c.key.requests m t) σ d' b')
    (hd : d < d') : d + M < d' := by
  by_contra hc
  obtain ⟨v, hy⟩ := hit_comm h.1
  obtain ⟨v', hw⟩ := hit_comm h'.1
  have k := H.near _ hy _ hw hd (show d' ≤ d + M by omega)
  rcases hσ with rfl | h0
  · rcases k with k | ⟨z, hz, k1, k2⟩
    · have := h.2 d' b' h'.1 k.symm; omega
    · have := h'.2 _ _ (comm_hit hz) k2; dsimp only at k1; omega
  · have e := h0 _ _ h.1
    have e' := h0 _ _ h'.1
    subst e e'
    rcases k with k | ⟨z, hz, k1, k2⟩
    · have := val_zero (σ := P1684.nat s.2.2 t.2.2) k; exact absurd this (Nat.ne_of_lt hd)
    · have e := h0 _ _ (comm_hit hz)
      rw [← val_pair, ← val_pair, e] at k2
      have k2 : z.1.2 = d' := val_zero k2
      have k1 : d' < z.1.2 := k1
      omega

theorem Facts.no_hole (H : Facts c s t M x P m) {σ : Bool} (hσ : Turned σ s t (chartInterface x P c.key.requests m s) (chartInterface x P c.key.requests m t)) {d b d' b' : ℕ}
    (h : Hit (chartInterface x P c.key.requests m s) (chartInterface x P c.key.requests m t) d b) (h' : Hit (chartInterface x P c.key.requests m s) (chartInterface x P c.key.requests m t) d' b')
    (e : val σ d b = val σ d' b') {v e' : ℕ} (hv : (v, e') ∈ chartInterface x P c.key.requests m s) (h1 : d ≤ e') (h2 : e' ≤ d') :
    ∃ a, Hit (chartInterface x P c.key.requests m s) (chartInterface x P c.key.requests m t) e' a ∧ val σ e' a = val σ d b := by
  rcases h1.eq_or_lt with rfl | h1
  · exact ⟨b, h, rfl⟩
  rcases h2.eq_or_lt with rfl | h2
  · exact ⟨b', h', e.symm⟩
  rcases hσ with rfl | h0
  · obtain ⟨u, hy⟩ := hit_comm h
    obtain ⟨u', hw⟩ := hit_comm h'
    obtain ⟨a, k1, k2⟩ := H.fill _ hy _ hw e v e' hv h1 h2
    exact ⟨a, comm_hit k1, k2⟩
  · rw [h0 _ _ h, h0 _ _ h'] at e
    have := val_zero e; omega

theorem Facts.apart (H : Facts c s t M x P m) {σ : Bool} (hσ : Turned σ s t (chartInterface x P c.key.requests m s) (chartInterface x P c.key.requests m t)) {d b d' b' : ℕ}
    (h : Hit (chartInterface x P c.key.requests m s) (chartInterface x P c.key.requests m t) d b) (h' : Hit (chartInterface x P c.key.requests m s) (chartInterface x P c.key.requests m t) d' b')
    (e : |val σ d b - val σ d' b'| ≤ M) : val σ d b = val σ d' b' := by
  rcases hσ with rfl | h0
  · obtain ⟨u, hy⟩ := hit_comm h
    obtain ⟨u', hw⟩ := hit_comm h'
    exact H.far _ hy _ hw e
  · have k0 : ∀ {d b d' b' : ℕ}, Hit (chartInterface x P c.key.requests m s) (chartInterface x P c.key.requests m t) d b →
        Hit (chartInterface x P c.key.requests m s) (chartInterface x P c.key.requests m t) d' b' → d < d' → d' ≤ d + M → False := by
      intro d b d' b' h h' k1 k2
      obtain ⟨v, hy⟩ := hit_comm h
      obtain ⟨v', hw⟩ := hit_comm h'
      have e := h0 _ _ h
      have e' := h0 _ _ h'
      subst e e'
      rcases H.near _ hy _ hw k1 k2 with k | ⟨z, hz, k3, k⟩
      · have := val_zero (σ := P1684.nat s.2.2 t.2.2) k; exact absurd this (Nat.ne_of_lt k1)
      · have e := h0 _ _ (comm_hit hz)
        rw [← val_pair, ← val_pair, e] at k
        have k : z.1.2 = d' := val_zero k
        have k3 : d' < z.1.2 := k3
        omega
    have e1 := h0 _ _ h
    have e2 := h0 _ _ h'
    rw [e1, e2] at e ⊢
    rcases lt_trichotomy d d' with k | rfl | k
    · refine (k0 h h' k ?_).elim
      unfold val sg at e; rw [abs_le] at e; split_ifs at e <;> push_cast at e <;> omega
    · rfl
    · refine (k0 h' h k ?_).elim
      unfold val sg at e; rw [abs_le] at e; split_ifs at e <;> push_cast at e <;> omega

/-- Runs without two neighbours can be read in the other direction. -/
theorem flip_runs {K : (ℕ → ℤ) → Prop} (C : Cls K) {τ : ℤ} (hτ : τ = 1 ∨ τ = -1) {R : ℕ → ℤ → ℤ → Prop} (h : Arcs3 K τ R)
    (h1 : ∀ᶠ j in atTop, ∀ d b, R j d b → ¬ R j (d + 1) (b + τ)) : Arcs3 K (-τ) R := by
  obtain ⟨L, k1, k2⟩ := h
  have hR : ∀ᶠ j in atTop, ∀ a ∈ L, a.2.1 j ≤ a.1 j + 1 := by
    filter_upwards [k2, h1] with j a1 a2 a ha
    by_contra hc
    exact a2 (a.1 j) (a.2.2 j + τ * a.1 j) ((a1 _ _).2 ⟨a, ha, le_rfl, by omega, rfl⟩) ((a1 _ _).2 ⟨a, ha, by omega, by omega, by ring⟩)
  refine ⟨L.map fun a => (a.1, a.2.1, fun j => a.2.2 j + τ * a.1 j + τ * a.1 j), ?_, ?_⟩
  · intro a ha
    obtain ⟨b, hb, rfl⟩ := List.mem_map.1 ha
    obtain ⟨h3, h4, h5⟩ := k1 b hb
    exact ⟨h3, h4, C.add (C.add h5 (C.sgn h3 hτ)) (C.sgn h3 hτ)⟩
  · filter_upwards [k2, hR] with j a1 a2 d b
    rw [a1]
    constructor
    · rintro ⟨a, ha, h3, h4, h5⟩
      refine ⟨_, List.mem_map_of_mem ha, h3, h4, ?_⟩
      have := a2 a ha
      have e : a.1 j = d := by omega
      dsimp only; rw [h5, e]; ring
    · rintro ⟨a', ha', h3, h4, h5⟩
      obtain ⟨a, ha, rfl⟩ := List.mem_map.1 ha'
      dsimp only at h3 h4 h5
      have := a2 a ha
      have e : a.1 j = d := by omega
      refine ⟨a, ha, h3, h4, ?_⟩
      rw [h5, e]; ring

/-- The runs in the direction of the transport. -/
theorem turn_runs {F G : ℕ → List (ℕ × ℕ)} {K : (ℕ → ℤ) → Prop} (C : Cls K) {τ : ℤ} (hτ : τ = 1 ∨ τ = -1) (h : Arcs3 K τ fun j => Meet (F j) (G j)) {σ : Bool}
    (hf : ∀ᶠ j in atTop, ∀ d b d' b', Hit (F j) (G j) d b → Hit (F j) (G j) d' b' → |val σ d b - val σ d' b'| ≤ (2 : ℕ) → val σ d b = val σ d' b') :
    Arcs3 K (sg σ) fun j => Meet (F j) (G j) := by
  by_cases e : τ = sg σ
  · rw [← e]; exact h
  have e : sg σ = -τ := by unfold sg at *; split_ifs at * <;> omega
  rw [e]
  refine flip_runs C hτ h ?_
  filter_upwards [hf] with j hj d b
  rintro ⟨v, d1, b1, h1, h2, rfl, rfl⟩ ⟨v', d2, b2, h3, h4, h5, h6⟩
  have k := hj d1 b1 d2 b2 ⟨v, h1, h2⟩ ⟨v', h3, h4⟩
  unfold val at k
  rw [h5, h6, e] at k
  rcases hτ with rfl | rfl <;> norm_num at k <;> ring_nf at k <;> norm_num at k

/-- The two notions of a full source. -/
theorem full_conv {P : ℕ → ℝ} {F : ℕ → List (ℕ × ℕ)} {L : ℝ} (h : P2180.Full P F L) : Full P F := by
  obtain ⟨h1, h2, n, -, h3⟩ := h
  refine ⟨⟨L, h2⟩, ?_⟩
  filter_upwards [h3] with j h3
  have nd : ((F j).map Prod.snd).Nodup := by
    rw [List.Nodup, List.pairwise_map]; exact (h1 j).imp fun h => h.ne
  have a1 : n j ≤ (F j).length := by
    have hs : (List.range' 1 (n j)) ⊆ (F j).map Prod.snd := fun d hd => by
      obtain ⟨k1, k2⟩ := List.mem_range'_1.1 hd
      obtain ⟨v, hv⟩ := (h3 d (by omega)).2 (by omega)
      exact List.mem_map.2 ⟨_, hv, rfl⟩
    have := (List.subperm_of_subset List.nodup_range' hs).length_le
    rwa [List.length_range', List.length_map] at this
  have a2 : (F j).length ≤ n j + 1 := by
    have hs : (F j).map Prod.snd ⊆ List.range (n j + 1) := fun d hd => by
      obtain ⟨⟨v, d'⟩, ha, rfl⟩ := List.mem_map.1 hd
      rw [List.mem_range]
      rcases Nat.eq_zero_or_pos d' with h | h
      · dsimp only; omega
      · have := (h3 d' h).1 ⟨v, ha⟩; dsimp only; omega
    have := (List.subperm_of_subset nd hs).length_le
    rwa [List.length_range, List.length_map] at this
  refine ⟨fun d k1 k2 => (h3 d (by omega)).2 (by omega), fun v d hv => ?_⟩
  rcases Nat.eq_zero_or_pos d with h | h
  · omega
  · have := (h3 d h).1 ⟨v, hv⟩; omega

end CriticalFK.P2204
