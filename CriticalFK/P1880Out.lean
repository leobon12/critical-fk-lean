import CriticalFK.P1880Kids
import CriticalFK.P1880Fan
import CriticalFK.P1825Arc
import CriticalFK.P1697Typical
import CriticalFK.P1469

/-! P1880: a label which is outside of the entry is outside of its children which continue the list. If the label is on a child, then,
in the limit, there is another label of the list further right on the child; both are on the common piece of the two rims, so the
label is not near the end of the rim of the entry. -/
noncomputable section
open Set Filter Topology MeasureTheory
open scoped ENNReal NNReal Classical
namespace CriticalFK.P1880
open S08 S48 I01 P656 P1153 P1291 P559 P1785 P1295
open P560 (labelAt sourceOf Present)
open P964 (Clear)

section finite
variable {k : ℕ} {x : FiniteSample k}

theorem arc_index {R L : List ℕ} (h : P1825.Arc R L) (hR : R.Nodup) (hL : L.Nodup) {t t' : ℕ} (h1 : t ∈ R) (h1' : t' ∈ R) (h2 : t ∈ L) (h2' : t' ∈ L) :
    (R.idxOf t' : ℤ) - R.idxOf t = (L.idxOf t' : ℤ) - L.idxOf t := by
  obtain ⟨X, B, Y, N, M, rfl, rfl, h3, h4⟩ := h
  have key : ∀ s, s ∈ X ++ B ++ Y → s ∈ N ++ B ++ M → (X ++ B ++ Y).idxOf s = X.length + B.idxOf s ∧ (N ++ B ++ M).idxOf s = N.length + B.idxOf s := by
    intro s s1 s2
    have hN : s ∉ N := fun h => h3 s h s1
    have hM : s ∉ M := fun h => h4 s h s1
    have hB : s ∈ B := by simpa [hN, hM] using s2
    have hX : s ∉ X := fun h => by
      rw [List.append_assoc, List.nodup_append] at hR
      exact hR.2.2 s h s (List.mem_append_left _ hB) rfl
    rw [List.append_assoc, List.append_assoc, List.idxOf_append_of_notMem hX, List.idxOf_append_of_notMem hN,
      List.idxOf_append_of_mem hB, List.idxOf_append_of_mem hB]
    exact ⟨rfl, rfl⟩
  obtain ⟨a1, a2⟩ := key t h1 h2
  obtain ⟨b1, b2⟩ := key t' h1' h2'
  rw [a1, a2, b1, b2]; push_cast; ring

/-- Two labels on a child which continues the list are on the rim of the caller, at the same distance. -/
theorem child_pair {c : FanCaller (ST1.representative x.1.1)} (hv : CallerValid c) (hl : P659.Located c.disk) (hs : c.sourceIndex = 0)
    {e} (he : e ∈ callerTrace x c) (hf : (detachedCaller x c e).fresh = false) (hC : Clear x (detachedCaller x c e)) {m m' t t' : ℕ}
    (h1 : (detachedCaller x c e).targetAt x m = some t) (h1' : (detachedCaller x c e).targetAt x m' = some t')
    (h2 : t ∈ (detachedCaller x c e).disk.boundary) (h2' : t' ∈ (detachedCaller x c e).disk.boundary) :
    c.targetAt x m = some t ∧ t' ∈ c.disk.boundary ∧
      (c.disk.boundary.idxOf t' : ℤ) - c.disk.boundary.idxOf t =
        ((detachedCaller x c e).disk.boundary.idxOf t' : ℤ) - (detachedCaller x c e).disk.boundary.idxOf t := by
  have hR : P964.Rimmed (x := x) c.disk.boundary c.disk := fun a ha => by
    obtain ⟨a', a1, a2⟩ := P964.boundary_slot ha
    rwa [hv.1 (sideNumber_injective a2)] at a1
  obtain ⟨-, harc⟩ := P1825.arc_child hv hl hs hR (P1825.Arc.refl _) he hf
  have m1 : ∀ {n s}, (detachedCaller x c e).targetAt x n = some s → s ∈ (detachedCaller x c e).disk.boundary → s ∈ c.disk.boundary := fun a b => by
    have h3 := (hC.el _).2 ⟨P964.rim_of_target a, b⟩
    rcases P957.detached_shape x c e with ⟨pos, h7⟩ | ⟨-, h7⟩
    · rw [h7] at hf; cases hf
    · rw [h7] at h3
      exact hv.2.1 _ (List.mem_filter.1 h3).1
  refine ⟨?_, m1 h1' h2', ?_⟩
  · rcases P957.detached_shape x c e with ⟨pos, h7⟩ | ⟨-, h7⟩
    · rw [h7] at hf; cases hf
    · rw [h7] at h1; exact h1
  · have hi := boundary_nodup _ hC.inj
    rw [P505.detachedCaller_disk] at hi h2 h2' ⊢
    exact arc_index harc (boundary_nodup _ hv.1) hi (m1 h1 (by rw [P505.detachedCaller_disk]; exact h2))
      (m1 h1' (by rw [P505.detachedCaller_disk]; exact h2')) h2 h2'

/-- The label number m of a caller: outside, or another label is further right by a part δ of the rim. -/
def Flank (x : FiniteSample k) (d : FanCaller (ST1.representative x.1.1)) (m : ℕ) (δ : ℝ) : Prop :=
  Clear x d ∧ ∃ t, d.targetAt x m = some t ∧ (d.disk.boundary.idxOf t = d.disk.filling.1 ∨
    ∃ m' t', d.targetAt x m' = some t' ∧ t ∈ d.disk.boundary ∧ t' ∈ d.disk.boundary ∧
      (d.disk.boundary.idxOf t : ℝ) + δ * d.disk.filling.1 ≤ d.disk.boundary.idxOf t')
end finite

section node
variable {Ω : Type} [MeasurableSpace Ω] {p : PrimaryData Ω} {ω : Ω}

theorem flank_ev (T : P1697.Typ p ω) (hL : ∀ a v, (p.limit ω).tree a = .inr v → v.2.2.2.1 = 0 → Lab v) (a : S12.Address) (m : ℕ) :
    ∃ n : ℕ, ∀ᶠ j in atTop, ∀ d, finiteCaller (p.finite j ω) a = some d → 0 < d.disk.filling.1 ∧
      (d.fresh = false → Flank (p.finite j ω).2.1 d m (1 / ((n : ℝ) + 1))) := by
  have hf := P964.fresh_fin T.conv (T.keyed a)
  by_cases h0 : (P964.limT (p.limit ω) a).1 = 0
  swap
  · refine ⟨0, ?_⟩
    filter_upwards [hf, P1697.data_ev T a] with j hf ⟨c, a1, a2, _⟩ d hd
    cases a1.symm.trans hd
    refine ⟨a2, fun h => ?_⟩
    rw [hd] at hf; simp [h, h0] at hf
  obtain ⟨v, hv, -⟩ := P964.present T.conv.good a
  have hs : v.2.2.2.1 = 0 := by
    rw [(P1697.keyed_label T a 0).2, hv] at h0; exact h0
  have L := hL a v hv hs
  have hlab : ∀ i, labelAt (p.limit ω).tree a i = lb v i := fun i => by unfold labelAt; rw [hv]; rfl
  by_cases hm : lb v m < 1
  swap
  · refine ⟨0, ?_⟩
    filter_upwards [P1697.data_ev T a, P1697.absent_ev T (A := a) (i := m) (by unfold Present; rw [hlab]; exact hm)] with j ⟨c, a1, a2, a3, a4, _⟩ h1 d hd
    cases a1.symm.trans hd
    obtain ⟨u, hu, -⟩ := P1697.all_targets (x := p.finite j ω) a4 m
    exact ⟨a2, fun _ => ⟨a3, u, hu, .inl (by rw [h1 c u hd hu, boundary_length])⟩⟩
  obtain ⟨m', h1, h2⟩ := L.flank m hm
  obtain ⟨n, hn⟩ := exists_nat_one_div_lt (show 0 < (lb v m' - lb v m) / 3 by linarith)
  refine ⟨n, ?_⟩
  have l1 := P1697.label_lim' T a m
  have l2 := P1697.label_lim' T a m'
  rw [hlab] at l1 l2
  filter_upwards [P1697.data_ev T a, l1.eventually_lt_const (show lb v m < lb v m + (lb v m' - lb v m) / 3 by linarith),
    l2.eventually_const_lt (show lb v m' - (lb v m' - lb v m) / 3 < lb v m' by linarith), l2.eventually_lt_const h2]
    with j ⟨c, a1, a2, a3, a4, _⟩ b1 b2 b3 d hd
  cases a1.symm.trans hd
  obtain ⟨u, hu, -⟩ := P1697.all_targets (x := p.finite j ω) a4 m
  obtain ⟨u', hu', -⟩ := P1697.all_targets (x := p.finite j ω) a4 m'
  rw [P1697.label_fin hd hu] at b1
  rw [P1697.label_fin hd hu'] at b2 b3
  have hp : (0 : ℝ) < c.disk.filling.1 := by exact_mod_cast a2
  have mem : ∀ s, (c.disk.boundary.idxOf s : ℝ) / c.disk.filling.1 < 1 → s ∈ c.disk.boundary := fun s hs => by
    rw [div_lt_one hp, ← boundary_length] at hs
    exact List.idxOf_lt_length_iff.1 (by exact_mod_cast hs)
  refine ⟨a2, fun _ => ⟨a3, u, hu, .inr ⟨m', u', hu', mem u (by linarith), mem u' b3, ?_⟩⟩⟩
  have b4 : (c.disk.boundary.idxOf u : ℝ) / c.disk.filling.1 + 1 / ((n : ℝ) + 1) ≤ (c.disk.boundary.idxOf u' : ℝ) / c.disk.filling.1 := by linarith
  have b5 := mul_le_mul_of_nonneg_right b4 hp.le
  rw [add_mul, div_mul_cancel₀ _ hp.ne', div_mul_cancel₀ _ hp.ne'] at b5
  exact b5
end node

end CriticalFK.P1880
