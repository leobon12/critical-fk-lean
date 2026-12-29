import CriticalFK.P2142Geom
import CriticalFK.P2141Tree
import CriticalFK.P913

/-! P2142: one finite map. If what the steps of the listed callers take off between two listed steps, the last survivors and the tips are near the
sets which the table gives to the stretches (`Close`), then every side is near the set of each ball which the table gives to it (`at_near`). -/
noncomputable section
open Set
open scoped Classical
namespace CriticalFK.P2142
open I01 P2046

variable {k : ℕ} {x : FiniteSample k}

/-- Points which are closer than δ to K. -/
def Nigh (K : Set ST3.Sphere) (δ : ℝ) (p : ST3.Sphere) : Prop := ∃ q ∈ K, dist p q < δ

structure Close (x : FiniteSample k) (h : Table) (d : FanCaller (ST1.representative x.1.1)) (f : ST1.FlagSphere (ST1.representative x.1.1).1.val → ST3.Sphere)
    (K : RationalBall → Set ST3.Sphere) (δ : ℝ) : Prop where
  step : ∀ a w Bs c, (a,w,Bs) ∈ h → descendCaller x d a = some c → ∀ m e z, (callerTrace x c)[m]? = some e → stateAt x c m = some z →
    m ∉ cuts x h c a → ∀ B, Bs[(cuts x h c a ∩ Iio m).ncard]? = some B → ∀ s ∈ z.disk.sides, s ∉ e.after.disk.sides →
      ∀ y ∈ tutteSideTrace _ s, Nigh (K B) δ (f y)
  whole : ∀ a w Bs c, (a,w,Bs) ∈ h → descendCaller x d a = some c → cuts x h c a = ∅ → ∀ B, Bs[(cuts x h c a).ncard]? = some B →
    ∀ y ∈ c.disk.cell, Nigh (K B) δ (f y)
  rest : ∀ a w Bs c, (a,w,Bs) ∈ h → descendCaller x d a = some c → ∀ l ∈ cuts x h c a, (∀ i ∈ cuts x h c a, i ≤ l) →
    ∀ B, Bs[(cuts x h c a).ncard]? = some B → ∀ e, (callerTrace x c)[l]? = some e → ∀ y ∈ e.after.disk.cell, Nigh (K B) δ (f y)
  tip : ∀ a w Bs c, (a,w,Bs) ∈ h → descendCaller x d a = some c → ∀ l ∈ cuts x h c a, ∀ B, Bs[(cuts x h c a ∩ Iio l).ncard]? = some B →
    ∀ z, stateAt x c l = some z → ∀ y ∈ activeEdgeTrace z, Nigh (K B) δ (f y)
  turn : ∀ a w Bs c, (a,w,Bs) ∈ h → descendCaller x d a = some c → ∀ l ∈ cuts x h c a, ∀ z, stateAt x c l = some z →
    P490.Turn z.disk.filling (fun b => sideOrigin _ (z.disk.dart b))

variable {c : FanCaller (ST1.representative x.1.1)}

theorem state_zero {z} (h : stateAt x c 0 = some z) : z.disk = c.disk := by
  unfold stateAt at h
  rw [ite_eq_left rfl] at h
  obtain ⟨t, -, rfl⟩ := Option.map_eq_some_iff.1 h
  rfl

theorem state_succ {l : ℕ} {e} (h : (callerTrace x c)[l]? = some e) : stateAt x c (l+1) = some e.after := by
  unfold stateAt
  rw [ite_eq_right (Nat.succ_ne_zero l), Nat.add_sub_cancel, h]; rfl

theorem sides_anti (hx : P872.Exact c.disk) {m i : ℕ} (hmi : m ≤ i) {s} : ∀ {e e'}, (callerTrace x c)[m]? = some e → (callerTrace x c)[i]? = some e' →
    s ∈ e'.after.disk.sides → s ∈ e.after.disk.sides := by
  induction i, hmi using Nat.le_induction with
  | base => intro e e' h1 h2 h3; cases h1.symm.trans h2; exact h3
  | succ i hi ih =>
    intro e e' h1 h2 h3
    have hl := (List.getElem?_eq_some_iff.1 h2).1
    have h4 : (callerTrace x c)[i]? = some _ := List.getElem?_eq_getElem (by omega)
    refine ih h1 h4 ?_
    obtain ⟨z, hz, hz'⟩ := P2141.state_before h2
    cases (state_succ h4).symm.trans hz
    obtain ⟨a, ha⟩ := P2141.mem_sides.1 h3
    obtain ⟨b, hb⟩ := (P913.event_split (P872.callerTrace_step hx h2 hz').1).2.1 ⟨a, ha⟩
    exact P2141.mem_sides.2 ⟨b, hb⟩

/-- **Every side is near the set of its ball.** -/
theorem at_near {h : Table} {d : FanCaller (ST1.representative x.1.1)} (H : P2141.Ready x h d) {f : ST1.FlagSphere (ST1.representative x.1.1).1.val → ST3.Sphere}
    {K : RationalBall → Set ST3.Sphere} {δ η : ℝ} (hη : 0 ≤ η) (C : Close x h d f K δ)
    (hf : ∀ u p q, dist (f (ST1.flagInclusion _ u p)) (f (ST1.flagInclusion _ u q)) < η) {N : ℕ} (hN : ∀ r ∈ h, r.1.length ≤ N) (n : ℕ) :
    ∀ a c, descendCaller x d a = some c → ∀ s B, At x h n c a s B → ∀ y ∈ tutteSideTrace _ s, Nigh (K B) (δ + 6 * η * (N - a.length : ℕ)) (f y) := by
  induction n with
  | zero => intro a c hc s B hB; exact hB.elim
  | succ n ih =>
    intro a c hc s B hB y hy
    obtain ⟨w, Bs, hr, hB⟩ := hB
    obtain ⟨c', hc', hx, hfin, -⟩ := H.row a w Bs hr
    cases hc.symm.trans hc'
    have up : ∀ {p}, Nigh (K B) δ p → Nigh (K B) (δ + 6 * η * (N - a.length : ℕ)) p := fun ⟨q, h1, h2⟩ =>
      ⟨q, h1, h2.trans_le (le_add_of_nonneg_right (by positivity))⟩
    have cut_step : ∀ l ∈ cuts x h c a, ∃ e, (callerTrace x c)[l]? = some e := fun l hl => by
      obtain ⟨i, w', Bs', hr', hstep⟩ := hl
      obtain ⟨l', e, h1, he, -⟩ := H.kid a i w' Bs' c hr' hc
      cases hstep.symm.trans h1
      exact ⟨e, he⟩
    rcases hB with ⟨hB, hstay⟩ | ⟨l, hl, hB, hstay, hz⟩ | ⟨i, w', Bs', l, z, e, s', hr', hstep, hz, he, hs, hB⟩
    · -- the side stays
      refine up ?_
      rcases (cuts x h c a).eq_empty_or_nonempty with h0 | hne
      · exact C.whole a w Bs c hr hc h0 B hB y (side_cell (hstay 0).1 hy)
      · obtain ⟨l, hl, hmax⟩ := exists_max_image (cuts x h c a) id hfin hne
        obtain ⟨e, he⟩ := cut_step l hl
        exact C.rest a w Bs c hr hc l hl hmax B hB e he y (side_cell ((hstay (l+1)).2 l hl (Nat.lt_succ_self l) e he) hy)
    · -- the side is taken off before the step l, or glued by it
      refine up ?_
      obtain ⟨e, he⟩ := cut_step l hl
      obtain ⟨z, hz1, hz2⟩ := P2141.state_before he
      obtain ⟨hv, hzx⟩ := P872.callerTrace_step hx he hz2
      rcases hz z hz1 with hgone | ⟨e', he', hg⟩
      swap
      · cases he.symm.trans he'
        exact C.tip a w Bs c hr hc l hl B hB z hz1 y (glued_sub hzx hv hg hy)
      have hl0 : l ≠ 0 := by
        rintro rfl
        rw [state_zero hz1] at hgone
        exact hgone hstay.1
      obtain ⟨l, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hl0
      have hlt := (List.getElem?_eq_some_iff.1 he).1
      have get : ∀ m, m < l + 1 → ∃ e, (callerTrace x c)[m]? = some e := fun m hm => ⟨_, List.getElem?_eq_getElem (by omega)⟩
      have hex : ∃ m : ℕ, ∃ e : PeelEvent (ST1.representative x.1.1), (callerTrace x c)[m]? = some e ∧ s ∉ e.after.disk.sides := by
        obtain ⟨e₁, h1⟩ := get l (Nat.lt_succ_self l)
        cases (state_succ h1).symm.trans hz1
        exact ⟨l, e₁, h1, hgone⟩
      obtain ⟨e₁, h1, h2⟩ := Nat.find_spec hex
      have hm : Nat.find hex ≤ l := by
        obtain ⟨e₁, h1⟩ := get l (Nat.lt_succ_self l)
        cases (state_succ h1).symm.trans hz1
        exact Nat.find_min' hex ⟨e₁, h1, hgone⟩
      have hmin : ∀ i < Nat.find hex, ∀ e, (callerTrace x c)[i]? = some e → s ∈ e.after.disk.sides := fun i hi e he => by
        by_contra h3; exact Nat.find_min hex hi ⟨e, he, h3⟩
      revert h1 hm hmin
      generalize Nat.find hex = m
      intro h1 hm hmin
      have hmc : m ∉ cuts x h c a := fun h3 => h2 (hstay.2 m h3 (by omega) e₁ h1)
      have hset : cuts x h c a ∩ Iio (l+1) = cuts x h c a ∩ Iio m := by
        ext i
        refine and_congr_right fun hi => ⟨fun h3 => ?_, fun h3 => by have h3 : i < m := h3; exact (show i < l + 1 by omega)⟩
        by_contra h4
        obtain ⟨e₂, h5⟩ := cut_step i hi
        exact h2 (sides_anti hx (not_lt.1 h4) h1 h5 (hstay.2 i hi h3 e₂ h5))
      obtain ⟨z', hz3, -⟩ := P2141.state_before h1
      have hsz : s ∈ z'.disk.sides := by
        cases m with
        | zero => rw [state_zero hz3]; exact hstay.1
        | succ m =>
          obtain ⟨e₂, h5⟩ := get m (by omega)
          cases (state_succ h5).symm.trans hz3
          exact hmin m (Nat.lt_succ_self m) e₂ h5
      rw [hset] at hB
      exact C.step a w Bs c hr hc m e₁ z' h1 hz3 hmc B hB s hsz h2 y hy
    · -- the side lies in the disk of a listed step, or on its ring
      obtain ⟨l', e', h1, he', hp, hd⟩ := H.kid a i w' Bs' c hr' hc
      cases hstep.symm.trans h1
      cases he.symm.trans he'
      have hlen : a.length + 1 ≤ N := by simpa using hN _ hr'
      have hih := ih (a ++ [i]) _ hd s' B hB
      have e1 : (6 * η * (N - (a ++ [i]).length : ℕ)) + 6 * η = 6 * η * (N - a.length : ℕ) := by
        have : N - a.length = (N - (a ++ [i]).length) + 1 := by simp only [List.length_append, List.length_singleton]; omega
        rw [this]; push_cast; ring
      rcases hs with ⟨rfl, -⟩ | hs
      · obtain ⟨q, h2, h3⟩ := hih y hy
        exact ⟨q, h2, h3.trans_le (by linarith)⟩
      · obtain ⟨z', hz1, hz2⟩ := P2141.state_before he
        cases hz.symm.trans hz1
        obtain ⟨hv, hzx⟩ := P872.callerTrace_step hx he hz2
        have hy' := P506.sideOrigin_mem_trace _ s'
        obtain ⟨q, h2, h3⟩ := hih _ hy'
        have h4 := mate_near hzx (C.turn a w Bs c hr hc l ⟨i, w', Bs', hr', hstep⟩ z hz) hf hs hy hy'
        refine ⟨q, h2, ?_⟩
        have := dist_triangle (f y) (f (sideOrigin _ s')) q
        linarith

end CriticalFK.P2142
#print axioms CriticalFK.P2142.at_near
