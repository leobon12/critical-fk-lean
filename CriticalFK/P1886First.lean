import CriticalFK.P1801Assembly
import CriticalFK.P1801Classes
import CriticalFK.P1804Wrap
import CriticalFK.P1793Source

/-! P1886: the first rim of the common slots of a source and a consumer (`First`). It is the same caller for all common slots and all realizations; the
place there is the position in the source, up to a constant and up to one turn for the slot 0 of a ring. -/
noncomputable section
open Set
open scoped Classical
namespace CriticalFK.P1886
open I01 S08 S03 P799 P873 P872 P1649 P1514
open P865 hiding reqs
open P866 (rim rimPos sgn Steady reqs)
open P1801 (Comm Ports adr mem_comm)
open P965 (arc innerBefore rimLen sideLen)
open P1804 (strictly rim_eq dart_of_rim caller_of_rim prefix_of_under rimPos_eq st sp st_eq sp_eq)

variable {c : FiniteChartCode} {s t : BoundaryPort} {x : PalmSample} {P : ℝ} {m : MosaicMarks} {n a : S12.Address}

/-- The slot, a label of the caller which consumes it. -/
theorem comm_data (hp : Ports s t) (hx : c.Realized x P m) {y} (hy : y ∈ Comm c s t x P m) :
    ∃ r, (reqs c)[t.1]? = some r ∧ ¬ IsCentral r ∧ r.address = adr c t ∧ Occurs (reqs c) (adr c t) ∧ (∃ d, mosaicCaller x (adr c t) = some d) ∧
      Lies x (adr c t) y.1.1 ∧ (y.1.1, y.2.2) ∈ chartInterface x P c.key.requests m (t.1, false, t.2.2) ∧
      (y.1.1, y.1.2) ∈ chartInterface x P c.key.requests m (s.1, true, s.2.2) := by
  have A := adm_of hx.1
  obtain ⟨h1, h2, h3⟩ := mem_comm.1 hy
  obtain ⟨i, o, k⟩ := t
  obtain rfl : o = false := hp.consumer
  obtain ⟨i', o', k'⟩ := s
  obtain rfl : o' = true := hp.source
  obtain ⟨r, hr⟩ : ∃ r, (reqs c)[i]? = some r := ⟨_, List.getElem?_eq_getElem (P1801.port_lt h2)⟩
  have hadr : adr c (i, false, k) = r.address := by
    unfold adr; rw [show (P866.reqs c)[(i, false, k).1]? = some r from hr]; rfl
  have hnc : ¬ IsCentral r := by
    rintro ⟨_, _, rfl⟩
    rw [P1647.interface_eq x P hr] at h2; simp [MosaicPiece.inputs, P865.request_eq] at h2
  have h2' : (y.1.1, y.2.2) ∈ chartInterface x P c.key.requests m (i, false, k) := by rw [← h3]; exact h2
  obtain ⟨d1, g1, g2⟩ := outer_label A hr hnc h2'
  rw [hadr]
  exact ⟨r, hr, hnc, rfl, ⟨r, List.mem_of_getElem? hr, hnc, .refl⟩, caller_of (A.valid _ _ hr) hnc, ⟨d1, g1, g2⟩, h2', h1⟩

/-- **The first rim.** -/
structure First (c : FiniteChartCode) (s t : BoundaryPort) (a0 : S12.Address) (Z : Prop) : Prop where
  pre : a0 <+: adr c t
  read : ∀ x P m, c.Realized x P m → ∃ K : ℤ, ∀ y ∈ Comm c s t x P m, y.1.1 ∈ rim x a0 ∧ (∀ a, a <+: a0 → a ≠ a0 → y.1.1 ∉ rim x a) ∧
    rimPos x a0 y.1.1 = K + sgn s.2.2 * y.1.2 - if Z ∧ y.1.2 = 0 then rimLen x a0 else 0

/-- No common slot is on a rim. -/
def Off (c : FiniteChartCode) (s t : BoundaryPort) : Prop :=
  ∀ x P m, c.Realized x P m → ∀ y ∈ Comm c s t x P m, ∀ a, a <+: adr c t → y.1.1 ∉ rim x a

theorem Under.eq_child {s s' : ℕ} (h : Under (child n s') a) (h' : a <+: child n s) : a = child n s := by
  refine h'.eq_of_length ?_
  have := h.length.1; have := h'.length_le
  rw [child_length] at *; omega

/-- A slot which is new in `n'` meets the rim of the child of `n'` first. -/
theorem first_child {n' : S12.Address} {q : MosaicRequests} (A : Adm x P q m) (hn' : Occurs q n') (hn : Occurs q n) {l : ℕ} {z}
    (hz : mosaicState x n' l = some z) {d} (hd : d ∈ range z.disk.dart) {v : ℕ} (hdv : sideNumber d = v) (hv : v ∉ z.disk.boundary) :
    ((¬ ∃ s, Under (child n' s) n) → ∀ a, a <+: n → v ∉ rim x a) ∧
    ∀ s, Under (child n' s) n → ∀ a, a <+: child n' s → a ≠ child n' s → v ∉ rim x a := by
  refine ⟨fun h a ha hm => ?_, fun s hs a ha hne hm => ?_⟩
  · obtain ⟨s, hs⟩ := strictly A hn' hn ha hz hd hdv hv hm
    refine h ⟨s, hs.trans (P1804.under_of_prefix ha ?_)⟩
    rintro rfl
    have := hs.length.1; rw [child_length] at this; simp at this
  · obtain ⟨s', hs'⟩ := strictly A hn' hn (ha.trans (prefix_of_under hs)) hz hd hdv hv hm
    exact hne (Under.eq_child hs' ha)

theorem ring_child {n' : S12.Address} {l : ℕ} {e} (he : (mosaicTrace x n')[l]? = some e) {v : ℕ} (hv : v ∈ e.child.boundary) {s : ℕ}
    (hs : Under (child n' s) n) (hd : ∃ d, mosaicCaller x n = some d) (hL : Lies x n v) : ∃ d, mosaicCaller x (child n' s) = some d ∧ d.disk = e.child := by
  obtain ⟨c, hc⟩ := hd
  obtain ⟨d', hd', hsub⟩ := under_some hs hc
  obtain ⟨d, h1, h2⟩ := hL
  obtain ⟨d2, h3, h4⟩ := P1647.slot_of hv
  obtain rfl := P656.sideNumber_injective (h2.trans h4.symm)
  obtain ⟨e', c', hc', he', hdisk, h5, h6, -⟩ := birth_data hd'
  have hl : birthStep x n' s = l := by
    by_contra hne
    exact Set.disjoint_left.1 (at_disj hc' hne) (h6 (h5 ▸ hsub h1)) (child_at hc' he h3)
  rw [hl, he] at he'
  cases he'
  exact ⟨d', hd', hdisk⟩

/-- The slot made at the state `T` of `n'`, on the side `σ₀`, on the rim of the bridge child. -/
theorem kept_place {n' : S12.Address} {s : ℕ} (H : Alive x n') {T : ℕ} {σ₀ : F14.Side} {A : ℤ} : ∃ K : ℤ, ∀ (v : ℕ) (a : ℤ), Bd x n' T v → v ∈ rim x (child n' s) → T ≤ birthStep x n' s →
    (∀ σ g, P1649.On x n' T σ g v → σ = σ₀ ∧ (g : ℤ) = A + if σ₀ = .left then -a else a) → rimPos x (child n' s) v = K + a := by
  by_cases hex : ∃ (v : ℕ) (a : ℤ), Bd x n' T v ∧ v ∈ rim x (child n' s) ∧ T ≤ birthStep x n' s ∧
    (∀ σ g, P1649.On x n' T σ g v → σ = σ₀ ∧ (g : ℤ) = A + if σ₀ = .left then -a else a)
  swap
  · exact ⟨0, fun v a h1 h2 h3 h4 => (hex ⟨v, a, h1, h2, h3, h4⟩).elim⟩
  obtain ⟨v0, a0, h1, h2, h3, h4⟩ := hex
  obtain ⟨e, σ, k, g, he, hs, hO, -⟩ := P1804.bridge_slot H h1 h2 h3
  obtain ⟨rfl, -⟩ := h4 _ _ hO
  refine ⟨if σ = .left then (sideLen x n' (birthStep x n' s) σ : ℤ) - 1 - A else A - sideLen x n' (birthStep x n' s) σ + k, fun v a k1 k2 k3 k4 => ?_⟩
  obtain ⟨e', σ', k', g', he', hs', hO', hp⟩ := P1804.bridge_slot H k1 k2 k3
  cases he.symm.trans he'
  rw [hs] at hs'
  cases hs'
  obtain ⟨-, h5⟩ := k4 _ _ hO'
  rw [hp, h5]
  split_ifs <;> ring

/-- The common slots are made at the state `T` of `n'`. -/
def MadeAt (c : FiniteChartCode) (s t : BoundaryPort) (n' : S12.Address) (T : PalmSample → ℝ → MosaicMarks → ℕ) (σ₀ : PalmSample → ℝ → MosaicMarks → F14.Side)
    (A : PalmSample → ℝ → MosaicMarks → ℤ) : Prop :=
  ∀ x P m, c.Realized x P m → ∀ y ∈ Comm c s t x P m, Alive x n' ∧ (∃ l z, mosaicState x n' l = some z ∧ l ≤ T x P m ∧ y.1.1 ∉ z.disk.boundary) ∧ Bd x n' (T x P m) y.1.1 ∧
    ∀ σ g, P1649.On x n' (T x P m) σ g y.1.1 → σ = σ₀ x P m ∧ (g : ℤ) = A x P m + if σ₀ x P m = .left then -(sgn s.2.2 * y.1.2) else sgn s.2.2 * y.1.2

theorem first_made (hp : Ports s t) {n' : S12.Address} (hn' : Occurs (reqs c) n') {T σ₀ A} (B : MadeAt c s t n' T σ₀ A) : (∃ a0 Z, First c s t a0 Z) ∨ Off c s t := by
  have F : ∀ x P m, c.Realized x P m → ∀ y ∈ Comm c s t x P m, ((¬ ∃ s, Under (child n' s) (adr c t)) → ∀ a, a <+: adr c t → y.1.1 ∉ rim x a) ∧
      ∀ s, Under (child n' s) (adr c t) → ∀ a, a <+: child n' s → a ≠ child n' s → y.1.1 ∉ rim x a := by
    intro x P m hx y hy
    obtain ⟨H, ⟨l, z, h1, h4, h5⟩, ⟨w, h2, h6⟩, -⟩ := B x P m hx y hy
    obtain ⟨_, _, _, _, b1, _⟩ := comm_data hp hx hy
    obtain ⟨d, h7, h8⟩ := P1647.slot_of h6
    obtain ⟨c1, hc1⟩ := H.1
    exact first_child (adm_of hx.1) hn' b1 h1 ((state_anti hc1 h4 h1 h2).2 h7) h8 h5
  by_cases hs : ∃ s', Under (child n' s') (adr c t)
  swap
  · exact .inr fun x P m hx y hy => (F x P m hx y hy).1 hs
  obtain ⟨s', hs⟩ := hs
  refine .inl ⟨child n' s', False, prefix_of_under hs, fun x P m hx => ?_⟩
  by_cases hne : ∃ y, y ∈ Comm c s t x P m
  swap
  · exact ⟨0, fun y hy => (hne ⟨y, hy⟩).elim⟩
  obtain ⟨y0, hy0⟩ := hne
  obtain ⟨H, -⟩ := B x P m hx y0 hy0
  obtain ⟨K, hK⟩ := kept_place (s := s') H (T := T x P m) (σ₀ := σ₀ x P m) (A := A x P m)
  refine ⟨K, fun y hy => ?_⟩
  obtain ⟨-, -, h6, h7⟩ := B x P m hx y hy
  obtain ⟨_, _, _, _, b1, ⟨d, hd⟩, b3, _⟩ := comm_data hp hx hy
  have hr := P1793.rim_below H h6 hs hd b3
  refine ⟨hr, (F x P m hx y hy).2 _ hs, ?_⟩
  obtain ⟨d', hd', hsub⟩ := under_some hs hd
  obtain ⟨e, he, h3, -⟩ := child_rel H ⟨d', hd'⟩
  have hl : T x P m ≤ birthStep x n' s' := not_lt.1 fun h => (h3 _ (b3.imp fun _ h => ⟨hsub h.1, h.2⟩)).2 _ h h6
  rw [hK _ _ h6 hr hl h7]; simp

end CriticalFK.P1886
