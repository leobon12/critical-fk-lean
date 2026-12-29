import CriticalFK.P1647Jump

/-! P1345: **the transported values are readings.** As `P1647.transport_fixed`, but the result keeps the values: from some size on the list of the values
in the chosen orientation is the list of finitely many fixed readings. -/
noncomputable section
open Set MeasureTheory Filter Topology
open scoped Classical ENNReal NNReal
namespace CriticalFK.P1345
open I01 S08 P799 P961 P965 P1645 P1647 P872 P865 P1514
open P873 (IsCentral)

/-- From some size on: one orientation, and as values the readings of a fixed list. -/
def ValsIn (K : (ℕ → ℤ) → Prop) (S T : ℕ → List (ℕ × ℕ)) : Prop :=
  ∃ (rev : Bool) (V : List (ℕ → ℤ)), (∀ y ∈ V, K y) ∧ ∀ᶠ j in atTop, transportReversed (S j) (T j) = rev ∧ transportValues (S j) (T j) rev = V.map (· j)

section arcs
variable {K : (ℕ → ℤ) → Prop} (C : Cls K)
include C

theorem arcs_vals {A : Type} [Finite A] {σ : ℤ} (hσ : σ = 1 ∨ σ = -1) {lo hi c : A → ℕ → ℤ} {S T : ℕ → List (ℕ × ℕ)}
    (hS : ∀ᶠ j in atTop, (S j).Pairwise fun a b => a.2 < b.2)
    (hT : ∀ᶠ j in atTop, ∀ v b b', (v, b) ∈ T j → (v, b') ∈ T j → b = b')
    (hr : ∀ᶠ j in atTop, ∀ d b : ℤ, (∃ (v d' b' : ℕ), (v, d') ∈ S j ∧ (v, b') ∈ T j ∧ (d' : ℤ) = d ∧ (b' : ℤ) = b) ↔
      ∃ i, lo i j ≤ d ∧ d < hi i j ∧ b = c i j + σ * d)
    (k1 : ∀ i, K (lo i)) (k2 : ∀ i, K (hi i)) (k3 : ∀ i, K (c i)) (k4 : ∀ i, K fun j => c i j + 2 * σ * lo i j) : ValsIn K S T := by
  have h1 := fun i => C.sharp (C.sub (k1 i) (k2 i))
  have h2 := fun i k => C.sharp (C.sub (k3 i) (k3 k))
  have h3 := fun i k => C.sharp (C.sub (k2 i) (k2 k))
  have h4 := fun i => C.sharp (k3 i)
  have h5 := fun i k => C.sharp (C.sub (k4 i) (k4 k))
  have h6 := fun i => C.sharp (k4 i)
  have h7 := fun i k => C.sharp (C.sub (k1 i) (k1 k))
  -- the values in the orientation with the factor `τ`
  let T' : ℕ → List (ℕ × ℕ) := fun j => if ∀ v b b', (v, b) ∈ T j → (v, b') ∈ T j → b = b' then T j else []
  have hT' : ∀ j v b b', (v, b) ∈ T' j → (v, b') ∈ T' j → b = b' := by
    intro j; simp only [T']; split_ifs with h
    · exact h
    · intro v b b' h; simp at h
  have eT : ∀ᶠ j in atTop, T' j = T j := hT.mono fun j hj => by simp only [T']; rw [ite_eq_left hj]
  let g : ℤ → ℕ → ℕ × ℕ → List ℤ := fun τ j a => ((T' j).filter fun b => b.1 = a.1).map fun b => (b.2 : ℤ) - τ * (a.2 : ℤ)
  have hg : ∀ τ j a, ∀ z ∈ g τ j a, ∀ z' ∈ g τ j a, z = z' := by
    intro τ j a z hz z' hz'
    obtain ⟨b, hb, rfl⟩ := List.mem_map.1 hz
    obtain ⟨b', hb', rfl⟩ := List.mem_map.1 hz'
    obtain ⟨k1, k2⟩ := List.mem_filter.1 hb
    obtain ⟨k3, k4⟩ := List.mem_filter.1 hb'
    have k2 := of_decide_eq_true k2
    have k4 := of_decide_eq_true k4
    rw [hT' j a.1 b.2 b'.2 (k2 ▸ k1) (k4 ▸ k3)]
  have hV : ∀ᶠ j in atTop, ∀ rev, transportValues (S j) (T j) rev = ((S j).flatMap (g (if rev then -1 else 1) j)).dedup :=
    eT.mono fun j hj rev => by simp only [g, hj]; rfl
  have hv : ∀ τ : ℤ, ∀ᶠ j in atTop, ∀ (d : ℕ) z, (∃ a ∈ S j, a.2 = d ∧ z ∈ g τ j a) ↔
      ∃ i, lo i j ≤ d ∧ (d : ℤ) < hi i j ∧ z = c i j + σ * d - τ * d := by
    intro τ
    filter_upwards [hr, eT] with j hj eT d z
    constructor
    · rintro ⟨⟨v, d'⟩, ha, rfl, hz⟩
      obtain ⟨b, hb, rfl⟩ := List.mem_map.1 hz
      obtain ⟨k1, k2⟩ := List.mem_filter.1 hb
      have k2 := of_decide_eq_true k2
      rw [eT] at k1
      obtain ⟨i, q1, q2, q3⟩ := (hj d' b.2).1 ⟨v, d', b.2, ha, by rw [← show b.1 = v from k2]; exact k1, rfl, rfl⟩
      exact ⟨i, q1, q2, by rw [q3]⟩
    · rintro ⟨i, q1, q2, rfl⟩
      obtain ⟨v, d', b', k1, k2, k3, k4⟩ := (hj d _).2 ⟨i, q1, q2, rfl⟩
      obtain rfl : d' = d := by exact_mod_cast k3
      refine ⟨_, k1, rfl, List.mem_map.2 ⟨(v, b'), List.mem_filter.2 ⟨eT ▸ k2, by simp⟩, ?_⟩⟩
      simp only [k4]
  have hlo : ∀ᶠ j in atTop, ∀ i, lo i j < hi i j → 0 ≤ lo i j := hr.mono fun j hj i hi' => by
    obtain ⟨v, d', b', -, -, k, -⟩ := (hj (lo i j) _).2 ⟨i, le_rfl, hi', rfl⟩
    omega
  -- the good orientation
  have hp := pat_fixed h1 h2 h3 h4
  obtain ⟨L, hL⟩ := values_fixed (S := S) (g := g σ) hp
    (by filter_upwards [hv σ, hlo] with j q1 q2
        exact ⟨fun d z => (q1 d z).trans (exists_congr fun i => by rw [add_sub_cancel_right]), q2⟩) hS (hg σ)
  -- the other orientation
  have other : (∃ V : List (ℕ → ℤ), (∀ y ∈ V, K y) ∧ ∀ᶠ j in atTop, ((S j).flatMap (g (-σ) j)).dedup = V.map (· j)) ∨
      Tendsto (fun j => ((S j).flatMap (g (-σ) j)).dedup.length) atTop atTop := by
    by_cases hb : ∃ i, Tendsto (fun j => lo i j - hi i j) atTop atBot
    · right
      obtain ⟨i, hi'⟩ := hb
      refine tendsto_atTop.2 fun n => ?_
      filter_upwards [hi'.eventually_le_atBot (-(n : ℤ)), hv (-σ), hlo] with j q1 q2 q3
      rcases Nat.eq_zero_or_pos n with rfl | hn
      · exact Nat.zero_le _
      have q4 := q3 i (by omega)
      let f : ℕ → ℤ := fun k => c i j + σ * (lo i j + k) - (-σ) * (lo i j + k)
      have hf : (List.range n).map f ⊆ ((S j).flatMap (g (-σ) j)).dedup := by
        intro z hz
        obtain ⟨k, hk, rfl⟩ := List.mem_map.1 hz
        have hk := List.mem_range.1 hk
        obtain ⟨a, ha, -, hz⟩ := (q2 (lo i j + k).toNat (f k)).2 ⟨i, by omega, by omega, by
          rw [Int.toNat_of_nonneg (by omega)]⟩
        exact List.mem_dedup.2 (List.mem_flatMap.2 ⟨a, ha, hz⟩)
      have hn' : ((List.range n).map f).Nodup := by
        refine List.Nodup.map (fun k k' h => ?_) List.nodup_range
        simp only [f] at h
        rcases hσ with rfl | rfl <;> omega
      simpa using (List.subperm_of_subset hn' hf).length_le
    · left
      push Not at hb
      have hN : ∀ i, Fixed fun j => (hi i j - lo i j).toNat := fun i => by
        rcases h1 i with h | h | h
        · exact (h.map fun z => (-z).toNat).of_eventually (.of_forall fun j => by simp)
        · exact ⟨0, (h.eventually_ge_atTop 0).mono fun j hj => by show (hi i j - lo i j).toNat = 0; omega⟩
        · exact (hb i h).elim
      choose N hN using hN
      let B := Σ i, Fin (N i)
      have : Finite B := inferInstance
      let lo' : B → ℕ → ℤ := fun q j => lo q.1 j + (q.2 : ℕ)
      let hi'' : B → ℕ → ℤ := fun q j => lo q.1 j + (q.2 : ℕ) + 1
      let c' : B → ℕ → ℤ := fun q j => c q.1 j + 2 * σ * lo q.1 j + 2 * σ * (q.2 : ℕ)
      have hp' : Fixed fun j => pat (lo' · j) (hi'' · j) (c' · j) := by
        refine pat_fixed (fun q => ?_) (fun q r => ?_) (fun q r => ?_) fun q => ?_
        · exact .inl ⟨-1, .of_forall fun j => by simp only [lo', hi'']; ring⟩
        · convert sharp_add_const (h5 q.1 r.1) (2 * σ * (q.2 : ℕ) - 2 * σ * (r.2 : ℕ)) using 2 with j
          simp only [c']; ring
        · convert sharp_add_const (h7 q.1 r.1) ((q.2 : ℕ) - (r.2 : ℕ)) using 2 with j
          simp only [hi'']; ring
        · exact sharp_add_const (h6 q.1) (2 * σ * (q.2 : ℕ))
      obtain ⟨L', hL'⟩ := values_fixed (S := S) (g := g (-σ)) hp' (by
        filter_upwards [hv (-σ), hlo, eventually_all.2 hN] with j q1 q2 q3
        refine ⟨fun d z => (q1 d z).trans ⟨?_, ?_⟩, ?_⟩
        · rintro ⟨i, k1, k2, rfl⟩
          have k3 : (hi i j - lo i j).toNat = N i := q3 i
          refine ⟨⟨i, ⟨(d - lo i j).toNat, by omega⟩⟩, ?_, ?_, ?_⟩
          · simp only [lo']; omega
          · simp only [hi'']; omega
          · have : (((d - lo i j).toNat : ℕ) : ℤ) = d - lo i j := Int.toNat_of_nonneg (by omega)
            simp only [c', this]; ring
        · rintro ⟨⟨i, k, hk⟩, k1, k2, rfl⟩
          have k3 : (hi i j - lo i j).toNat = N i := q3 i
          simp only [lo', hi''] at k1 k2
          refine ⟨i, by omega, by omega, ?_⟩
          have : (d : ℤ) = lo i j + k := by omega
          simp only [c', this]; ring
        · rintro ⟨i, k, hk⟩ -
          have k3 : (hi i j - lo i j).toNat = N i := q3 i
          have := q2 i (by omega)
          simp only [lo']; omega) hS (hg (-σ))
      refine ⟨L'.map c', fun y hy => ?_, hL'.mono fun j hj => by rw [hj, List.map_map]; rfl⟩
      obtain ⟨q, -, rfl⟩ := List.mem_map.1 hy
      exact C.congr (C.addc (k4 q.1) (2 * σ * (q.2 : ℕ))) (.of_forall fun j => rfl)
  have e1 : ∀ᶠ j in atTop, transportValues (S j) (T j) (decide (σ = -1)) = L.map (c · j) := by
    filter_upwards [hV, hL] with j q1 q2
    rw [q1, ← q2]
    rcases hσ with rfl | rfl <;> simp
  have e2 : ∀ᶠ j in atTop, transportValues (S j) (T j) (decide (σ = 1)) = ((S j).flatMap (g (-σ) j)).dedup := by
    filter_upwards [hV] with j q1
    rw [q1]
    rcases hσ with rfl | rfl <;> simp
  have hrev : ∀ j, transportReversed (S j) (T j) =
      decide ((transportValues (S j) (T j) true).length < (transportValues (S j) (T j) false).length) := fun j => rfl
  have kc : ∀ y ∈ L.map c, K y := fun y hy => by obtain ⟨i, -, rfl⟩ := List.mem_map.1 hy; exact k3 i
  have e1' : ∀ᶠ j in atTop, transportValues (S j) (T j) (decide (σ = -1)) = (L.map c).map (· j) := e1.mono fun j hj => by rw [hj, List.map_map]; rfl
  rcases other with ⟨V, hV0, hV1⟩ | hinf
  · have e2' : ∀ᶠ j in atTop, transportValues (S j) (T j) (decide (σ = 1)) = V.map (· j) := by filter_upwards [e2, hV1] with j a b; rw [a, b]
    have f1 : ∀ rev : Bool, ∃ W : List (ℕ → ℤ), (∀ y ∈ W, K y) ∧ ∀ᶠ j in atTop, transportValues (S j) (T j) rev = W.map (· j) := by
      intro rev
      rcases hσ with rfl | rfl <;> cases rev
      exacts [⟨_, kc, by simpa using e1'⟩, ⟨_, hV0, by simpa using e2'⟩, ⟨_, hV0, by simpa using e2'⟩, ⟨_, kc, by simpa using e1'⟩]
    obtain ⟨W, w1, w2⟩ := f1 true
    obtain ⟨W', w3, w4⟩ := f1 false
    obtain ⟨W2, w5, w6⟩ := f1 (decide (W.length < W'.length))
    refine ⟨decide (W.length < W'.length), W2, w5, ?_⟩
    filter_upwards [w2, w4, w6] with j a b d
    exact ⟨by rw [hrev, a, b]; simp, d⟩
  · refine ⟨decide (σ = -1), L.map c, kc, ?_⟩
    filter_upwards [e1, e1', e2, hinf.eventually_gt_atTop L.length] with j q1 q1' q2 q4
    have q5 := congrArg List.length q1
    rw [List.length_map] at q5
    rw [← q2] at q4
    refine ⟨?_, q1'⟩
    rw [hrev]
    rcases hσ with rfl | rfl <;> simp at q4 q5 ⊢ <;> omega

/-- **Arcs give values which are readings.** -/
theorem _root_.CriticalFK.P1647.Arcs3.vals {σ : ℤ} (hσ : σ = 1 ∨ σ = -1) {S T : ℕ → List (ℕ × ℕ)}
    (hS : ∀ᶠ j in atTop, (S j).Pairwise fun a b => a.2 < b.2)
    (hT : ∀ᶠ j in atTop, ∀ v b b', (v, b) ∈ T j → (v, b') ∈ T j → b = b')
    (h : Arcs3 K σ fun j d b => ∃ (v d' b' : ℕ), (v, d') ∈ S j ∧ (v, b') ∈ T j ∧ (d' : ℤ) = d ∧ (b' : ℤ) = b) :
    ValsIn K S T := by
  obtain ⟨L, h1, h2⟩ := h
  have k1 : ∀ i : Fin L.length, K L[i].1 := fun i => (h1 _ (List.getElem_mem _)).1
  have k2 : ∀ i : Fin L.length, K L[i].2.1 := fun i => (h1 _ (List.getElem_mem _)).2.1
  have k3 : ∀ i : Fin L.length, K L[i].2.2 := fun i => (h1 _ (List.getElem_mem _)).2.2
  have k4 : ∀ i : Fin L.length, K fun j => L[i].2.2 j + 2 * σ * L[i].1 j := fun i =>
    C.congr (C.add (C.add (k3 i) (C.sgn (k1 i) hσ)) (C.sgn (k1 i) hσ)) (.of_forall fun j => by ring)
  refine arcs_vals C (A := Fin L.length) hσ (lo := fun i => L[i].1) (hi := fun i => L[i].2.1) (c := fun i => L[i].2.2) hS hT ?_ k1 k2 k3 k4
  filter_upwards [h2] with j hj d b
  rw [hj]
  constructor
  · rintro ⟨a, ha, h3⟩
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem ha
    exact ⟨⟨i, hi⟩, h3⟩
  · rintro ⟨i, h3⟩
    exact ⟨_, List.getElem_mem i.2, h3⟩

end arcs

theorem empty_vals {K : (ℕ → ℤ) → Prop} {S T : ℕ → List (ℕ × ℕ)} (hT : ∀ᶠ j in atTop, T j = []) : ValsIn K S T := by
  refine ⟨false, [], fun _ h => (List.not_mem_nil h).elim, hT.mono fun j hj => ?_⟩
  have h : ∀ (l : List (ℕ × ℕ)) b, transportValues l [] b = [] := fun l b => by
    unfold transportValues
    rw [List.dedup_eq_nil, List.flatMap_eq_nil_iff]
    intro a _; rfl
  simp [hj, transportReversed, h]

end CriticalFK.P1345
