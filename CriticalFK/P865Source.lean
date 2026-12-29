import CriticalFK.P865Births

/-! P865: `Chains`, `Names`, `Links` give `Births`. -/
noncomputable section
open Set
open scoped Classical
namespace CriticalFK.P865
open I01 S03 P873 P872

theorem occurs_terminal {q : MosaicRequests} {a n : S12.Address} {i : ℕ} {t : MosaicTime}
    (h : q[i]? = some (MosaicRequest.terminal a t)) (hu : Under n a) : Occurs q n :=
  ⟨_, List.mem_of_getElem? h, fun ⟨_, _, h⟩ => (by cases h), hu⟩

theorem births_of {c : FiniteChartCode} (hC : Chains c) (hN : Names c) (hL : Links c) : Births c := by
  intro i a t hi
  by_cases hex : ∃ x P m, c.Realized x P m
  swap
  · exact ⟨.blue, fun x P m h => (hex ⟨x, P, m, h⟩).elim⟩
  obtain ⟨x0, P0, m0, h0⟩ := hex
  rcases child_cases a with rfl | rfl | ⟨n, s, rfl⟩
  · exact ⟨.blue, fun _ _ _ _ => rfl⟩
  · exact ⟨.red, fun _ _ _ _ => rfl⟩
  obtain ⟨S, J, hS⟩ := hC n (occurs_terminal hi (.single ⟨s, rfl⟩))
  have term : ∀ s', Occurs (reqs c) (child n s') → ∃ (i : ℕ) (t : MosaicTime),
      (reqs c)[i]? = some (MosaicRequest.terminal (child n s') t) := by
    intro s' h
    obtain ⟨_, _, i, t, h, -⟩ := hC _ h
    exact ⟨i, t, h⟩
  -- the birth on one realization
  have born : ∀ x P m, c.Realized x P m → ∀ s', Occurs (reqs c) (child n s') → ∃ (d : _) (f : Bool) (κ : ℚ) (r l : ℕ)
      (e : PeelEvent (ST1.representative x.2.1.1.1)), mosaicCaller x (child n s') = some d ∧
      Encodable.decode (α := Bool × ℚ × ℕ) s' = some (f, κ, r) ∧ (mosaicTrace x n)[l]? = some e ∧
      d.disk = e.child ∧ (match e.step with | .bridge _ _ => f = false | .face _ _ => f = true) ∧
      nameDarts x (child n s') = range e.child.dart ∧ (range e.child.dart).Nonempty ∧
      range e.child.dart ⊆ At x n l ∧ ∃ j ∈ J, firstAt x P m (reqs c) j = l := by
    intro x P m hR s' hs'
    have A : Adm x P (reqs c) m := adm_of hR.1
    obtain ⟨i', t', hi'⟩ := term s' hs'
    obtain ⟨d, hd, hne, hsub⟩ := A.darts hi'
    obtain ⟨f, κ, r, l, e, h1, -, h3, h4, h5⟩ := child_data hd
    obtain ⟨c', hc', -⟩ := under_some (.single ⟨_, rfl⟩) hd
    have hnd : nameDarts x (child n s') = range e.child.dart := by rw [nameDarts_eq hd, h4]
    have hat := child_at hc' h3
    exact ⟨d, f, κ, r, l, e, hd, h1, h3, h4, h5, hnd, hnd ▸ hne.mono hsub, hat, birth_step A hi' hS (hnd ▸ hat)⟩
  have hocc : Occurs (reqs c) (child n s) := occurs_terminal hi .refl
  obtain ⟨d0, f, κ0, r0, l0, e0, hd0, hs, -⟩ := born x0 P0 m0 h0 s hocc
  cases f with
  | false =>
    obtain ⟨κ, ranks, hnd, hlen, hiff⟩ := hN n S J hS
    obtain ⟨ρ, hρ, rfl⟩ := (hiff s).mp ⟨⟨_, _, hs⟩, hocc⟩
    have hcard : ∀ {x P m}, Adm x P (reqs c) m → ranks.toFinset.card = (bridgesOf (reqs c) J).card := by
      intro x P m A
      obtain ⟨i0, t0, -, hch⟩ := id hS
      rw [bridgesOf, List.toFinset_card_of_nodup hnd, hlen,
        List.toFinset_card_of_nodup ((first_inj A.toFine hch).2.2.1.filter _)]
    have hterm : ∀ ρ ∈ ranks.toFinset, ∃ (i : ℕ) (t : MosaicTime),
        (reqs c)[i]? = some (MosaicRequest.terminal (child n (kid false κ ρ)) t) :=
      fun ρ h => term _ ((hiff _).mpr ⟨ρ, List.mem_toFinset.mp h, rfl⟩).2
    have A0 : Adm x0 P0 (reqs c) m0 := adm_of h0.1
    obtain ⟨j, hj, -, hplace⟩ := bridge_place A0 hS (hcard A0) hterm (List.mem_toFinset.mpr hρ) hd0
    refine ⟨.bridge j, fun x P m hR => ?_⟩
    have A : Adm x P (reqs c) m := adm_of hR.1
    obtain ⟨d, -, -, -, -, -, hd, -⟩ := born x P m hR _ hocc
    obtain ⟨j', hj', ⟨e, he, hde⟩, hplace'⟩ := bridge_place A hS (hcard A) hterm (List.mem_toFinset.mpr hρ) hd
    obtain ⟨i0, t0, -, hch⟩ := id hS
    have hB : ∀ j ∈ bridgesOf (reqs c) J, j ∈ J := fun j hj => (List.mem_filter.mp (List.mem_toFinset.mp hj)).1
    obtain rfl : j = j' := place_unique ((first_inj A.toFine hch).2.1.mono fun j hj => hB j hj) hj hj'
      (hplace.trans hplace'.symm)
    obtain ⟨r', hr', hju, ha⟩ := (chain_ledger A.toFine hch).2.2.2.2.1 j (hB j hj)
    have hb := (List.mem_filter.mp (List.mem_toFinset.mp hj)).2
    simp only [hr', Option.map_some, Option.getD_some] at hb
    cases r' with
    | bridge n' ε =>
      obtain rfl : n' = n := ha
      obtain ⟨e', _, _, h1, -, -, h2⟩ := bridge_kind (A.valid j _ hr')
      rw [firstAt_eq hr'] at he
      obtain rfl := Option.some.inj (he.symm.trans h2)
      exact ⟨d, n', ε, _, e, hd, hr', by simp only [pieceAt, hr', Option.map_some], h1, he, hde⟩
    | _ => cases hb
  | true =>
    let T := (rings (reqs c) n).filter fun i => ∃ s', Touches c i (child n s')
    have hL' : ∀ i ∈ T, ∃ s', Touches c i (child n s') := fun i hi => (Finset.mem_filter.mp hi).2
    have hT : ∀ i ∈ T, i ∈ rings (reqs c) n := fun i hi => (Finset.mem_filter.mp hi).1
    choose! σ hσ using hL'
    refine ⟨.ring (T.filter fun i => σ i = s), fun x P m hR => ?_⟩
    have A : Adm x P (reqs c) m := adm_of hR.1
    obtain ⟨d, f, κ, r, l, e, hd, h1, he, hde, hk, hnd, hne, hat, j, hj, hjl⟩ := born x P m hR _ hocc
    obtain ⟨rfl, -, -⟩ : f = true ∧ κ = κ0 ∧ r = r0 := by simpa using h1.symm.trans hs
    obtain ⟨c', hc', -⟩ := under_some (.single ⟨_, rfl⟩) hd
    obtain ⟨side, runs, hsr⟩ : ∃ side runs, e.step = .face side runs := by
      cases hs' : e.step with
      | bridge _ _ => rw [hs'] at hk; cases hk
      | face a b => exact ⟨a, b, rfl⟩
    have hiff : ∀ i ∈ T, σ i = s ↔ firstAt x P m (reqs c) i = l := by
      intro i hi
      obtain ⟨r', h1, h2, h3⟩ := mem_rings.mp (hT i hi)
      obtain ⟨i', r'', y, k1, k2, k3, k4⟩ := hσ i hi
      have touch : ∀ {l'}, nameDarts x (child n (σ i)) ⊆ At x n l' → firstAt x P m (reqs c) i = l' :=
        fun hl' => touch_step A h1 h2 h3 ⟨i', r'', y, k1, k2, k3, k4 x P m hR⟩ hl'
      constructor
      · intro h
        exact touch (by rw [h, hnd]; exact hat)
      · intro h
        by_contra hn
        have hocc' : Occurs (reqs c) (child n (σ i)) := ⟨r'', List.mem_of_getElem? k1, k2, k3⟩
        obtain ⟨d', f', κ', r1, l', e', hd', -, he', -, -, hnd', hne', hat', -⟩ := born x P m hR _ hocc'
        obtain rfl : l' = l := (touch (by rw [hnd']; exact hat')).symm.trans h
        obtain rfl := Option.some.inj (he.symm.trans he')
        have := child_apart A.unique hn hocc' hocc hd' hd
        rw [hnd, hnd'] at this
        obtain ⟨y, hy⟩ := hne
        exact Set.disjoint_left.mp this hy hy
    refine ⟨d, n, l, e, side, runs, hd, he, hsr, hde, ?_, fun i hi => ?_, fun i hi hn => ?_⟩
    · obtain ⟨i0, t0, -, hch⟩ := id hS
      obtain ⟨r', hr', hju, ha⟩ := (chain_ledger A.toFine hch).2.2.2.2.1 j hj
      refine ⟨j, mem_rings.mpr ⟨r', hr', ?_, ha⟩, hjl⟩
      rcases jump_kind A hr' hju ha (by rw [hjl]; exact he) with ⟨⟨_, _, h⟩, -⟩ | ⟨-, -, h⟩
      · rw [hsr] at h; cases h
      · exact h
    · obtain ⟨h1, h2⟩ := Finset.mem_filter.mp hi
      exact Finset.mem_filter.mpr ⟨hT i h1, (hiff i h1).mp h2⟩
    · obtain ⟨h1, h2⟩ := Finset.mem_filter.mp hi
      obtain ⟨r', k1, k2, k3⟩ := mem_rings.mp h1
      rcases hL i r' k1 k2 with h | h
      · rw [k3] at h
        have hiT : i ∈ T := Finset.mem_filter.mpr ⟨h1, h⟩
        exact (hn (Finset.mem_filter.mpr ⟨hiT, (hiff i hiT).mpr h2⟩)).elim
      · exact h x P m hR

end CriticalFK.P865
