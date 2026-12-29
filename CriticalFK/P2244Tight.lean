import CriticalFK.P2134

/-! P2244: late stages of a typical sample at which the listed steps of one caller are far apart (`Tight`): jumps, births and marks do not touch, except where the text says so. -/
noncomputable section
open Set Filter Topology MeasureTheory
open scoped ENNReal NNReal Classical
namespace CriticalFK.P2244
open S08 I01 S03 P873 P872 P865 P1514

/-- Jumps, births and marks of one caller do not touch. -/
structure Tight (x : PalmSample) (P : ℝ) (q : MosaicRequests) (m : MosaicMarks) : Prop where
  jump : ∀ (i : ℕ) (r : MosaicRequest), q[i]? = some r → ∀ (i' : ℕ) (r' : MosaicRequest), q[i']? = some r' → r.isJump = true → r'.isJump = true → r'.address = r.address →
    firstAt x P m q i' ≠ firstAt x P m q i + 1
  birth : ∀ (i : ℕ) (r : MosaicRequest), q[i]? = some r → ∀ s ∈ {s | Occurs q (child r.address s)}, birthStep x r.address s ≠ 0 ∧
    (r.isJump = true → birthStep x r.address s ≠ firstAt x P m q i + 1)
  zero : ∀ (i : ℕ) (r : MosaicRequest), q[i]? = some r → r.isJump = true → firstAt x P m q i ≠ 0
  mark : ∀ (i : ℕ) (r : MosaicRequest), q[i]? = some r → ∀ t ∈ {t | t ∈ r.times}, ∀ (lo hi : ℚ) (k : ℕ), t = MosaicTime.mark lo hi k →
    lo < hi → 0 ≤ mosaicTime m (MosaicTime.mark lo hi k) →
      (∀ (i' : ℕ) (r' : MosaicRequest), q[i']? = some r' → r'.isJump = true → r'.address = r.address →
        requestStep x P q m r.address t ≠ firstAt x P m q i' ∧ requestStep x P q m r.address t ≠ firstAt x P m q i' + 1) ∧
      ∀ s ∈ {s | Occurs q (child r.address s)}, birthStep x r.address s ≠ requestStep x P q m r.address t
  spread : ∀ θ θ', Cut m q θ → Cut m q θ' → 0 ≤ θ → θ < θ' → ⌊F05.peelingTime P * θ⌋₊ < ⌊F05.peelingTime P * θ'⌋₊

theorem named_addr {q : MosaicRequests} {i : ℕ} {r : MosaicRequest} (hi : q[i]? = some r) : Named q r.address := by
  by_cases h : IsCentral r
  · obtain ⟨t, u, rfl⟩ := h; exact .inl rfl
  · exact named_of_occurs (occurs_of hi h)

section limit
variable {Ω : Type} [MeasurableSpace Ω] {p : PrimaryData Ω} {ω : Ω} {h : ℕ} {m : MosaicMarks}
open P1153 P1374 P1160

local notation "Q" => mosaicRequests h

theorem spread_time {T : ℕ → ℝ} (hT : Tendsto T atTop atTop) (m : MosaicMarks) (q : MosaicRequests) :
    ∀ᶠ j in atTop, ∀ θ θ', Cut m q θ → Cut m q θ' → 0 ≤ θ → θ < θ' → ⌊T j * θ⌋₊ < ⌊T j * θ'⌋₊ := by
  have key : ∀ θ ∈ {θ | Cut m q θ}, ∀ θ' ∈ {θ | Cut m q θ}, ∀ᶠ j in atTop, 0 ≤ θ → θ < θ' → ⌊T j * θ⌋₊ < ⌊T j * θ'⌋₊ := by
    intro θ _ θ' _
    by_cases h : θ < θ'
    · filter_upwards [hT.eventually_ge_atTop (1 / (θ' - θ)), hT.eventually_ge_atTop 0] with j hj hp h0 _
      have h1 : 1 ≤ T j * (θ' - θ) := by rwa [div_le_iff₀ (sub_pos.2 h)] at hj
      have h2 : 0 ≤ T j * θ := mul_nonneg hp h0
      refine Nat.lt_of_succ_le ?_
      rw [Nat.succ_eq_add_one, ← Nat.floor_add_one h2]
      exact Nat.floor_mono (by linarith)
    · exact Eventually.of_forall fun N _ h' => (h h').elim
  have h := (cut_finite (m := m) (q := q)).eventually_all.2 fun θ hθ => (cut_finite (m := m) (q := q)).eventually_all.2 fun θ' hθ' => key θ hθ θ' hθ'
  exact h.mono fun N h θ θ' hθ hθ' => h θ hθ θ' hθ'

/-- **Late stages are tight.** -/
theorem tight_ev (H : Typ p ω m h) : ∀ᶠ j in atTop, Tight (p.finite j ω) (p.scale j) Q m := by
  have g := H.base
  have node : ∀ {i : ℕ} {r : MosaicRequest}, (Q)[i]? = some r → ∃ a v, (p.limit ω).tree a = .inr v ∧ Follows p ω r.address a := fun hi => node_of H (named_addr hi)
  have jmp : ∀ {i : ℕ} {r : MosaicRequest} {a v}, (Q)[i]? = some r → r.isJump = true → (p.limit ω).tree a = .inr v → Follows p ω r.address a →
      ∃ I τ, (G (path v) τ ≠ 0 ∧ At p ω a v I τ) ∧ ∀ᶠ j in atTop, firstAt (p.finite j ω) (p.scale j) m Q i = I j := by
    intro i r a v hi hj hv hf
    obtain ⟨I, τ, E⟩ := lab_ends H hv hf (u := .first i) ⟨r, hi, rfl, .inr (.inl hj)⟩
    exact ⟨I, τ, E.jump (.inl ⟨i, r, rfl, hi, hj⟩), E.eq⟩
  have pos : ∀ {a v I τ}, (p.limit ω).tree a = .inr v → (G (path v) τ ≠ 0 ∧ At p ω a v I τ) → ∀ᶠ j in atTop, I j ≠ 0 := by
    intro a v I τ hv hJ
    have e0 : P1374.End p ω a v (fun _ => 0) 0 := .inl ⟨G_zero _, fun j => by simp⟩
    exact (P1648.ne_jump H hv hJ.1 hJ.2 e0 (by rintro rfl; exact hJ.1 (G_zero _))).mono fun j hj => hj.1.symm
  have h1 : ∀ᶠ j in atTop, ∀ (i : ℕ) (r : MosaicRequest), (Q)[i]? = some r → ∀ (i' : ℕ) (r' : MosaicRequest), (Q)[i']? = some r' → r.isJump = true → r'.isJump = true →
      r'.address = r.address → firstAt (p.finite j ω) (p.scale j) m Q i' ≠ firstAt (p.finite j ω) (p.scale j) m Q i + 1 := by
    refine P2134.fin_ev fun i r hi => P2134.fin_ev fun i' r' hi' => ?_
    by_cases hr : r.isJump = true
    swap; · exact .of_forall fun j h => absurd h hr
    by_cases hj : r'.isJump = true
    swap; · exact .of_forall fun j _ h => absurd h hj
    by_cases ha : r'.address = r.address
    swap; · exact .of_forall fun j _ _ h => absurd h ha
    obtain ⟨a, v, hv, hf⟩ := node hi
    obtain ⟨I, τ, J, e⟩ := jmp hi hr hv hf
    obtain ⟨I', τ', J', e'⟩ := jmp hi' hj hv (ha ▸ hf)
    filter_upwards [e, e', P1683.jumps_far g hv J' J] with j k1 k2 k3 _ _ _
    rw [k1, k2]; exact k3.symm
  have h2 : ∀ᶠ j in atTop, ∀ (i : ℕ) (r : MosaicRequest), (Q)[i]? = some r → ∀ s ∈ {s | Occurs Q (child r.address s)},
      birthStep (p.finite j ω) r.address s ≠ 0 ∧
        (r.isJump = true → birthStep (p.finite j ω) r.address s ≠ firstAt (p.finite j ω) (p.scale j) m Q i + 1) := by
    refine P2134.fin_ev fun i r hi => (births_finite Q r.address).eventually_all.2 fun s hs => ?_
    obtain ⟨a, v, hv, hf⟩ := node hi
    obtain ⟨I', τ', E, -⟩ := birth_ends H hv hf hs
    have J' := E.jump (.inr ⟨s, rfl⟩)
    by_cases hr : r.isJump = true
    · obtain ⟨I, τ, J, e⟩ := jmp hi hr hv hf
      filter_upwards [e, E.eq, P1683.jumps_far g hv J' J, pos hv J'] with j k1 k2 k3 k4
      change birthStep _ _ _ = _ at k2
      rw [k1, k2]; exact ⟨k4, fun _ => k3.symm⟩
    · filter_upwards [E.eq, pos hv J'] with j k2 k4
      change birthStep _ _ _ = _ at k2
      rw [k2]; exact ⟨k4, fun h => absurd h hr⟩
  have h3 : ∀ᶠ j in atTop, ∀ (i : ℕ) (r : MosaicRequest), (Q)[i]? = some r → r.isJump = true → firstAt (p.finite j ω) (p.scale j) m Q i ≠ 0 := by
    refine P2134.fin_ev fun i r hi => ?_
    by_cases hr : r.isJump = true
    swap; · exact .of_forall fun j h => absurd h hr
    obtain ⟨a, v, hv, hf⟩ := node hi
    obtain ⟨I, τ, J, e⟩ := jmp hi hr hv hf
    filter_upwards [e, pos hv J] with j k1 k2 _
    rw [k1]; exact k2
  have h4 : ∀ᶠ j in atTop, ∀ (i : ℕ) (r : MosaicRequest), (Q)[i]? = some r → ∀ t ∈ {t | t ∈ r.times}, ∀ (lo hi : ℚ) (k : ℕ), t = MosaicTime.mark lo hi k →
      lo < hi → 0 ≤ mosaicTime m (MosaicTime.mark lo hi k) →
        (∀ (i' : ℕ) (r' : MosaicRequest), (Q)[i']? = some r' → r'.isJump = true → r'.address = r.address →
          requestStep (p.finite j ω) (p.scale j) Q m r.address t ≠ firstAt (p.finite j ω) (p.scale j) m Q i' ∧
          requestStep (p.finite j ω) (p.scale j) Q m r.address t ≠ firstAt (p.finite j ω) (p.scale j) m Q i' + 1) ∧
        ∀ s ∈ {s | Occurs Q (child r.address s)}, birthStep (p.finite j ω) r.address s ≠ requestStep (p.finite j ω) (p.scale j) Q m r.address t := by
    refine P2134.fin_ev fun i r hi => (List.finite_toSet r.times).eventually_all.2 fun t _ => ?_
    by_cases ht : ∃ (lo hi : ℚ) (k : ℕ), t = MosaicTime.mark lo hi k ∧ lo < hi ∧ 0 ≤ mosaicTime m (MosaicTime.mark lo hi k)
    swap; · exact .of_forall fun j lo hi k h1 h2 h3 => absurd ⟨lo, hi, k, h1, h2, h3⟩ ht
    obtain ⟨lo, hh, k, rfl, hlt, h0⟩ := ht
    obtain ⟨a, v, hv, hf⟩ := node hi
    have hG := (H.quiet lo hh k hlt a v hv).1
    have E' : P1374.End p ω a v (fun j => ⌊F05.peelingTime (p.scale j) * ((mosaicTime m (MosaicTime.mark lo hh k)).toNNReal : ℝ)⌋₊)
        (mosaicTime m (MosaicTime.mark lo hh k)).toNNReal := .inl ⟨hG, fun _ => rfl⟩
    have key : ∀ {I τ}, (G (path v) τ ≠ 0 ∧ At p ω a v I τ) → ∀ᶠ j in atTop, requestStep (p.finite j ω) (p.scale j) Q m r.address (.mark lo hh k) ≠ I j ∧
        requestStep (p.finite j ω) (p.scale j) Q m r.address (.mark lo hh k) ≠ I j + 1 := fun {I τ} J => by
      filter_upwards [P1648.ne_jump H hv J.1 J.2 E' (by intro h; rw [h] at hG; exact J.1 hG)] with j k2
      rw [Real.coe_toNNReal _ h0] at k2
      exact k2
    have c1 : ∀ᶠ j in atTop, ∀ (i' : ℕ) (r' : MosaicRequest), (Q)[i']? = some r' → r'.isJump = true → r'.address = r.address →
          requestStep (p.finite j ω) (p.scale j) Q m r.address (.mark lo hh k) ≠ firstAt (p.finite j ω) (p.scale j) m Q i' ∧
          requestStep (p.finite j ω) (p.scale j) Q m r.address (.mark lo hh k) ≠ firstAt (p.finite j ω) (p.scale j) m Q i' + 1 := by
      refine P2134.fin_ev fun i' r' hi' => ?_
      by_cases hj : r'.isJump = true
      swap; · exact .of_forall fun j h => absurd h hj
      by_cases ha : r'.address = r.address
      swap; · exact .of_forall fun j _ h => absurd h ha
      obtain ⟨I, τ, J, e⟩ := jmp hi' hj hv (ha ▸ hf)
      filter_upwards [e, key J] with j k1 k2 _ _
      rw [k1]; exact k2
    have c2 : ∀ᶠ j in atTop, ∀ s ∈ {s | Occurs Q (child r.address s)},
        birthStep (p.finite j ω) r.address s ≠ requestStep (p.finite j ω) (p.scale j) Q m r.address (.mark lo hh k) := by
      refine (births_finite Q r.address).eventually_all.2 fun s hs => ?_
      obtain ⟨I', τ', E, -⟩ := birth_ends H hv hf hs
      filter_upwards [E.eq, key (E.jump (.inr ⟨s, rfl⟩))] with j k1 k2
      change birthStep _ _ _ = _ at k1
      rw [k1]; exact k2.1.symm
    filter_upwards [c1, c2] with j k1 k2 lo' hi' k' _ _ _
    exact ⟨k1, k2⟩
  filter_upwards [h1, h2, h3, h4, spread_time (T_atTop g.scale) m Q] with j k1 k2 k3 k4 k5
  exact ⟨k1, k2, k3, k4, k5⟩
end limit

/-- A good realization of a code, for the order of the pieces. -/
structure Firm (c : FiniteChartCode) (x : PalmSample) (P : ℝ) (m : MosaicMarks) : Prop where
  real : c.Realized x P m
  sit : P1514.Sit x P (P865.reqs c) m
  tight : Tight x P (P865.reqs c) m
  distinct : P2123.Distinct m

/-- Almost every stable chart shows good realizations of the code (copy of `P2134.model_ae`). -/
theorem firm_ae (C : P1856.Case) (h1 : CriticalFK.S48.TreeExists) (h3 : CriticalFK.S48.FanTheorem) : ∀ᵐ s ∂C.law,
    (∀ᶠ j in atTop, C.c.Realized (C.x.primary.finite j s.1) (C.x.primary.scale j) s.2) → ∃ x P m, Firm C.c x P m := by
  have := P599.Cut.markLaw_sfinite
  have hx := C.blocks.1
  have := (P589.surface_core C.kind C.x hx).1
  have hb := P1692.base_ae (P1621.kind_of_surface hx) h1 h3
  filter_upwards [Measure.quasiMeasurePreserving_fst.ae hb,
    P1160.quiet_ae (P1819.tree_measurable hx) (hb.mono fun ω h => h.2), P2123.distinct_ae C.x.primary.law] with s a1 a2 a3 hR
  have H : P1514.Typ C.x.primary s.1 s.2 C.c.key.requests := ⟨a1.1, a1.2, a2, hR.mono fun j hj => hj.1.2.1⟩
  obtain ⟨j, k1, k2, k3⟩ := (hR.and ((P1514.sit_ev H).and (tight_ev H))).exists
  exact ⟨_, _, _, k1, k2, k3, a3⟩

end CriticalFK.P2244
