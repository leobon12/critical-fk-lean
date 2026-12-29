import CriticalFK.P1885Good

/-! P1885: the ends of the consumer interfaces at a good sample (`Plc`, `place_ev`): a ring takes the active slot only, and after a sweep the active slot is new. -/
noncomputable section
open Set MeasureTheory Filter Topology
open scoped Classical ENNReal NNReal
namespace CriticalFK.P1885
open I01 S08 P799 P965 P1645 P1647 P872 P1338
open P1649 (On IsA IsT Bd Rim)
open P1884 (Smp Op)
open P1801 (OnceAll Work)
open P865 (firstAt firstAt_eq isRing)
open P1793 (sd)
open P1885 (Site)

variable {c : FiniteChartCode}

/-- The place of an end of a consumer interface on its caller, at a good sample: active slot, least length of a sweep, least length after a bridge plus 1, target, lowest slot on the right,
first and last slot of the rim of a fresh disk retained at its birth. -/
inductive Plc (A : Smp c) (n : S12.Address) (e : ℕ) : Prop
  | act {i r} (h : Work c A.x i r n) (hA : IsA A.x n (A.T i) e)
  | low {i r k} (h : Op c n i r) (hr : r.isSweep = true) (hk : k = 0 ∨ k = 1) (h1 : On A.x n (A.T i) (sd k) (P965.low A.x n (A.T i) (A.U i) (sd k)) e)
      (h2 : ¬ Bd A.x n (A.U i) e)
  | paired {i ε k} (h : Op c n i (.bridge n ε)) (hk : k = 0 ∨ k = 1) (h1 : On A.x n (A.T i) (sd k) (P965.sideLen A.x n (A.U i) (sd k) + 1) e)
      (h2 : endOf (A.L (i, false, k)) true = some e) (h3 : endOf (A.L (i, false, k)) false ≠ some e)
  | target {i t} (h : Work c A.x i (.terminal n t) n) (h1 : IsT A.x n (A.T i) e) (h2 : endOf (A.L (i, false, 0)) true = some e)
  | bottom {i t} (h : Work c A.x i (.terminal n t) n) (h1 : On A.x n (A.T i) .right 0 e)
  | first {i} (hi : (P865.reqs c)[i]? = some (.terminal n .start)) (hf : P866.freshAt A.x n = some true) (h1 : endOf (A.L (i, false, 0)) false = some e) (h2 : Rim A.x n 0 e)
  | last {i q} (hi : (P865.reqs c)[i]? = some (.terminal n .start)) (hf : P866.freshAt A.x n = some true) (h1 : endOf (A.L (i, false, 0)) true = some e)
      (h2 : Rim A.x n q e) (h3 : q + 1 = (P866.rim A.x n).length)

variable {Ω : Type} [MeasurableSpace Ω] {p : PrimaryData Ω} {ω : Ω} {m : MosaicMarks} {n : S12.Address} {i : ℕ} {r : MosaicRequest}

/-- A property of each request which holds from some size on holds for all requests at once. -/
theorem all_reqs {Q : ℕ → MosaicRequest → ℕ → Prop} (H : ∀ i r, (P865.reqs c)[i]? = some r → ∀ᶠ j in atTop, Q i r j) :
    ∀ᶠ j in atTop, ∀ i r, (P865.reqs c)[i]? = some r → Q i r j := by
  have : ∀ᶠ j in atTop, ∀ i < (P865.reqs c).length, ∀ r, (P865.reqs c)[i]? = some r → Q i r j := by
    refine (finite_Iio _).eventually_all.2 fun i hi => ?_
    filter_upwards [H i _ (List.getElem?_eq_getElem hi)] with j hj r hr
    cases (List.getElem?_eq_getElem hi).symm.trans hr; exact hj
  exact this.mono fun j hj i r hr => hj i (List.getElem?_eq_some_iff.1 hr).1 r hr

/-- **A ring takes the active slot only**, and makes its side longer. -/
theorem ring_eats (Z : Site p ω m c) (h : Op c n i r) (hr : isRing r = true) : ∀ᶠ j in atTop, ∀ hj : c.Realized (p.finite j ω) (p.scale j) m, ∀ σ,
    P965.sideLen (p.finite j ω) n ((Z.smp hj).T i) σ ≤ P965.sideLen (p.finite j ω) n ((Z.smp hj).U i) σ ∧
    ∀ g v, On (p.finite j ω) n ((Z.smp hj).T i) σ g v → Bd (p.finite j ω) n ((Z.smp hj).U i) v := by
  obtain ⟨hi, ha, -⟩ := id h
  have hJ := (P865.ring_jump hr).1
  have E := Z.good.env
  obtain ⟨s1, hs1⟩ := ring_side E hi ha hJ hr
  filter_upwards [jump_facts E hi ha hJ, hs1, ring_big E hi ha hJ 2] with j ⟨d, z, e, h1, h2, h3, h4, h5, h6, h7⟩ h9 h10 hj σ
  obtain ⟨runs, hst⟩ := h9 z e h4
  have hN := h10 z e _ _ h4 hst
  have eT : (Z.smp hj).T i = stp p ω c.key.requests m n (.beforeJump i) j := (firstAt_eq hi).trans h7
  obtain ⟨d', z', e', k1, k2, k3, -, -, k4⟩ := P1683.jump_data (Z.smp hj).adm hi ha hJ
  have eU : (Z.smp hj).U i = (Z.smp hj).T i + 1 := k4
  obtain ⟨-, l1, l2, l3⟩ := face_eats h1 h2 h4.1 h4.2 hst hN
  have hn : mosaicState (p.finite j ω) n (stp p ω c.key.requests m n (.beforeJump i) j + 1) = some e.after := P874.requestState_succ h1 h4.2
  rw [eU, eT]
  have a1 : P965.sideLen (p.finite j ω) n (stp p ω c.key.requests m n (.beforeJump i) j) σ = (z.frame.sideList σ).length := P1649.sideLen_eq h4.1 σ
  have a2 : P965.sideLen (p.finite j ω) n (stp p ω c.key.requests m n (.beforeJump i) j + 1) σ = (e.after.frame.sideList σ).length := P1649.sideLen_eq hn σ
  refine ⟨?_, fun g v ⟨w, hw, hv⟩ => ⟨_, hn, ?_⟩⟩
  · rw [a1, a2]
    by_cases hσ : σ = s1
    · subst hσ; omega
    · rw [l2 σ hσ]
  · cases h4.1.symm.trans hw
    exact l3 σ g v hv

/-- **Where the ends of the consumer interfaces stand.** -/
theorem place_ev (Z : Site p ω m c) : ∀ᶠ j in atTop, ∀ (hj : c.Realized (p.finite j ω) (p.scale j) m) n e, CEnd c (p.finite j ω) (p.scale j) m n e → Plc (Z.smp hj) n e := by
  have H1 : ∀ᶠ j in atTop, ∀ i r, (P865.reqs c)[i]? = some r → r.isSweep = true → ∀ s v,
      On (p.finite j ω) r.address (firstAt (p.finite j ω) (p.scale j) m (P865.reqs c) i) s (P965.sideLen (p.finite j ω) r.address (P1514.lastAt (p.finite j ω) (p.scale j) m (P865.reqs c) i) s) v →
        ¬ IsA (p.finite j ω) r.address (P1514.lastAt (p.finite j ω) (p.scale j) m (P865.reqs c) i) v := by
    refine all_reqs fun i r hr => ?_
    by_cases hs : r.isSweep = true
    · cases r with
      | sweep a t u => exact (no_old Z hr).mono fun j hj _ => hj
      | _ => cases hs
    · exact .of_forall fun j h => (hs h).elim
  have H2 : ∀ᶠ j in atTop, ∀ i r, (P865.reqs c)[i]? = some r → isRing r = true → ∀ hj : c.Realized (p.finite j ω) (p.scale j) m, ∀ σ,
      P965.sideLen (p.finite j ω) r.address ((Z.smp hj).T i) σ ≤ P965.sideLen (p.finite j ω) r.address ((Z.smp hj).U i) σ ∧
      ∀ g v, On (p.finite j ω) r.address ((Z.smp hj).T i) σ g v → Bd (p.finite j ω) r.address ((Z.smp hj).U i) v := by
    refine all_reqs fun i r hr => ?_
    by_cases hs : isRing r = true
    · exact (ring_eats Z ⟨hr, rfl, .inr (P865.ring_jump hs).1⟩ hs).mono fun j hj _ => hj
    · exact .of_forall fun j h => (hs h).elim
  filter_upwards [H1, H2] with j h1 h2 hj n e he
  cases place_of (Z.smp hj) he with
  | act h hA => exact .act h hA
  | paired h hk a b d => exact .paired h hk a b d
  | target h a b => exact .target h a b
  | bottom h a => exact .bottom h a
  | first a b d f => exact .first a b d f
  | last a b d f g => exact .last a b d f g
  | low h hr hk a b =>
    rcases hr with hr | hr
    · exact .low h hr hk a b
    · obtain ⟨hi, rfl, -⟩ := h
      exact (b ((h2 _ _ hi hr hj _).2 _ _ a)).elim
  | @tip i r k u h hr hk a b d =>
    obtain ⟨hi, rfl, -⟩ := h
    rcases hr with hr | hr
    · exact (h1 _ _ hi hr _ _ b d).elim
    · have := (h2 _ _ hi hr hj (sd k)).1
      have a : P965.sideLen (p.finite j ω) r.address ((Z.smp hj).U i) (sd k) + 1 < P965.sideLen (p.finite j ω) r.address ((Z.smp hj).T i) (sd k) := a.len
      omega

end CriticalFK.P1885
#print axioms CriticalFK.P1885.place_ev
