import CriticalFK.P166FieldLaw

/-! Branches in one field at the forks of the reference branch: every branch is the
redirection of the reference branch by its branch in the cut disk. -/
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped NNReal ENNReal Classical
namespace CriticalFK.P166
open S08

abbrev Input := S05.MarkedD × Fld dWin

/-- The length path of the reference branch. -/
def path (w : Input) : S07.CornerPath := S07.branchPath (S07.branchInField w.1 0 w.2)

/-! ### Labels in the cut disk -/

lemma split_sum (v : S07.CornerPath) (a : F14.Side) (u : ℝ) :
    (forkSplit v a u).1 + (forkSplit v a u).2 =
      S07.sideLeft v (continuumSide a) (swallowingTime v (continuumSide a) u).toNNReal -
      S07.sidePath v (continuumSide a) (swallowingTime v (continuumSide a) u).toNNReal := by
  cases a <;> simp only [forkSplit] <;> ring

lemma cutLabel_mem {a : S07.Side} {hi lo u : ℝ} (h1 : lo < u) (h2 : u < hi) :
    cutLabel a hi lo u ∈ Ioo (0 : ℝ) 1 := by
  have h : 0 < hi - lo := by linarith
  cases a
  · exact ⟨div_pos (by linarith) h, (div_lt_one h).2 (by linarith)⟩
  · exact ⟨div_pos (by linarith) h, (div_lt_one h).2 (by linarith)⟩

/-- Position of a request of the same group in the cut disk. -/
lemma child_position {k : ℕ} {v : S07.CornerPath} {q : Fin k → RealRequest} {l i : Fin k}
    {a : F14.Side} {u u' : ℝ} (hl : q l = some (a, u)) (hi : q i = some (a, u'))
    (hS : StrictSwallow v (continuumSide a) u)
    (hk : realForkKey v (q i) = realForkKey v (q l)) :
    position (childRealStart v (q l)) (childRealRequests v q l i) =
      cutLabel (continuumSide a)
        (S07.sideLeft v (continuumSide a) (swallowingTime v (continuumSide a) u).toNNReal)
        (S07.sidePath v (continuumSide a) (swallowingTime v (continuumSide a) u).toNNReal) u' := by
  have hd : S07.sideLeft v (continuumSide a) (swallowingTime v (continuumSide a) u).toNNReal -
      S07.sidePath v (continuumSide a) (swallowingTime v (continuumSide a) u).toNNReal ≠ 0 := by
    have h1 := hS.2.2.1; have h2 := hS.2.2.2.1
    exact (sub_pos.2 (h2.trans h1)).ne'
  have hsum := split_sum v a u
  unfold childRealRequests
  rw [ite_eq_left hk, hl, hi]
  simp only [childRealStart]
  rcases lt_trichotomy u u' with h | h | h
  · rw [ite_eq_right h.ne, ite_eq_left h]
    simp only [position, sideLabel, S07.sideLabel]
    cases a
    · simp only [continuumSide, cutLabel, S07.cutLabel] at hsum hd ⊢
      rw [hsum]; simp only [forkSplit, continuumSide]; ring
    · simp only [continuumSide, cutLabel, S07.cutLabel] at hsum hd ⊢
      rw [hsum]; simp only [forkSplit, continuumSide]; ring
  · subst h
    simp only [ite_true, position, hsum]
    cases a <;> simp only [continuumSide, cutLabel, S07.cutLabel, forkSplit]
  · rw [ite_eq_right h.ne', ite_eq_right (not_lt.2 h.le)]
    simp only [position, sideLabel, S07.sideLabel]
    cases a
    · simp only [F14.Side.other, continuumSide, cutLabel, S07.cutLabel] at hsum hd ⊢
      rw [hsum]; simp only [forkSplit, continuumSide]; ring
    · simp only [F14.Side.other, continuumSide, cutLabel, S07.cutLabel] at hsum hd ⊢
      rw [hsum]; simp only [forkSplit, continuumSide]; ring

/-- Jump at which a request is cut off, and labels of all requests in the cut disk. -/
def pickOf (v : S07.CornerPath) : RealRequest → ℝ≥0 × S07.Side
  | none => (0, .left)
  | some (a, u) => ((swallowingTime v (continuumSide a) u).toNNReal, continuumSide a)
def labOf {k : ℕ} (q : Fin k → RealRequest) (v : S07.CornerPath) (l i : Fin k) : ℝ :=
  position (childRealStart v (q l)) (childRealRequests v q l i)

lemma strict_of_key {v : S07.CornerPath} {r : RealRequest} (h : (realForkKey v r).isSome) :
    ∃ a u, r = some (a, u) ∧ StrictSwallow v (continuumSide a) u := by
  rcases r with _ | ⟨a, u⟩
  · simp [realForkKey] at h
  · by_cases hS : StrictSwallow v (continuumSide a) u
    · exact ⟨a, u, rfl, hS⟩
    · simp [realForkKey, hS] at h

/-- Requests with one key have one side and one time. -/
lemma same_key {v : S07.CornerPath} {a a' : F14.Side} {u u' : ℝ}
    (hS : StrictSwallow v (continuumSide a) u)
    (hk : realForkKey v (some (a', u')) = realForkKey v (some (a, u))) :
    a' = a ∧ StrictSwallow v (continuumSide a') u' ∧
      swallowingTime v (continuumSide a') u' = swallowingTime v (continuumSide a) u := by
  rw [key_real hS] at hk
  obtain ⟨b, x, e, hS'⟩ := strict_of_key (v := v) (r := some (a', u')) (by rw [hk]; rfl)
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj e)
  rw [key_real hS'] at hk
  obtain ⟨h1, h2⟩ := Prod.mk.inj (Option.some.inj hk)
  exact ⟨h1, hS', h2⟩

lemma lab_mem {k : ℕ} {v : S07.CornerPath} {q : Fin k → RealRequest} {l : Fin k}
    (hl : (realForkKey v (q l)).isSome) (i : Fin k) : labOf q v l i ∈ Ioo (0 : ℝ) 1 := by
  obtain ⟨a, u, hql, hS⟩ := strict_of_key hl
  by_cases hk : realForkKey v (q i) = realForkKey v (q l)
  · obtain ⟨a', u', hqi, hS'⟩ := strict_of_key (v := v) (r := q i) (by rw [hk]; exact hl)
    obtain ⟨rfl, -, ht⟩ := same_key hS (by rw [← hqi, ← hql]; exact hk)
    unfold labOf
    rw [child_position hql hqi hS hk, ← ht]
    exact cutLabel_mem hS'.2.2.2.1 hS'.2.2.1
  · unfold labOf childRealRequests
    rw [ite_eq_right hk, hql]
    exact position_mem (split_pos hS) (r := none) (by simp)

/-- The jump of a strict request. -/
lemma pick_jump {v : S07.CornerPath} {a : F14.Side} {u : ℝ}
    (hS : StrictSwallow v (continuumSide a) u) :
    S07.IsJump v (pickOf v (some (a, u))) ∧
      S07.sideJump v (pickOf v (some (a, u))).2 (pickOf v (some (a, u))).1 < 0 := by
  have hneg : S07.sideJump v (continuumSide a) (swallowingTime v (continuumSide a) u).toNNReal < 0 :=
    sub_neg.2 (hS.2.2.2.1.trans hS.2.2.1)
  have hfin : swallowingTime v (continuumSide a) u ≠ ⊤ := (hS.1.trans_le le_top).ne
  refine ⟨⟨ENNReal.toNNReal_pos hS.2.1.ne' hfin, ?_, hneg.ne⟩, hneg⟩
  change ((swallowingTime v (continuumSide a) u).toNNReal : ℝ≥0∞) < v.1
  rw [ENNReal.coe_toNNReal hfin]; exact hS.1

lemma childPaths_entry {m : ℕ} (w : Input) (j : ℝ≥0 × S07.Side) (u : Fin m → ℝ) (i : Fin m) :
    childPaths 0 w j u i = childPaths (m := 1) 0 w j (fun _ => u i) 0 := by
  unfold childPaths S07.childPaths
  cases S07.jumpComponent (S07.branchInField w.1 0 w.2) j.1 j.2 <;> rfl

/-! ### Almost sure statements -/
section
variable (h51 : S07.L5_1) (h57 : ∀ z ∈ F04.positiveQuadrant, ∀ c, S07.CountableContinuation z c)
  (hL : S04.L4_4_limit) (hF : ∀ z ∈ F04.positiveQuadrant, ForkContinuation z 0)

include hF in
lemma path_facts {z : ℝ × ℝ} (hz : z ∈ F04.positiveQuadrant) :
    AEMeasurable path (S07.signedInputLaw z 0) ∧
      (S07.signedInputLaw z 0).map path = S07.cornerLaw z := by
  obtain ⟨h1, h2⟩ := (hF z hz).1 Empty 0 (fun _ i => i.elim) (fun _ i => i.elim)
    (Measurable.of_eval fun i => i.elim) (Measurable.of_eval fun i => i.elim)
    (fun _ i => i.elim) (fun _ i => i.elim) univ .univ (fun _ _ i => i.elim)
  simp only [preimage_univ, Measure.restrict_univ] at h1 h2
  have hpi : ∀ (M : Empty → Measure (Fin 0 → S07.CornerPath)) (v : S07.CornerPath),
      (Measure.pi M).map (Prod.mk v) = Measure.dirac (v, fun i => i.elim) := fun M v => by
    rw [Measure.pi_of_empty (x := fun i => i.elim), Measure.map_dirac' measurable_prodMk_left]
  have hv : Measurable fun v : S07.CornerPath => (v, fun i : Empty =>
      (i.elim : Fin 0 → S07.CornerPath)) := measurable_id.prodMk measurable_const
  simp only [hpi] at h2
  rw [Measure.bind_dirac_eq_map _ hv] at h2
  have h3 := congrArg (Measure.map Prod.fst) h2
  rw [AEMeasurable.map_map_of_aemeasurable measurable_fst.aemeasurable h1,
    Measure.map_map measurable_fst hv] at h3
  exact ⟨measurable_fst.comp_aemeasurable h1, h3.trans Measure.map_id⟩

lemma start_ae (h51 : S07.L5_1) {z : ℝ × ℝ} (hz : z ∈ F04.positiveQuadrant) :
    ∀ᵐ v ∂S07.cornerLaw z, v.2.val 0 = z := (h51.2 z hz).1.2.2.1.mono fun _ h => h.1

lemma redirect_pos {z : ℝ × ℝ} (hz : z ∈ F04.positiveQuadrant) {a : F14.Side} {u : ℝ} (h0 : 0 < u)
    (h1 : u < S07.coordinate (continuumSide a) z) : redirectSplit z a u ∈ F04.positiveQuadrant ∧
      (redirectSplit z a u).1 + (redirectSplit z a u).2 = z.1 + z.2 ∧
      (redirectSplit z a u).1 / (z.1 + z.2) = sideLabel z (continuumSide a) u := by
  obtain ⟨g1, g2⟩ := hz
  cases a
  · have h1 : u < z.1 := h1
    exact ⟨⟨sub_pos.2 h1, add_pos g2 h0⟩, by simp only [redirectSplit]; ring, rfl⟩
  · have h1 : u < z.2 := h1
    exact ⟨⟨add_pos g1 h0, sub_pos.2 h1⟩, by simp only [redirectSplit]; ring, rfl⟩

include h51 h57 hL hF in
/-- **One request**: its branch is the redirection of the reference branch. -/
theorem one_redirect {z : ℝ × ℝ} (hz : z ∈ F04.positiveQuadrant) {a : F14.Side} {u : ℝ} (h0 : 0 < u)
    (h1 : u < S07.coordinate (continuumSide a) z) : ∀ᵐ w ∂S07.signedInputLaw z 0,
      S07.branchPath (S07.branchInField
        (S07.freshMarked w.1.1 (sideLabel z (continuumSide a) u)) 0 w.2) =
      redirectCorner (path w) (childPaths (m := 1) 0 w (pickOf (path w) (some (a, u)))
        (fun _ => cutLabel (continuumSide a)
          (S07.sideLeft (path w) (continuumSide a) (pickOf (path w) (some (a, u))).1)
          (S07.sidePath (path w) (continuumSide a) (pickOf (path w) (some (a, u))).1) u) 0) a u := by
  obtain ⟨hz', hs', hd'⟩ := redirect_pos hz h0 h1
  obtain ⟨pm, pl⟩ := path_facts hF hz
  obtain ⟨pm', pl'⟩ := path_facts hF hz'
  have a1 : ∀ᵐ w ∂S07.signedInputLaw z 0, StrictSwallow (path w) (continuumSide a) u ∧
      (path w).2.val 0 = z := by
    refine ae_of_ae_map (p := fun v : S07.CornerPath => StrictSwallow v (continuumSide a) u ∧
      v.2.val 0 = z) pm ?_
    rw [pl]; exact (P164.fixed_label h51 z hz _ u h0 h1).and (start_ae h51 hz)
  have a2 : ∀ᵐ w ∂S07.signedInputLaw z 0, (S07.branchPath (S07.branchInField
        (S07.freshMarked w.1.1 (sideLabel z (continuumSide a) u)) 0 w.2)).2.val 0 =
          redirectSplit z a u := by
    have e := path_law h57 hL hz hz' hs' 0
    rw [hd'] at e
    have hp : ∀ i : Fin 1, (fun _ : Fin 1 => sideLabel z (continuumSide a) u) i ∈ Ioo (0 : ℝ) 1 :=
      fun _ => position_mem hz (r := some (a, u)) fun a' u' h => by
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj h); exact ⟨h0, h1⟩
    have hm := (measurable_pi_apply (X := fun _ : Fin 1 => S07.CornerPath) 0).comp_aemeasurable
      (family_aemeasurable h57 hL hz 0 hp)
    refine ae_of_ae_map (p := fun v : S07.CornerPath => v.2.val 0 = redirectSplit z a u) hm ?_
    have e' : (S07.signedInputLaw z 0).map ((fun v : Fin 1 → S07.CornerPath => v 0) ∘ fun w =>
        familyPaths w.1.1 0 w.2 fun _ => sideLabel z (continuumSide a) u) =
          S07.cornerLaw (redirectSplit z a u) := e.trans pl'
    rw [e']; exact start_ae h51 hz'
  filter_upwards [a1, a2, (hF z hz).2 (continuumSide a) u h0 h1] with w ⟨hS, hst⟩ hst' H
  have hfin : swallowingTime (path w) (continuumSide a) u ≠ ⊤ := (hS.1.trans_le le_top).ne
  have hτ := ENNReal.coe_toNNReal hfin
  set v := path w
  set t := (swallowingTime v (continuumSide a) u).toNNReal with ht
  obtain ⟨H1, H2, H3⟩ := H t (pick_jump hS).1 hS.2.2.2.1 hS.2.2.1 fun r hr => by
    obtain ⟨ε, hε, h5⟩ := hS.2.2.2.2 r (by rw [← hτ]; exact_mod_cast hr)
    have := (h5 r le_rfl).1
    exact lt_of_lt_of_le (by linarith) this
  refine Prod.ext ?_ (Subtype.ext (funext fun r => ?_))
  · rw [H1, hτ]; rfl
  · rw [P165.redirect_values]
    unfold redirectedValues
    by_cases hr : r < t
    · have hr' : (r : ℝ≥0∞) < swallowingTime v (continuumSide a) u := by
        rw [← hτ]; exact_mod_cast hr
      simp only [hr', ite_true]
      have h6 := H2 r hr
      rw [hst'] at h6
      have h7 := sub_eq_iff_eq_add.1 h6
      rw [h7]
      change v.2.val r - v.2.val 0 + _ = _
      rw [hst]
      cases a <;> refine Prod.ext ?_ ?_ <;>
        simp only [redirectSplit, Prod.fst_add, Prod.snd_add, Prod.fst_sub, Prod.snd_sub] <;> ring
    · have hr' : ¬ (r : ℝ≥0∞) < swallowingTime v (continuumSide a) u := by
        rw [← hτ]; exact_mod_cast hr
      simp only [hr', ite_false]
      exact H3 r (not_lt.1 hr)
end

end CriticalFK.P166
