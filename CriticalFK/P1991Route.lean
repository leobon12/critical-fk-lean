import CriticalFK.P1991Rim
import CriticalFK.P1553End

/-! P1991: **partners run along the same route** (`route_of : P1622.SameRoute`). Deterministic. -/
noncomputable section
open Set MeasureTheory Filter Topology IGBlueprint
open scoped ENNReal NNReal Classical
namespace CriticalFK.P1991
open CriticalFK.I01
open K13 (Data Visit)
open P1552 (Full Visits Tour Visited life track side jump piece Births sideIx)
open P1553 (aim height rimSpot remnant)
open P1998 (Partner MovedEnds reframe)
open P598 (nodeAt signOf sourceOf lifeOf BornAt kid core)
open S04 (lengthTurn boundaryCircle autMap CircleLength)

/-- `P1553.rest_eq` from `Births` alone. -/
theorem rest_eq {w : Full} {V : Visits} (h : Births w V) (a : S12.Address) (s : ℝ≥0) :
    P598.rest .marks w.1.1 a s = remnant w.2 (V a).caller (V a).goal ((V a).start + s) := by
  refine subset_antisymm (closure_minimal (iUnion₂_subset ?_) isClosed_closure) (closure_minimal (iUnion₂_subset ?_) isClosed_closure)
  · rintro i ⟨k,τ,hb,hτ⟩
    have hc := (h.born a i k τ).1 hb
    rw [h.core _ _ _ _ hc]
    exact P1553.piece_in ((add_lt_add_iff_left _).2 hτ) hc.1.1.2.1 hc.1.1.2.2
  · rintro ⟨x,σ⟩ ⟨h1,h2,h3⟩
    obtain ⟨i,hc⟩ := h.all a x σ ⟨⟨zero_le.trans_lt h1,h2,h3⟩,lt_of_le_of_lt le_self_add h1⟩
    obtain ⟨k,rfl⟩ := P1553.side_ix σ
    obtain ⟨τ,rfl⟩ := exists_add_of_le (le_self_add.trans h1.le)
    refine subset_closure.trans ((h.core _ _ _ _ hc).superset.trans ?_)
    exact subset_closure.trans' (subset_biUnion_of_mem (s := {i | ∃ k τ, BornAt w.1.1 a i k τ ∧ s < τ}) (u := fun i => core .marks w.1.1 (kid a i))
      ⟨k,τ,(h.born a i k τ).2 hc,(add_lt_add_iff_left _).1 h1⟩)

variable {z a : ℂ} {n : ℕ} {w w' : Full} {V V' : Visits} {b b' : S12.Address} {Θ : ℝ≥0 ≃o ℝ≥0}

theorem Mate.start_add (M : Mate z a w V w' V' b b' Θ) (s : ℝ≥0) : (V' b').start + shifted Θ (V b).start s = Θ ((V b).start + s) := by
  rw [M.start, shifted_add]

theorem Mate.start_zero (M : Mate z a w V w' V' b b' Θ) : (V' b').start = 0 ↔ (V b).start = 0 := by
  rw [M.start]
  constructor
  · intro h; exact Θ.injective (h.trans (iso_zero Θ).symm)
  · intro h; rw [h, iso_zero]

/-- What is left after corresponding times. -/
theorem remnant_same (ha : a ≠ 0) (M : Mate z a w V w' V' b b' Θ) (u : ℝ≥0) :
    remnant w'.2 (V' b').caller (V' b').goal (Θ u) = P701.affineSphere z a ⁻¹' remnant w.2 (V b).caller (V b).goal u := by
  unfold P1553.remnant
  rw [← closure_move ha]
  congr 1
  ext p
  simp only [mem_iUnion, mem_preimage, mem_ofPred_eq, exists_prop, Prod.exists]
  constructor
  · rintro ⟨t,σ,⟨h1,h2,h3⟩,h4⟩
    have e : Θ (Θ.symm t) = t := Θ.apply_symm_apply t
    rw [← e] at h1 h2 h3 h4
    have h1' := Θ.lt_iff_lt.1 h1
    have h2' := (M.route.life _).1 h2
    have h0 : 0 < Θ.symm t := zero_le.trans_lt h1'
    obtain ⟨j1,j2⟩ := M.route.jump _ σ h0 h2'
    have h3' : jump w.2 (V b).caller (V b).goal σ (Θ.symm t) ≠ 0 := by
      rcases lt_or_gt_of_ne h3 with h | h
      · exact (j2.1 h).ne
      · exact (j1.1 h).ne'
    rw [M.route.piece _ σ h0 h2' h3'] at h4
    exact ⟨Θ.symm t,σ,⟨h1',h2',h3'⟩,h4⟩
  · rintro ⟨t,σ,⟨h1,h2,h3⟩,h4⟩
    have h0 : 0 < t := zero_le.trans_lt h1
    obtain ⟨j1,j2⟩ := M.route.jump t σ h0 h2
    refine ⟨Θ t,σ,⟨Θ.strictMono h1,(M.route.life t).2 h2,?_⟩,?_⟩
    · rcases lt_or_gt_of_ne h3 with h | h
      · exact (j2.2 h).ne
      · exact (j1.2 h).ne'
    · rw [M.route.piece t σ h0 h2 h3]; exact h4

/-- The trunk between corresponding times. -/
theorem track_same (ha : a ≠ 0) (M : Mate z a w V w' V' b b' Θ) {s u : ℝ≥0} (hu : (u : ℝ≥0∞) < life w.2 (V b).caller (V b).goal) :
    track w'.2 (V' b').caller (V' b').goal '' Icc (Θ s) (Θ u) = P701.affineSphere z a ⁻¹' (track w.2 (V b).caller (V b).goal '' Icc s u) := by
  have hinj : Function.Injective (P701.affineSphere z a) := by rw [← move_coe ha]; exact (move z a ha).injective
  have hl : ∀ x ≤ u, (x : ℝ≥0∞) < life w.2 (V b).caller (V b).goal := fun x hx => lt_of_le_of_lt (by exact_mod_cast hx) hu
  ext p
  constructor
  · rintro ⟨t,⟨h1,h2⟩,rfl⟩
    have e : Θ (Θ.symm t) = t := Θ.apply_symm_apply t
    rw [← e] at h1 h2 ⊢
    exact ⟨Θ.symm t,⟨Θ.le_iff_le.1 h1,Θ.le_iff_le.1 h2⟩,(M.route.track _ (hl _ (Θ.le_iff_le.1 h2))).symm⟩
  · rintro ⟨t,⟨h1,h2⟩,h⟩
    exact ⟨Θ t,⟨Θ.monotone h1,Θ.monotone h2⟩,hinj ((M.route.track t (hl t h2)).trans h)⟩

/-- **The labels have the same order**, and the source too. -/
theorem labels_same (ha : a ≠ 0) (F : Fine w V) (F' : Fine w' V') (S : Shared z a n w V w' V' b b' Θ) {i k : ℕ} (hi : i < n) (hk : k < n) :
    ((V' b').label w'.2.1 i < (V' b').sourceNumber w'.2.1 ↔ (V b).label w.2.1 i < (V b).sourceNumber w.2.1) ∧
    ((V' b').label w'.2.1 i < (V' b').label w'.2.1 k ↔ (V b).label w.2.1 i < (V b).label w.2.1 k) := by
  have M := S.mate
  have N := F.nice _ (F.met ⟨b,rfl⟩)
  have N' := F'.nice _ (F'.met ⟨b',rfl⟩)
  by_cases hf : (V b).fresh = true
  · have hf' : (V' b').fresh = true := M.fresh.trans hf
    obtain ⟨h0,c,c',ht⟩ := M.begins hf
    have h0' := M.start_zero.2 h0
    obtain ⟨s,hs,H⟩ := N.disk
    obtain ⟨s',hs',H'⟩ := N'.disk
    obtain ⟨A,hA⟩ := S.chart
    have hm := F.met ⟨b,rfl⟩
    have pt : ∀ l < n, autMap A (K13.target w'.2.1 (V' b').caller l) = K13.target w.2.1 (V b).caller l := fun l hl =>
      point_of F hm hA (N.ends.2.2 l).1 (N'.ends.2.2 l).1 (S.aims l hl)
    have ps : autMap A (K13.source w'.2.1 (V' b').caller) = K13.source w.2.1 (V b).caller := point_of F hm hA N.ends.1 N'.ends.1 S.source
    have px : autMap A (V' b').touch = (V b).touch := point_of F hm hA c c' ht
    have e : (V b).sourceNumber w.2.1 = lengthTurn (K13.rim w.2.1 (V b).caller) (V b).touch (K13.source w.2.1 (V b).caller) := by
      unfold K13.Visit.sourceNumber; rw [ite_eq_left hf]
    have e' : (V' b').sourceNumber w'.2.1 = lengthTurn (K13.rim w'.2.1 (V' b').caller) (V' b').touch (K13.source w'.2.1 (V' b').caller) := by
      unfold K13.Visit.sourceNumber; rw [ite_eq_left hf']
    have ci : K13.target w'.2.1 (V' b').caller i ∈ boundaryCircle := (N'.ends.2.2 i).1
    have ck : K13.target w'.2.1 (V' b').caller k ∈ boundaryCircle := (N'.ends.2.2 k).1
    have cs : K13.source w'.2.1 (V' b').caller ∈ boundaryCircle := N'.ends.1
    have o1 := turn_order hs H hs' H' A c' ci cs
    have o2 := turn_order hs H hs' H' A c' ci ck
    rw [px, pt i hi, ps] at o1
    rw [px, pt i hi, pt k hk] at o2
    rw [e, e', P1860.fresh_label N hf h0 c, P1860.fresh_label N hf h0 c, P1860.fresh_label N' hf' h0' c', P1860.fresh_label N' hf' h0' c']
    exact ⟨o1,o2⟩
  · have hf' : ¬(V' b').fresh = true := fun h => hf (M.fresh.symm.trans h)
    have e : (V b).sourceNumber w.2.1 = 0 := by unfold K13.Visit.sourceNumber; rw [ite_eq_right hf]
    have e' : (V' b').sourceNumber w'.2.1 = 0 := by unfold K13.Visit.sourceNumber; rw [ite_eq_right hf']
    obtain ⟨L,P,hP,h1,h2⟩ := label_val F.finish b e
    obtain ⟨L',P',hP',h1',h2'⟩ := label_val F'.finish b' e'
    have hl := F.finish.starts b
    have g : ∀ l < n, rimSpot w'.2 (V' b').caller (V' b').goal (V' b').start l = none ↔ rimSpot w.2 (V b).caller (V b).goal (V b).start l = none := fun l hl' => by
      rw [M.start]; exact spots_same ha F F' S hl hl'
    have gi := g i hi
    have gk := g k hk
    have nn : ∀ {T Q : ℝ} {o : Option ℝ}, 0 < Q → (∀ x, o = some x → 0 ≤ T + x ∧ T + x < Q) →
        0 ≤ (match o with | none => (1 : ℝ) | some x => (T + x) / Q) := fun {T Q o} hQ hx => by
      rcases o with _ | x
      · exact zero_le_one
      · exact div_nonneg (hx x rfl).1 hQ.le
    rw [e, e', h2, h2, h2', h2']
    refine ⟨iff_of_false (not_lt.2 (nn hP' (h1' i))) (not_lt.2 (nn hP (h1 i))),?_⟩
    rcases hx : rimSpot w.2 (V b).caller (V b).goal (V b).start i with _ | x <;>
      rcases hx' : rimSpot w'.2 (V' b').caller (V' b').goal (V' b').start i with _ | x' <;> rw [hx, hx'] at gi <;> simp at gi <;>
      rcases hy : rimSpot w.2 (V b).caller (V b).goal (V b).start k with _ | y <;>
      rcases hy' : rimSpot w'.2 (V' b').caller (V' b').goal (V' b').start k with _ | y' <;> rw [hy, hy'] at gk <;> simp at gk
    · refine iff_of_false ?_ ?_
      · exact not_lt.2 ((div_lt_one hP').2 (h1' k y' hy').2).le
      · exact not_lt.2 ((div_lt_one hP).2 (h1 k y hy).2).le
    · refine iff_of_true ?_ ?_
      · exact (div_lt_one hP').2 (h1' i x' hx').2
      · exact (div_lt_one hP).2 (h1 i x hx).2
    · rw [M.start] at hx' hy'
      have := (offsets_same F F' S hl hi hk hx hy hx' hy').2
      show (L' + x') / P' < (L' + y') / P' ↔ (L + x) / P < (L + y) / P
      rw [div_lt_div_iff_of_pos_right hP', div_lt_div_iff_of_pos_right hP, add_lt_add_iff_left, add_lt_add_iff_left, this]

/-- **Partners run along the same route.** -/
theorem route_of (ha : a ≠ 0) (hd : Function.Injective w.1.1.2.1.1.1.2) (F : Fine w V) (F' : Fine w' V') (S : Shared z a n w V w' V' b b' Θ) {m : ℕ} (hmn : m ≤ n) :
    P1622.SameRoute m (reframe z a w.1.1) b w'.1.1 b' (shifted Θ (V b).start) := by
  have M := S.mate
  obtain ⟨⟨p,hp,sp⟩,hc,-⟩ := F.tour.2 b
  obtain ⟨⟨p',hp',sp'⟩,hc',-⟩ := F'.tour.2 b'
  have hp2 : nodeAt w.1.1 b = some p := hp
  have hp2' : nodeAt w'.1.1 b' = some p' := hp'
  have hlife : ∀ s : ℝ≥0, (s : ℝ≥0∞) < lifeOf p ↔ (((V b).start + s : ℝ≥0) : ℝ≥0∞) < life w.2 (V b).caller (V b).goal := P1552.shows_life sp
  have hlife' : ∀ s : ℝ≥0, (s : ℝ≥0∞) < lifeOf p' ↔ (((V' b').start + s : ℝ≥0) : ℝ≥0∞) < life w'.2 (V' b').caller (V' b').goal := P1552.shows_life sp'
  have cut : ∀ {i i' k} {τ : ℝ≥0}, (V b).Cut w.2.1 i ((V b).start + τ,sideIx k) → (V' b').Cut w'.2.1 i' (Θ ((V b).start + τ),sideIx k) →
      core .marks w'.1.1 (kid b' i') = P701.affineSphere z a ⁻¹' core .marks w.1.1 (kid b i) ∧
        (nodeAt w'.1.1 (kid b' i')).map signOf = (nodeAt w.1.1 (kid b i)).map signOf := fun {i i' k τ} h h' => by
    have j := M.route.jump _ (sideIx k) h.1.1.1 h.1.1.2.1
    rw [F.births.core _ _ _ _ h, F'.births.core _ _ _ _ h', M.route.piece _ _ h.1.1.1 h.1.1.2.1 h.1.1.2.2, closure_move ha,
      F.births.sign _ _ _ _ h, F'.births.sign _ _ _ _ h']
    simp only [j.1, and_self]
  have jne : ∀ {t : ℝ≥0} {σ}, 0 < t → (t : ℝ≥0∞) < life w.2 (V b).caller (V b).goal →
      (jump w'.2 (V' b').caller (V' b').goal σ (Θ t) ≠ 0 ↔ jump w.2 (V b).caller (V b).goal σ t ≠ 0) := fun {t σ} h0 h1 => by
    obtain ⟨j1,j2⟩ := M.route.jump t σ h0 h1
    constructor <;> intro h <;> rcases lt_or_gt_of_ne h with h | h
    · exact (j2.1 h).ne
    · exact (j1.1 h).ne'
    · exact (j2.2 h).ne
    · exact (j1.2 h).ne'
  constructor
  · rw [core_reframe ha hd]; exact hc'.trans (M.cell.trans (congrArg _ hc.symm))
  · refine ⟨p,p',hp2,hp2',?_,?_,?_,?_,?_,?_⟩
    · have h1 : signOf p' = _ := sp'.sign
      have h2 : signOf p = _ := sp.sign
      rw [h1, h2, M.positive, M.up]
    · rw [F'.births.source b' p' hp2', F.births.source b p hp2, not_iff_not]; exact M.start_zero
    · intro s; rw [hlife, hlife', M.start_add, M.route.life]
    · intro i hi s hs
      have h1 := (hlife s).1 hs
      rw [P1553.remains_eq sp F.finish h1, P1553.remains_eq sp' F'.finish (by rw [M.start_add]; exact (M.route.life _).2 h1), M.start_add]
      have := spots_same ha F F' S h1 (hi.trans_le hmn)
      rw [← Option.not_isSome_iff_eq_none, ← Option.not_isSome_iff_eq_none, not_iff_not] at this
      exact Bool.eq_iff_iff.2 this
    · intro i hi k hk x y x' y' h1 h2 h1' h2'
      rw [P1553.offset_eq sp F.finish] at h1 h2
      rw [P1553.offset_eq sp' F'.finish, M.start] at h1' h2'
      exact offsets_same F F' S (F.finish.starts b) (hi.trans_le hmn) (hk.trans_le hmn) h1 h2 h1' h2'
    · intro i hi k hk y x y' x' h1 h2 h1' h2'
      rw [sp.labels] at h1 h2; rw [sp'.labels] at h1' h2'
      obtain rfl := Sum.inr.inj h1; obtain rfl := Sum.inr.inj h2; obtain rfl := Sum.inr.inj h1'; obtain rfl := Sum.inr.inj h2'
      have e1 : sourceOf p = (V b).sourceNumber w.2.1 := sp.source
      have e2 : sourceOf p' = (V' b').sourceNumber w'.2.1 := sp'.source
      rw [e1, e2]
      exact labels_same ha F F' S (hi.trans_le hmn) (hk.trans_le hmn)
  · intro i k τ hb
    have h := (F.births.born b i k τ).1 hb
    obtain ⟨i',h'⟩ := F'.births.all b' (Θ ((V b).start + τ)) (sideIx k) ⟨⟨by rw [← iso_zero Θ]; exact Θ.strictMono h.1.1.1,(M.route.life _).2 h.1.1.2.1,
      (jne h.1.1.1 h.1.1.2.1).2 h.1.1.2.2⟩,by rw [M.start]; exact Θ.strictMono h.1.2⟩
    refine ⟨i',(F'.births.born b' i' k _).2 (by rw [M.start_add]; exact h'),?_⟩
    rw [core_reframe ha hd]; exact cut h h'
  · intro i' k τ hb
    have h' := (F'.births.born b' i' k _).1 hb
    rw [M.start_add] at h'
    have h2 := (M.route.life _).1 h'.1.1.2.1
    have h3 : (V b).start < (V b).start + τ := by have := h'.1.2; rw [M.start] at this; exact Θ.lt_iff_lt.1 this
    have h0 := zero_le.trans_lt h3
    obtain ⟨i,h⟩ := F.births.all b ((V b).start + τ) (sideIx k) ⟨⟨h0,h2,(jne h0 h2).1 h'.1.1.2.2⟩,h3⟩
    refine ⟨i,(F.births.born b i k τ).2 h,?_⟩
    rw [core_reframe ha hd]; exact (cut h h').1
  · intro s u hsu h
    have h1 := (hlife u).1 (h p hp2)
    rw [trunk_reframe ha hd, F.births.trunk b s u hsu h1, F'.births.trunk b' _ _ ((shifted Θ _).strictMono hsu) (by rw [M.start_add]; exact (M.route.life _).2 h1),
      M.start_add, M.start_add, track_same ha M h1]
  · intro s _
    rw [rest_reframe ha hd, rest_eq F.births, rest_eq F'.births, M.start_add, remnant_same ha M]

end CriticalFK.P1991
