import CriticalFK.P1492Carry

/-! P1492: the names. The number of quiet darts of an ordinary sample is bounded by a number read from its record. -/
noncomputable section
open Set
open scoped Classical
namespace CriticalFK.P1492
open I01 S03 ST1 P490 P506 P579 P1487

/-- Bases of the ring of a step. -/
def ringSize : F14.Step → ℕ
  | .face side runs => (I01.runWord side runs).length
  | .bridge _ _ => 0

/-- More than the darts which one step takes away. -/
def stepSize (m : S20.RetainedMove S20.DiskPayload) : ℕ := Nat.card (DiskDart m.filling.2) + 2 + 2 * ringSize m.step
/-- Total variation of a list of moves. -/
def variation (l : List (S20.RetainedMove S20.DiskPayload)) : ℕ := (l.map fun m => (S08.forgetStep m.step).2.natAbs).sum

def nameBound (R : PassageRecord) : ℕ :=
  R.before.moves.length * (R.before.moves.map stepSize).sum + R.after.moves.length * (R.after.moves.map stepSize).sum + variation R.after.moves

/-- Every move shows all numbers below the bound. -/
def nameAll : IncidenceNames where
  slots R _ _ := List.range (nameBound R)
  pairings _ _ _ := []
  rotations _ _ _ := []
  rootSectors _ _ _ := []
  outer _ _ := []
  inner _ _ := []
  gluing _ _ := []
  corners _ _ := []
  direct _ := []

theorem listed_all {R : PassageRecord} (h0 : R.after.moves ≠ []) {x : ℕ} (h : x < nameBound R) : Listed (nameAll.apply R) x := by
  obtain ⟨m, l, hl⟩ := List.exists_cons_of_ne_nil h0
  refine .inl ⟨⟨m.step, m.filling, List.range (nameBound R), [], [], []⟩, ?_, List.mem_range.2 h⟩
  refine List.mem_append_left _ (List.mem_append_right _ ?_)
  simp [IncidenceNames.apply, IncidenceNames.block, nameAll, hl]

theorem movesSum_le (l : List (S20.RetainedMove S20.DiskPayload)) (i : ℕ) (a : Fin 2) : |movesSum (l.take i) a| ≤ variation l := by
  induction l generalizing i with
  | nil => simp [movesSum, variation]
  | cons m l ih =>
    cases i with
    | zero => simp [movesSum]
    | succ i =>
      have h := ih i
      have e : movesSum ((m :: l).take (i+1)) a = (if (S08.forgetStep m.step).1 = (if a = 0 then .left else .right) then (S08.forgetStep m.step).2 else 0) + movesSum (l.take i) a := by
        simp [movesSum]
      have e' : (variation (m :: l) : ℤ) = |(S08.forgetStep m.step).2| + variation l := by simp [variation]
      rw [e, e']
      refine (abs_add_le _ _).trans (add_le_add ?_ h)
      split_ifs <;> simp

variable {n : ℕ+} {M : ST1.Decorated n}

theorem range_card {α β : Type*} [Finite α] (f : α → β) : (range f).ncard ≤ Nat.card α := by
  rw [← image_univ, ← ncard_univ]; exact ncard_image_le (toFinite _)

/-- The darts which a step takes away. -/
theorem own_card {T C E : EmbeddedDisk M} {g : F14.Step} (hT : DiskGeometry T) (h : EmbeddedStep T g C E) :
    {q : Dart n | Own T E (q, false)}.ncard ≤ Nat.card (DiskDart C.filling.2) + 2 + 2 * ringSize g := by
  have fC := dart_finite C
  have hB : Nat.card Bool = 2 := by simp
  have go : ∀ X : Set (TutteSide M), X.Finite → (∀ t, Own T E t → .inl t ∈ X) → {q : Dart n | Own T E (q, false)}.ncard ≤ X.ncard := fun X hX hs => by
    refine ncard_le_ncard_of_injOn (fun q => .inl (q, false)) (fun q hq => hs _ hq) (fun q _ q' _ e => ?_) hX
    exact congrArg Prod.fst (Sum.inl.inj e)
  have bridge : ∀ {A B : EmbeddedDisk M} {rt : Bool → TutteSide M}, (∀ a, T.dart a ∈ range A.dart ∨ T.dart a ∈ range B.dart ∨ ∃ b, T.dart a = rt b) →
      range A.dart = range E.dart ∧ B = C ∨ range B.dart = range E.dart ∧ A = C →
      {q : Dart n | Own T E (q, false)}.ncard ≤ Nat.card (DiskDart C.filling.2) + 2 := fun {A B rt} hc h1 => by
    refine (go (range C.dart ∪ range rt) (toFinite _) ?_).trans ((ncard_union_le _ _).trans (add_le_add (range_card _) (hB ▸ range_card rt)))
    rintro t ⟨⟨a, ha⟩, ht⟩
    have h2 := hc a
    rw [ha] at h2
    rcases h1 with ⟨e, rfl⟩ | ⟨e, rfl⟩ <;> rcases h2 with h2 | h2 | ⟨b, h2⟩
    · exact (ht (e ▸ h2)).elim
    · exact .inl h2
    · exact .inr ⟨b, h2.symm⟩
    · exact .inl h2
    · exact (ht (e ▸ h2)).elim
    · exact .inr ⟨b, h2.symm⟩
  rcases g with ⟨_ | _, j⟩ | ⟨sd', runs⟩
  · obtain ⟨-, h⟩ := h
    obtain ⟨rt, h1⟩ := bridge_at hT h
    exact (bridge h1.cover (.inr ⟨rfl, rfl⟩)).trans (Nat.le_add_right _ _)
  · obtain ⟨-, D, hr, h⟩ := h
    obtain ⟨rt, h1⟩ := bridge_at hT h
    exact (bridge h1.cover (.inl ⟨(reroot_sd hr).1.symm, rfl⟩)).trans (Nat.le_add_right _ _)
  · obtain ⟨D, hr, h⟩ := h
    obtain ⟨rt, lk, h1⟩ := face_at hT h
    have hk : Nat.card (Fin (I01.runWord sd' runs).length × Bool) = 2 * ringSize (.face sd' runs) := by
      simp [ringSize, mul_comm]
    refine (go (range C.dart ∪ range rt ∪ range lk) (toFinite _) ?_).trans ((ncard_union_le _ _).trans
      (add_le_add ((ncard_union_le _ _).trans (add_le_add (range_card _) (hB ▸ range_card rt))) (hk ▸ range_card lk)))
    rintro t ⟨⟨a, ha⟩, ht⟩
    have h2 := h1.cover a
    rw [ha] at h2
    rcases h2 with h2 | h2 | ⟨b, h2⟩ | ⟨b, h2⟩
    · exact .inl (.inl h2)
    · exact (ht ((reroot_sd hr).1 ▸ h2)).elim
    · exact .inl (.inr ⟨b, h2.symm⟩)
    · exact .inr ⟨b, h2.symm⟩

section Main
variable {red : Bool} {e : PassageCase} {r P : ℝ} {y : TargetedSample} {J : JoinedDisk y.main.1 y.main.2} {d : ℕ}

/-- The variation of the later block is larger than the window; so this block is not empty. -/
theorem dip_large (he : e.Valid d) (hh : e.hasHelper = false) (hP : 0 < P) {R : PassageRecord} (hR : RegularRecord e r P R) :
    2 * (⌈(e.regime.D : ℝ)*P⌉ - 1) ≤ variation R.after.moves ∧ R.after.moves ≠ [] := by
  obtain ⟨-, -, -, -, -, -, h7, -, h9, -⟩ := hR
  have hb : e.kind = .none ∨ (⟨e.half.coordinate, true⟩ : S21.Bit) ≠ e.half := by
    by_cases hk : e.kind = .none
    · exact .inl hk
    · right
      have h1 : ¬ (e.kind = .positive ∨ e.kind = .negative) := by simpa [PassageCase.hasHelper] using hh
      have h2 := he.2.2.1
      have h3 : e.kind = .initialWall := by
        cases hh' : e.kind <;> simp_all
      have h4 := he.2.2.2.2.1 (.inr h3)
      intro h5
      have := congrArg S21.Bit.forward h5
      simp [h4] at this
  obtain ⟨i, -, hi⟩ := h9 _ hb
  have h6 := (abs_lt.1 (h7 1 e.half.coordinate)).1
  simp only [cutValue, ite_true] at hi
  have h8 := movesSum_le R.after.moves i e.half.coordinate
  have h10 : -((variation R.after.moves : ℤ) : ℝ) ≤ (movesSum (R.after.moves.take i) e.half.coordinate : ℝ) := by
    exact_mod_cast (abs_le.1 h8).1
  have v0 : (0:ℝ) < e.regime.v := by exact_mod_cast he.1.2.2.2.2.1
  have vD : 20 * (e.regime.v : ℝ) < e.regime.D := by exact_mod_cast he.1.2.2.2.2.2.1
  have vP := mul_pos v0 hP
  have vDP : 20 * (e.regime.v:ℝ) * P < e.regime.D * P := mul_lt_mul_of_pos_right vD hP
  have hc : ((⌈(e.regime.D : ℝ)*P⌉ : ℤ) : ℝ) < e.regime.D*P + 1 := Int.ceil_lt_add_one _
  push_cast at hi
  have h11 : 2 * ((e.regime.D : ℝ) * P) < ((variation R.after.moves : ℤ) : ℝ) := by linarith
  refine ⟨?_, fun h => ?_⟩
  · have : ((2 * (⌈(e.regime.D : ℝ)*P⌉ - 1) : ℤ) : ℝ) < ((variation R.after.moves : ℤ) : ℝ) := by push_cast at h11 ⊢; linarith
    exact_mod_cast this.le
  · rw [h] at h11; simp [variation] at h11; nlinarith

theorem block_card (hx : Coloured.ExactAt red J) {lo k : ℕ} {f : ℤ} (hl : lo + k ≤ y.trace.steps.length) :
    ((Finset.range k).biUnion fun j => Finset.univ.filter fun q : Dart (ST4.size J.index) =>
      Own ((drawnMain red y J).state (lo+j)) ((drawnMain red y J).state (lo+j+1)) (q, false)).card ≤
    (y.trace.block lo k f).moves.length * ((y.trace.block lo k f).moves.map stepSize).sum := by
  obtain ⟨w, -, -, wc, -⟩ := sample_walk (y := y) hx
  rw [P580.block_length _ hl]
  refine (Finset.card_biUnion_le_card_mul _ _ _ fun j hj => ?_).trans (by rw [Finset.card_range])
  have hj' := Finset.mem_range.1 hj
  have hs := List.getElem?_eq_getElem (show lo + j < y.trace.steps.length by omega)
  have h1 := own_card (w.geo (lo+j) (by omega)) (w.step (lo+j) (by omega))
  rw [ncard_eq_toFinset_card', toFinset_ofPred] at h1
  refine h1.trans ?_
  have h2 : (y.trace.block lo k f).moves[j]? = some (plainMove y.trace.steps[lo+j]) := by
    simp only [SegmentTrace.block, List.getElem?_map, List.getElem?_take_of_lt hj', List.getElem?_drop, hs]; rfl
  have h3 : stepSize (plainMove y.trace.steps[lo+j]) ∈ (y.trace.block lo k f).moves.map stepSize := List.mem_map.2 ⟨_, List.mem_of_getElem? h2, rfl⟩
  refine le_trans (le_of_eq ?_) (List.single_le_sum (fun _ _ => Nat.zero_le _) _ h3)
  rw [wc _ _ hs]
  simp [stepSize, stp, plainMove, hs]

theorem quiet_card (he : e.Valid d) (hh : e.hasHelper = false) (hJ : Coloured.joinedAt red y.main.2 = some J) (hi : 1 ≤ innerCut e r)
    (hd : Disjoint ((starHull (Coloured.interiorAt red J))^[3] (nearY red e r P y J)) (farY red e r P y J)) (hP : 0 < P) (hr : 0 < r)
    (h : Room e r P (targetedView e r y)) (hR : RegularRecord e r P (passageRecord e r P (targetedView e r y))) :
    (Finset.univ.filter fun q => q ∈ quietDartsY red e r P y J).card ≤ nameBound (passageRecord e r P (targetedView e r y)) := by
  have hx := exact_of hJ
  obtain ⟨w, w0, wl, wc, wD⟩ := sample_walk (y := y) hx
  have N := nums_of he hr hP h h hR rfl
  have F := sample_nf (red := red) (P := P) hh hx hi hd
  have hw := fun L hL => wall_win hR he.1 hP h h (L := L) hL
  have hdip := (dip_large he hh hP hR).1
  have hcut : outerCut e r false < y.base ∧ y.base + outerCut e r true < y.trace.steps.length := N.cut
  have io₁ := N.io₁
  have io₂ := N.io₂
  have c1 := block_card (f := -(outerCut e r false : ℤ)) hx (lo := y.base - outerCut e r false) (k := outerCut e r false - innerCut e r) (by omega)
  have c2 := block_card (f := (innerCut e r : ℤ)) hx (lo := y.base + innerCut e r) (k := outerCut e r true - innerCut e r) (by omega)
  change Nums y.trace y.trace y.base y.base _ _ _ _ _ at N
  change ∀ L, WinY e P (y.trace.label y.base e.half.coordinate) L → _ at hw
  simp only [show (targetedView e r y).trace = y.trace from rfl, show (targetedView e r y).base = y.base from rfl] at hw
  unfold nameBound
  change _ ≤ (y.trace.block _ _ _).moves.length * _ + (y.trace.block _ _ _).moves.length * _ + _
  set o₁ := outerCut e r false with ho₁
  set o₂ := outerCut e r true with ho₂
  set i := innerCut e r with hi'
  set t := y.base with ht
  have e1 : t - o₁ + (o₁ - i) + i = t := by omega
  have e2 : o₁ - i + i = o₁ := by omega
  have e3 : o₂ - i + i = o₂ := by omega
  have H := two_of (a := t - o₁) (a' := t - o₁) (n₁ := o₁ - i) (n₂ := o₂ - i) (i := i) w w wl wD rfl wc wc
    (by rw [e1, e2, e3]; exact N) (by rw [e1, e2, e3]; exact F) hi rfl (by rw [e1]; exact hw)
  obtain ⟨R, hRR⟩ := H.par_exists
  have hPar : Pars _ _ _ _ _ _ _ _ _ _ _ _ := hRR
  have cd0 : CapGeo ((drawnMain red y J).state 0) := w0 ▸ capGeo hx
  have m := (H.fit hPar cd0 cd0).toMatch
  rw [w0] at m
  have hret := fun x x' u u' h1 h2 => Two.mem_ret hPar (x := x) (x' := x') (u := u) (u' := u') h1 h2
  -- the darts at the slots of the window
  have c3 : ((Finset.Ico ((targetedView e r y).label e - (⌈(e.regime.D : ℝ)*P⌉ - 1)) ((targetedView e r y).label e + (⌈(e.regime.D : ℝ)*P⌉ - 1))).biUnion
      fun L => Finset.univ.filter fun q : Dart (ST4.size J.index) =>
        sd ((drawnMain red y J).state 0) (y.trace.height 0 - L).toNat = some (bs (JMap J) (q, false))).card ≤ variation (passageRecord e r P (targetedView e r y)).after.moves := by
    refine (Finset.card_biUnion_le_card_mul _ _ 1 fun L _ => Finset.card_le_one.2 fun q hq q' hq' => ?_).trans ?_
    · have h1 := (Finset.mem_filter.1 hq).2
      have h2 := (Finset.mem_filter.1 hq').2
      exact congrArg Prod.fst (tri_bit (Option.some.inj (h1.symm.trans h2)) rfl)
    · rw [mul_one, Int.card_Ico]; omega
  refine le_trans (Finset.card_le_card (t := _ ∪ _ ∪ _) fun q hq => ?_) ((Finset.card_union_le _ _).trans
    (add_le_add ((Finset.card_union_le _ _).trans (add_le_add c1 c2)) c3))
  have hq1 : q ∈ quietDarts red (Coloured.interiorAt red J) (nearY red e r P y J ∪ farY red e r P y J) := (Finset.mem_filter.1 hq).2
  obtain ⟨-, -, -, h1⟩ := m.quiet_dart hq1 (p := triangleCorner 0) (by rw [bary_corner]; simp)
  rcases h1 with ⟨x, x', hx', h1⟩ | ⟨-, -, -, L, hL, h1, -⟩
  · have h2 := (hret _ _ _ _ hx' h1).1
    refine Finset.mem_union_left _ ?_
    rcases hx' with ⟨k, hk, rfl, -⟩ | ⟨k, hk, rfl, -⟩
    · exact Finset.mem_union_left _ (Finset.mem_biUnion.2 ⟨k, Finset.mem_range.2 hk, Finset.mem_filter.2 ⟨Finset.mem_univ _, h2⟩⟩)
    · refine Finset.mem_union_right _ (Finset.mem_biUnion.2 ⟨k, Finset.mem_range.2 hk, Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_⟩⟩)
      rwa [show t - o₁ + (o₁ - i) + 2*i + k = t + i + k by omega] at h2
  · exact Finset.mem_union_right _ (Finset.mem_biUnion.2 ⟨L, Finset.mem_Ico.2 hL.2, Finset.mem_filter.2 ⟨Finset.mem_univ _, h1⟩⟩)

/-- The names of the quiet darts of one ordinary sample. -/
theorem names_exist (he : e.Valid d) (hh : e.hasHelper = false) (hJ : Coloured.joinedAt red y.main.2 = some J) (hi : 1 ≤ innerCut e r)
    (hd : Disjoint ((starHull (Coloured.interiorAt red J))^[3] (nearY red e r P y J)) (farY red e r P y J)) (hP : 0 < P) (hr : 0 < r)
    (h : Room e r P (targetedView e r y)) (hR : RegularRecord e r P (passageRecord e r P (targetedView e r y))) :
    ∃ x : Dart (ST4.size J.index) → ℕ, InjOn x (quietDartsY red e r P y J) ∧
      ∀ q ∈ quietDartsY red e r P y J, Listed (nameAll.apply (passageRecord e r P (targetedView e r y))) (x q) := by
  have hc := quiet_card he hh hJ hi hd hP hr h hR
  set Q := Finset.univ.filter fun q => q ∈ quietDartsY red e r P y J with hQ
  have hm : ∀ {q}, q ∈ quietDartsY red e r P y J → q ∈ Q := fun hq => Finset.mem_filter.2 ⟨Finset.mem_univ _, hq⟩
  refine ⟨fun q => if h : q ∈ Q then (Q.equivFin ⟨q, h⟩ : ℕ) else 0, fun q hq q' hq' h1 => ?_, fun q hq => ?_⟩
  · simp only [dite_eq_left (hm hq), dite_eq_left (hm hq')] at h1
    exact congrArg Subtype.val (Q.equivFin.injective (Fin.ext h1))
  · simp only [dite_eq_left (hm hq)]
    exact listed_all (dip_large he hh hP hR).2 ((Fin.is_lt _).trans_le hc)

end Main

end CriticalFK.P1492
