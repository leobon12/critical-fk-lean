import CriticalFK.P1680Sum
import CriticalFK.P1645Places
import CriticalFK.P1483

/-! P1680: the line of bridge children: limit addresses, the unique parent, the length of a bridge child, and the parts of a reading. -/
noncomputable section
open Set MeasureTheory Filter Topology
open scoped Classical ENNReal NNReal
namespace CriticalFK.P1680
open I01 S08 P965 P1153 P1374 P1513 P1645

variable {Ω : Type} [MeasurableSpace Ω] {p : PrimaryData Ω} {ω : Ω} {m : MosaicMarks} {n n' : S12.Address} {h : ℕ}

theorem full (g : Ready p ω m) : P1483.Full p ω := fun A => g.conv.caller A

/-- The caller `n'` is cut off by a bridge at a designated jump of `n`. -/
def Parent (p : PrimaryData Ω) (ω : Ω) (h : ℕ) (m : MosaicMarks) (n n' : S12.Address) : Prop :=
  ∃ i r, (mosaicRequests h)[i]? = some r ∧ r.address = n ∧ r.isJump = true ∧
    ∀ᶠ j in atTop, ∃ z e s k, BornAt (p.finite j ω) (p.scale j) h m n n' i z e ∧ e.step = .bridge s k

theorem Parent.here (H : Parent p ω h m n n') : Here p ω n ∧ Here p ω n' := by
  obtain ⟨i, r, -, -, -, hb⟩ := H
  exact ⟨hb.mono fun j ⟨z, e, s, k, ⟨_, c, hc, _⟩, _⟩ => ⟨c, hc⟩, hb.mono fun j ⟨z, e, s, k, ⟨_, c, _, hc⟩, _⟩ => ⟨_, hc⟩⟩

theorem side_child (s : Bool) (b : List ℕ) (i : ℕ) : P873.child (S48.sideAddress s b) i = S48.sideAddress s (b ++ [i]) := by
  cases s <;> cases b <;> simp [P873.child, S48.sideAddress]

/-- The limit address of the child is a child of the limit address. -/
theorem Parent.kid (g : Ready p ω m) (H : Parent p ω h m n n') {a a' : S12.Address} (hf : P873.Follows p ω n a) (hf' : P873.Follows p ω n' a') :
    ∃ i, a' = P873.child a i := by
  obtain ⟨i, r, -, -, -, hb⟩ := H
  obtain ⟨j, ⟨z, e, s, k, ⟨⟨_, he⟩, c, hc, hc'⟩, _⟩, h1, h2, h3⟩ := (hb.and (hf.and (hf'.and (P1483.names_ev (full g) a')))).exists
  rw [trace_same h1] at he
  obtain ⟨q, hq⟩ := P1483.kid_name (h1.symm.trans hc) he
  exact ⟨q, (h3 _ _ (h2.symm.trans hc') hq).symm⟩

theorem Parent.kid_side (g : Ready p ω m) (H : Parent p ω h m n n') {s : Bool} {b : List ℕ} (hf' : P873.Follows p ω n' (S48.sideAddress s b)) :
    ∃ b' i, b = b' ++ [i] ∧ P873.Follows p ω n (S48.sideAddress s b') := by
  obtain ⟨a, v, -, hf⟩ := follow g.base n H.here.1
  obtain ⟨i, hi⟩ := H.kid g hf hf'
  rw [← P661.sideAddress_sideOf a] at hi hf
  rw [side_child] at hi
  have h1 := congrArg P661.sideOf hi
  have so : ∀ s b, P661.sideOf (S48.sideAddress s b) = (s, b) := fun s b => by cases s <;> cases b <;> rfl
  rw [so, so] at h1
  obtain ⟨e1, e2⟩ := Prod.mk.inj h1
  exact ⟨_, i, e2, by rw [e1]; exact hf⟩

/-- The parent is unique. -/
theorem Parent.unique (g : Ready p ω m) (hadm : eventuallyAdmissible p ω h m) {n₁ n₂ : S12.Address} (H₁ : Parent p ω h m n₁ n')
    (H₂ : Parent p ω h m n₂ n') : n₁ = n₂ := by
  obtain ⟨a', v, -, hf'⟩ := follow g.base n' H₁.here.2
  rw [← P661.sideAddress_sideOf a'] at hf'
  obtain ⟨b₁, i₁, e₁, f₁⟩ := H₁.kid_side g hf'
  obtain ⟨b₂, i₂, e₂, f₂⟩ := H₂.kid_side g hf'
  obtain ⟨rfl, -⟩ := List.append_inj' (e₁.symm.trans e₂) rfl
  obtain ⟨_, r₁, hr₁, ha₁, -⟩ := H₁
  obtain ⟨_, r₂, hr₂, ha₂, -⟩ := H₂
  obtain ⟨j, q1, q2, ⟨c, q3, -⟩, q4⟩ := (f₁.and (f₂.and ((full g (S48.sideAddress (P661.sideOf a').1 b₁)).and hadm))).exists
  have h1 := q4.2.2.2.2.2.2.2.2.2 r₁ (List.mem_of_getElem? hr₁) r₂ (List.mem_of_getElem? hr₂) _ le_rfl _ le_rfl c c
    (by rw [List.take_length, ha₁]; exact q1.trans q3) (by rw [List.take_length, ha₂]; exact q2.trans q3) rfl
  rwa [List.take_length, List.take_length, ha₁, ha₂] at h1

/-- Length of a bridge child: what the two sides of the parent lose, minus 2. -/
theorem bridge_length {x : PalmSample} {l : ℕ} {z e s k} (hz : mosaicState x n l = some z) (he : (mosaicTrace x n)[l]? = some e) (hs : e.step = .bridge s k) :
    (sideLen x n l .left : ℤ) + sideLen x n l .right = sideLen x n (l + 1) .left + sideLen x n (l + 1) .right + k + 2 := by
  obtain ⟨c, hc⟩ : ∃ c, mosaicCaller x n = some c := by
    obtain ⟨c, hc, -⟩ := Option.bind_eq_some_iff.mp hz
    exact ⟨c, hc⟩
  obtain ⟨z', hz', hv, -, -, h1⟩ := P872.step_data hc he
  cases hz.symm.trans hz'
  obtain ⟨-, -, -, hl, -⟩ := hv
  rw [hs] at hl
  simp only [lengthStep] at hl
  split_ifs at hl with h3
  have h4 := Option.some.inj hl
  have e1 : ∀ s, sideLen x n (l + 1) s = e.after.frame.lengths.get s := fun s => by simp only [sideLen, h1]; cases s <;> rfl
  have e2 : ∀ s, sideLen x n l s = z.frame.lengths.get s := fun s => by simp only [sideLen, hz]; cases s <;> rfl
  rw [e1, e1, e2, e2, ← h4]
  cases s <;> simp only [SideLengths.get, SideLengths.set] at h3 ⊢ <;> omega

/-- The length of a bridge child is a reading at the parent. -/
theorem Parent.rim (g : Ready p ω m) (H : Parent p ω h m n n') :
    Seen false (fun j => p.finite j ω) p.scale h m n fun j => rimLen (p.finite j ω) n' := by
  obtain ⟨i, r, hr, ha, hj, hb⟩ := H
  have hd := born_designated g (h := h) (n := n) (n' := n') (i := i) (hb.mono fun j ⟨z, e, s, k, h1, _⟩ => ⟨z, e, h1⟩)
  refine (((((Seen.before hr ha hj .left).add (Seen.before hr ha hj .right)).sub (Seen.after hr ha hj .left)).sub
    (Seen.after hr ha hj .right)).subc 2).congr ?_
  filter_upwards [hd, hb] with j h1 ⟨z, e, s, k, ⟨⟨hz, he⟩, c, _, hc⟩, hs⟩
  have h2 := bridge_length hz he hs
  have h3 := (step_lengths hz he).1 s k hs
  rw [after_eq h1, rimLen_eq hc, P505.detachedCaller_disk, h3]
  omega

/-- A sum of side minima. -/
def lowsAt (p : PrimaryData Ω) (ω : Ω) (h : ℕ) (m : MosaicMarks) (n : S12.Address) (c : List (ℤ × F14.Side × MosaicTime × MosaicTime)) (j : ℕ) : ℤ :=
  (c.map fun q => q.1 * lowAt (fun j => p.finite j ω) p.scale h m n q.2.2.1 q.2.2.2 q.2.1 j).sum

/-- The parts of a reading: side minima, the source, and the rest, which is constant or a reading at the parent. -/
structure Parts (p : PrimaryData Ω) (ω : Ω) (h : ℕ) (m : MosaicMarks) (n : S12.Address) (y : ℕ → ℤ)
    (c : List (ℤ × F14.Side × MosaicTime × MosaicTime)) (f : ℤ) (y' : ℕ → ℤ) : Prop where
  cuts : ∀ q ∈ c, IsCut h n q.2.2.1 ∧ IsCut h n q.2.2.2
  eq : y =ᶠ[atTop] fun j => lowsAt p ω h m n c j + f * sourceAt (p.finite j ω) n + y' j
  rest : Fixed y' ∨ ∃ n₁, Parent p ω h m n₁ n ∧ Seen false (fun j => p.finite j ω) p.scale h m n₁ y'

theorem parts_of (g : Ready p ω m) (hadm : eventuallyAdmissible p ω h m) {ring : Bool} (hring : ring = false) {y : ℕ → ℤ}
    (hy : Seen ring (fun j => p.finite j ω) p.scale h m n y) : ∃ c f y', Parts p ω h m n y c f y' := by
  induction hy with
  | const n c => exact ⟨[], 0, fun _ => c, by simp, .of_forall fun j => by simp [lowsAt], .inl ⟨c, .of_forall fun _ => rfl⟩⟩
  | @low n s t u ht hu =>
    exact ⟨[(1, s, t, u)], 0, fun _ => 0, by simp [ht, hu], .of_forall fun j => by simp [lowsAt], .inl ⟨0, .of_forall fun _ => rfl⟩⟩
  | source n => exact ⟨[], 1, fun _ => 0, by simp, .of_forall fun j => by simp [lowsAt], .inl ⟨0, .of_forall fun _ => rfl⟩⟩
  | @sub n y₁ y₂ _ _ ih₁ ih₂ =>
    obtain ⟨c₁, f₁, r₁, P₁⟩ := ih₁
    obtain ⟨c₂, f₂, r₂, P₂⟩ := ih₂
    refine ⟨c₁ ++ c₂.map fun q => (-q.1, q.2), f₁ - f₂, fun j => r₁ j - r₂ j, ?_, ?_, ?_⟩
    · intro q hq
      rcases List.mem_append.1 hq with h1 | h1
      · exact P₁.cuts q h1
      · obtain ⟨q', h2, rfl⟩ := List.mem_map.1 h1
        exact P₂.cuts q' h2
    · have neg : ∀ (c : List (ℤ × F14.Side × MosaicTime × MosaicTime)) j, lowsAt p ω h m n (c.map fun q => (-q.1, q.2)) j = - lowsAt p ω h m n c j := fun c j => by
        induction c with
        | nil => simp [lowsAt]
        | cons q c ih =>
          simp only [lowsAt, List.map_cons, List.sum_cons] at ih ⊢
          rw [ih]; ring
      filter_upwards [P₁.eq, P₂.eq] with j h1 h2
      have h3 : lowsAt p ω h m n (c₁ ++ c₂.map fun q => (-q.1, q.2)) j = lowsAt p ω h m n c₁ j - lowsAt p ω h m n c₂ j := by
        rw [sub_eq_add_neg, ← neg]
        simp only [lowsAt, List.map_append, List.sum_append]
      rw [h1, h2, h3]; ring
    · rcases P₁.rest with ⟨a, ha⟩ | ⟨n₁, H₁, s₁⟩ <;> rcases P₂.rest with ⟨b, hb⟩ | ⟨n₂, H₂, s₂⟩
      · exact .inl ⟨a - b, (ha.and hb).mono fun j hj => by simp only [hj.1, hj.2]⟩
      · exact .inr ⟨n₂, H₂, ((Seen.const n₂ a).sub s₂).congr (ha.mono fun j hj => by simp only [hj])⟩
      · exact .inr ⟨n₁, H₁, (s₁.sub (Seen.const n₁ b)).congr (hb.mono fun j hj => by simp only [hj])⟩
      · obtain rfl := H₁.unique g hadm H₂
        exact .inr ⟨n₁, H₁, s₁.sub s₂⟩
  | congr _ he ih =>
    obtain ⟨c, f, r, P⟩ := ih
    exact ⟨c, f, r, P.cuts, he.symm.trans P.eq, P.rest⟩
  | @up n n' i r y hr ha hj hs hb _ =>
    subst hring
    exact ⟨[], 0, y, by simp, .of_forall fun j => by simp [lowsAt], .inr ⟨n, ⟨i, r, hr, ha, hj, hb⟩, hs⟩⟩
  | slice h0 => rw [hring] at h0; cases h0
  | blue h0 => rw [hring] at h0; cases h0
  | red h0 => rw [hring] at h0; cases h0
  | inner h0 => rw [hring] at h0; cases h0

/-- At a caller which does not exist all readings are constant. -/
theorem none_fixed (hn : ∀ᶠ j in atTop, mosaicCaller (p.finite j ω) n = none) {ring : Bool} (hring : ring = false) {y : ℕ → ℤ}
    (hy : Seen ring (fun j => p.finite j ω) p.scale h m n y) : Fixed y := by
  induction hy with
  | const n c => exact ⟨c, .of_forall fun _ => rfl⟩
  | low => exact ⟨0, hn.mono fun j hj => by simp only [lowAt]; rw [low_none hj]; rfl⟩
  | source n => exact ⟨0, hn.mono fun j hj => by simp [sourceAt, hj]⟩
  | sub _ _ ih₁ ih₂ =>
    obtain ⟨a, ha⟩ := ih₁ hn
    obtain ⟨b, hb⟩ := ih₂ hn
    exact ⟨a - b, (ha.and hb).mono fun j hj => by simp only [hj.1, hj.2]⟩
  | congr _ he ih =>
    obtain ⟨a, ha⟩ := ih hn
    exact ⟨a, (ha.and he).mono fun j hj => hj.2.symm.trans hj.1⟩
  | up _ _ _ _ hb _ =>
    obtain ⟨j, ⟨z, e, s, k, ⟨_, c, _, hc⟩, _⟩, h0⟩ := (hb.and hn).exists
    rw [h0] at hc; cases hc
  | slice h0 => rw [hring] at h0; cases h0
  | blue h0 => rw [hring] at h0; cases h0
  | red h0 => rw [hring] at h0; cases h0
  | inner h0 => rw [hring] at h0; cases h0

end CriticalFK.P1680
