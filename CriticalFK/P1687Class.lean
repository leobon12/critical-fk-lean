import CriticalFK.P1681
import CriticalFK.P1680
import CriticalFK.P1647Chain

/-! P1687: the readings at a caller `n` which use only cuts with a property `e` ("early" cuts), and their parts. -/
noncomputable section
open Set MeasureTheory Filter Topology
open scoped Classical ENNReal NNReal
namespace CriticalFK.P1687
open I01 S08 P965 P1153 P1374 P1513 P1645 P1647
open P1680 (Parent Parts lowsAt)
open P1681 (Word Piece evalW numSum Legit Clock Atom ringNum Reach)

variable {Ω : Type} [MeasurableSpace Ω] {p : PrimaryData Ω} {ω : Ω} {m : MosaicMarks} {n : S12.Address} {h : ℕ} {e : MosaicTime → Prop}

/-- Readings at `n` which use side minima only between cuts with the property `e`. -/
inductive Old (p : PrimaryData Ω) (ω : Ω) (h : ℕ) (m : MosaicMarks) (n : S12.Address) (e : MosaicTime → Prop) : (ℕ → ℤ) → Prop
  | const (c : ℤ) : Old p ω h m n e fun _ => c
  | low {s t u} : IsCut h n t → IsCut h n u → e t → e u → Old p ω h m n e (lowAt (fun j => p.finite j ω) p.scale h m n t u s)
  | source : Old p ω h m n e fun j => sourceAt (p.finite j ω) n
  | sub {y y'} : Old p ω h m n e y → Old p ω h m n e y' → Old p ω h m n e fun j => y j - y' j
  | congr {y y'} : Old p ω h m n e y → y =ᶠ[atTop] y' → Old p ω h m n e y'
  | up {n₁ y} : Parent p ω h m n₁ n → KK p ω h m n₁ y → Old p ω h m n e y
  | slice {i ε a b t} {N : ℕ → ℕ} : (mosaicRequests h)[i]? = some (.chunk n ε a b) → (t = a ∨ t = b) → Neutral t →
      (∀ᶠ j in atTop, ∃ z e s runs, jumpAt (p.finite j ω) (p.scale j) h m n i z e ∧ e.step = .face s runs ∧ N j = runs.length) →
      Old p ω h m n e fun j => ⌊(N j : ℝ) * mosaicTime m t⌋₊
  | blue {a b t} : n = [] → .central a b ∈ mosaicRequests h → (t = a ∨ t = b) → Neutral t →
      Old p ω h m n e fun j => ⌊(palmBlue (p.finite j ω) : ℝ) * mosaicTime m t⌋₊
  | red {a b t} : n = [0] → .central a b ∈ mosaicRequests h → (t = a ∨ t = b) → Neutral t →
      Old p ω h m n e fun j => innerBefore (centralPanel (p.finite j ω)) ⌊(palmBlue (p.finite j ω) : ℝ) * mosaicTime m t⌋₊
  | inner {n₁ i ε a b t} {y : ℕ → ℤ} : (mosaicRequests h)[i]? = some (.chunk n₁ ε a b) → (t = a ∨ t = b) → Neutral t →
      (∀ᶠ j in atTop, ∃ z e s runs, BornAt (p.finite j ω) (p.scale j) h m n₁ n i z e ∧ e.step = .face s runs ∧
        y j = innerBefore (facePanel (p.finite j ω).2.1 z e) ⌊(runs.length : ℝ) * mosaicTime m t⌋₊) → Old p ω h m n e y

theorem Old.kk {y : ℕ → ℤ} (H : Old p ω h m n e y) : KK p ω h m n y := by
  induction H with
  | const c => exact .const n c
  | low h1 h2 _ _ => exact .low h1 h2
  | source => exact .source n
  | sub _ _ a b => exact .sub a b
  | congr _ he a => exact .congr a he
  | up H hy => obtain ⟨i, r, hr, ha, hj, hb⟩ := H; exact .up hr ha hj hy hb
  | slice hr ht hn hN => exact .slice rfl hr ht hn hN
  | blue h0 hr ht hn => subst h0; exact .blue rfl hr ht hn
  | red h0 hr ht hn => subst h0; exact .red rfl hr ht hn
  | inner hr ht hn hy => exact .inner rfl hr ht hn hy

theorem Old.mono {e' : MosaicTime → Prop} (he : ∀ t, e t → e' t) {y : ℕ → ℤ} (H : Old p ω h m n e y) : Old p ω h m n e' y := by
  induction H with
  | const c => exact .const c
  | low h1 h2 h3 h4 => exact .low h1 h2 (he _ h3) (he _ h4)
  | source => exact .source
  | sub _ _ a b => exact .sub a b
  | congr _ he a => exact .congr a he
  | up H hy => exact .up H hy
  | slice hr ht hn hN => exact .slice hr ht hn hN
  | blue h0 hr ht hn => exact .blue h0 hr ht hn
  | red h0 hr ht hn => exact .red h0 hr ht hn
  | inner hr ht hn hy => exact .inner hr ht hn hy

theorem clsOld (Z : Setting p ω h m) (n : S12.Address) (e : MosaicTime → Prop) : Cls (Old p ω h m n e) :=
  ⟨fun c => .const c, fun a b => .sub a b, fun a b => .congr a b, fun a => (Z.tame n _ a.kk).sharp Z.ready.base.scale⟩

/-- Difference of two parts. -/
theorem parts_sub (g : Ready p ω m) (hadm : eventuallyAdmissible p ω h m) {y₁ y₂ : ℕ → ℤ} {c₁ c₂ f₁ f₂ r₁ r₂}
    (P₁ : Parts p ω h m n y₁ c₁ f₁ r₁) (P₂ : Parts p ω h m n y₂ c₂ f₂ r₂) :
    Parts p ω h m n (fun j => y₁ j - y₂ j) (c₁ ++ c₂.map fun q => (-q.1, q.2)) (f₁ - f₂) fun j => r₁ j - r₂ j := by
  refine ⟨?_, ?_, ?_⟩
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

/-- **A reading in its parts**: a word `w` in side minima and sources, whose side minima at `n` are the list `c`, the source with the coefficient `f`,
and ring numbers `l`. -/
structure Dec (p : PrimaryData Ω) (ω : Ω) (h : ℕ) (m : MosaicMarks) (n : S12.Address) (y : ℕ → ℤ) (w : Word) (l : List Piece)
    (c : List (ℤ × F14.Side × MosaicTime × MosaicTime)) (f : ℤ) (r : ℕ → ℤ) : Prop where
  clock : ∀ a ∈ w, Clock h a.2
  seen : Seen false (fun j => p.finite j ω) p.scale h m n fun j => evalW (p.finite j ω) (p.scale j) h m w
  legit : ∀ a ∈ l, Legit p ω h n a
  eq : y =ᶠ[atTop] fun j => evalW (p.finite j ω) (p.scale j) h m w + numSum (p.finite j ω) (p.scale j) h m l
  parts : Parts p ω h m n (fun j => evalW (p.finite j ω) (p.scale j) h m w) c f r

theorem Dec.sub (g : Ready p ω m) (hadm : eventuallyAdmissible p ω h m) {y y' w w' l l' c c' f f' r r'}
    (D : Dec p ω h m n y w l c f r) (D' : Dec p ω h m n y' w' l' c' f' r') :
    Dec p ω h m n (fun j => y j - y' j) (w ++ w'.map fun a => (-a.1, a.2)) (l ++ l'.map fun a => (-a.1, a.2)) (c ++ c'.map fun q => (-q.1, q.2)) (f - f')
      fun j => r j - r' j := by
  have ew : ∀ j, evalW (p.finite j ω) (p.scale j) h m (w ++ w'.map fun a => (-a.1, a.2)) =
      evalW (p.finite j ω) (p.scale j) h m w - evalW (p.finite j ω) (p.scale j) h m w' := fun j => by
    rw [P1681.eval_append, P1681.eval_neg]; ring
  refine ⟨fun a ha => ?_, (D.seen.sub D'.seen).congr (.of_forall fun j => (ew j).symm), fun a ha => ?_, ?_, ?_⟩
  · rcases List.mem_append.1 ha with ha | ha
    · exact D.clock a ha
    · obtain ⟨a', ha', rfl⟩ := List.mem_map.1 ha; exact D'.clock a' ha'
  · rcases List.mem_append.1 ha with ha | ha
    · exact D.legit a ha
    · obtain ⟨a', ha', rfl⟩ := List.mem_map.1 ha; exact D'.legit a' ha'
  · filter_upwards [D.eq, D'.eq] with j q1 q2
    rw [ew, P1681.num_append, P1681.num_neg, q1, q2]; ring
  · have P := parts_sub g hadm D.parts D'.parts
    exact ⟨P.cuts, Filter.EventuallyEq.trans (.of_forall fun j => ew j) P.eq, P.rest⟩

theorem Dec.congr {y y' w l c f r} (D : Dec p ω h m n y w l c f r) (he : y =ᶠ[atTop] y') : Dec p ω h m n y' w l c f r :=
  ⟨D.clock, D.seen, D.legit, he.symm.trans D.eq, D.parts⟩

theorem dec_num {y : ℕ → ℤ} {b i t} (hl : Legit p ω h n (1, b, i, t)) (hy : ∀ᶠ j in atTop, y j = ringNum (p.finite j ω) (p.scale j) h m b i t) :
    Dec p ω h m n y [] [(1, b, i, t)] [] 0 fun _ => 0 :=
  ⟨by simp, .const n 0, by simpa using hl, hy.mono fun j hj => by simp [evalW, numSum, hj],
    by simp, .of_forall fun j => by simp [lowsAt, evalW], .inl ⟨0, .of_forall fun _ => rfl⟩⟩

/-- **Every reading of the class splits**, and its side minima at `n` are early. -/
theorem Old.split (g : Ready p ω m) (hadm : eventuallyAdmissible p ω h m) {y : ℕ → ℤ} (H : Old p ω h m n e y) :
    ∃ w l c f r, Dec p ω h m n y w l c f r ∧ ∀ q ∈ c, e q.2.2.1 ∧ e q.2.2.2 := by
  induction H with
  | const c =>
    exact ⟨[(c, .one)], [], [], 0, fun _ => c, ⟨by simp [Clock], (Seen.const n c).congr (.of_forall fun j => by simp [evalW, Atom.num]), by simp,
      .of_forall fun j => by simp [evalW, Atom.num, numSum], by simp, .of_forall fun j => by simp [lowsAt, evalW, Atom.num],
      .inl ⟨c, .of_forall fun _ => rfl⟩⟩, by simp⟩
  | @low s t u ht hu h1 h2 =>
    exact ⟨[(1, .low n t u s)], [], [(1, s, t, u)], 0, fun _ => 0, ⟨by simp [Clock, ht, hu],
      (Seen.low (s := s) ht hu).congr (.of_forall fun j => by simp [evalW, Atom.num, lowAt]), by simp,
      .of_forall fun j => by simp [evalW, Atom.num, numSum, lowAt], by simp [ht, hu],
      .of_forall fun j => by simp [lowsAt, evalW, Atom.num, lowAt], .inl ⟨0, .of_forall fun _ => rfl⟩⟩, by simp [h1, h2]⟩
  | source =>
    exact ⟨[(1, .source n)], [], [], 1, fun _ => 0, ⟨by simp [Clock], (Seen.source n).congr (.of_forall fun j => by simp [evalW, Atom.num]), by simp,
      .of_forall fun j => by simp [evalW, Atom.num, numSum], by simp, .of_forall fun j => by simp [lowsAt, evalW, Atom.num],
      .inl ⟨0, .of_forall fun _ => rfl⟩⟩, by simp⟩
  | sub _ _ ih ih' =>
    obtain ⟨w, l, c, f, r, D, hc⟩ := ih
    obtain ⟨w', l', c', f', r', D', hc'⟩ := ih'
    refine ⟨_, _, _, _, _, D.sub g hadm D', fun q hq => ?_⟩
    rcases List.mem_append.1 hq with h1 | h1
    · exact hc q h1
    · obtain ⟨q', h2, rfl⟩ := List.mem_map.1 h1
      exact hc' q' h2
  | congr _ he ih =>
    obtain ⟨w, l, c, f, r, D, hc⟩ := ih
    exact ⟨w, l, c, f, r, D.congr he, hc⟩
  | @up n₁ y H hy =>
    obtain ⟨w, l, h1, h2, h3, h4⟩ := P1681.split g hy
    obtain ⟨i, r, hr, ha, hj, hb⟩ := id H
    refine ⟨w, l, [], 0, _, ⟨h1, h2.up hr ha hj hb, fun a ha' => ⟨(h3 a ha').1, (h3 a ha').2.1, (h3 a ha').2.2.up g (i' := i) ?_⟩, h4,
      by simp, .of_forall fun j => by simp [lowsAt], .inr ⟨n₁, H, h2⟩⟩, by simp⟩
    exact hb.mono fun j ⟨z, e, s, k, q1, q2⟩ => ⟨z, e, q1, by rw [q2]; rfl⟩
  | @slice i ε a b t N hr ht hneu hN =>
    have hn : Here p ω n := hN.mono fun j ⟨z, e, s, runs, ⟨h1, _⟩, _⟩ => P1311.state_caller (Option.isSome_iff_exists.2 ⟨z, h1⟩)
    refine ⟨_, _, _, _, _, dec_num (b := false) (i := i) (t := t) ⟨⟨_, hr, .inr ⟨n, ε, a, b, rfl⟩, by simpa [MosaicRequest.times] using ht⟩, hneu,
      .outside g hr hn⟩ ?_, by simp⟩
    filter_upwards [hN] with j ⟨z, e, s, runs, h1, h2, h3⟩
    simp only [ringNum, P1681.ringLen_chunk hr h1 h2, h3, Bool.false_eq_true, ite_false]
  | @blue a b t h0 hr ht hneu =>
    subst h0
    obtain ⟨i, hr⟩ := List.getElem?_of_mem hr
    refine ⟨_, _, _, _, _, dec_num (b := false) (i := i) (t := t) ⟨⟨_, hr, .inl ⟨a, b, rfl⟩, by simpa [MosaicRequest.times] using ht⟩, hneu, (Reach.root hr).1⟩
      (.of_forall fun j => ?_), by simp⟩
    simp only [ringNum, P1681.ringLen_central hr, Bool.false_eq_true, ite_false]
  | @red a b t h0 hr ht hneu =>
    subst h0
    obtain ⟨i, hr⟩ := List.getElem?_of_mem hr
    refine ⟨_, _, _, _, _, dec_num (b := true) (i := i) (t := t) ⟨⟨_, hr, .inl ⟨a, b, rfl⟩, by simpa [MosaicRequest.times] using ht⟩, hneu, (Reach.root hr).2⟩
      (.of_forall fun j => ?_), by simp⟩
    rw [P1681.ringNum_central hr]
  | @inner n₁ i ε a b t y hr ht hneu hy =>
    refine ⟨_, _, _, _, _, dec_num (b := true) (i := i) (t := t) ⟨⟨_, hr, .inr ⟨n₁, ε, a, b, rfl⟩, by simpa [MosaicRequest.times] using ht⟩, hneu,
      .inside g hr (hy.mono fun j ⟨z, e, s, runs, h1, h2, _⟩ => ⟨z, e, h1, by rw [h2]; rfl⟩)⟩ ?_, by simp⟩
    filter_upwards [hy] with j ⟨z, e, s, runs, h1, h2, h3⟩
    rw [h3, P1681.ringNum_chunk hr h1.1 h2]

end CriticalFK.P1687
