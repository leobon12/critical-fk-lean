import CriticalFK.P1948Truth

/-! P1948: one sample of a surface. What a certified code gives at all large sizes, from the statements on places (gaps 4 and 6 of the plan). -/
noncomputable section
open Set MeasureTheory ProbabilityTheory Filter Topology IGBlueprint
open scoped ENNReal NNReal Classical
namespace CriticalFK.P1948
open I01 P701 P1432 P1586 P1768

/-- A positive caller with a boundary and a fresh source; not one of the two central callers. -/
def DiskAt (v : SurfaceInput) (a : S12.Address) : Prop :=
  a ≠ [] ∧ a ≠ [0] ∧ ∃ p, P598.nodeAt v a = some p ∧ p.2.1 = true ∧ 0 < P598.perimOf p ∧ P598.sourceOf p ≠ 0

theorem DiskAt.of_around {K : Set ℂ} {U : Window} {v : SurfaceInput} {a : S12.Address} (h : DiskAround K U v a) : DiskAt v a := by
  obtain ⟨h1,h2,p,h3,h4,h5,h6,-⟩ := h
  exact ⟨h1,h2,p,h3,h4,h5,h6⟩

theorem bit_none (q : ℕ) {m n : ℕ} (h : (named m).1.1[n.unpair.1]? = none) : (ruleOf q).bit m (n+1) = coverBit (named m).1 := by
  change bitOf m (n+1) = _
  simp only [bitOf, h]

theorem bit_some (q : ℕ) {m n : ℕ} {w} (h : (named m).1.1[n.unpair.1]? = some w) : (ruleOf q).bit m (n+1) = memberBit w.1 n.unpair.2 := by
  change bitOf m (n+1) = _
  simp only [bitOf, h]

theorem ok_some (q : ℕ) {m n : ℕ} {w} (h : (named m).1.1[n.unpair.1]? = some w) :
    (ruleOf q).ok m (n+1) = {c | Held c.2 (memberAddress w.1 n.unpair.2) w.2.1} := by
  change okOf m (n+1) = _
  simp only [okOf, h]

section Sample
variable {Ω : Type} [MeasurableSpace Ω]

/-- What the gaps 3, 4, 6 give at one sample and all large sizes for a certified code: the disk of the block, the answers, and the places. -/
structure Ready (x : RawSurfaceData Ω) (T : CostUnits) (ω : Ω) (a : S12.Address) (u : Bool) (v : ℕ → ℝ≥0∞) (j : ℕ)
    (d : FanCaller (ST1.representative (x.primary.finite j ω).2.1.1.1)) : Prop where
  caller : finiteCaller (x.primary.finite j ω) a = some d
  blue : d.disk.blue = u
  coord : v = reading (x.primary.finite j ω).2.1 d (fun l => T.passage l j,fun l => T.length l j)

/-- From some number of bits on, a certificate puts all pieces at their places and covers the disk. -/
theorem cert_places {x : RawSurfaceData Ω} {T : CostUnits} {ω : Ω} {a : S12.Address} {u : Bool} (h4 : ∀ (w : Piece) (v U : ℕ),
      closure (ballUnion v) ⊆ ballUnion U → ∃ N, ∀ᶠ j in atTop, ∀ d, finiteCaller (x.primary.finite j ω) a = some d →
      (∀ n < N, Member (x.primary.finite j ω).2.1 d w n →
        P598.core .marks (surfaceInput x ω) (P598.below' a (memberAddress w n)) ⊆ closure (ballUnion v)) →
      gaugePlacement .marks x ω j '' star (x.primary.finite j ω).2.1 d.disk (pieceCell (x.primary.finite j ω).2.1 d w) ⊆ ballUnion U)
    {q m k : ℕ} (hs : Sound (named m).1 k) : ∃ N, ∀ᶠ j in atTop, ∀ d v, Ready x T ω a u v j d →
      (ruleOf q).Cert N m (u,turned (content (surfaceInput x ω) a)) v →
      Placed (x.primary.finite j ω).2.1 d (named m).1 (gaugePlacement .marks x ω j) ∧ Covers (x.primary.finite j ω).2.1 d (named m).1 := by
  -- one bound for each entry of the list
  have key : ∀ i : ℕ, ∃ N, ∀ᶠ j in atTop, ∀ w, (named m).1.1[i]? = some w → ∀ d v, Ready x T ω a u v j d →
      (ruleOf q).Cert N m (u,turned (content (surfaceInput x ω) a)) v →
      gaugePlacement .marks x ω j '' star (x.primary.finite j ω).2.1 d.disk (pieceCell (x.primary.finite j ω).2.1 d w.1) ⊆ ballUnion w.2.2 := by
    intro i
    cases hi : (named m).1.1[i]? with
    | none => exact ⟨0,.of_forall fun j w hw => by cases hw⟩
    | some w =>
      obtain ⟨N,hN⟩ := h4 w.1 w.2.1 w.2.2 (hs w (List.mem_of_getElem? hi)).1
      refine ⟨(Finset.range N).sup (fun s => Nat.pair i s) + 2,hN.mono fun j hj w' hw' d v hd hc => ?_⟩
      cases hw'
      refine hj d hd.caller fun n hn hm => ?_
      have h1 : Nat.pair i n + 1 < (Finset.range N).sup (fun s => Nat.pair i s) + 2 := by
        have := Finset.le_sup (f := fun s => Nat.pair i s) (Finset.mem_range.2 hn)
        omega
      have h2 := hc _ h1
      have e1 : (ruleOf q).bit m (Nat.pair i n + 1) = memberBit w.1 n := by
        change bitOf m (Nat.pair i n + 1) = _
        simp only [bitOf, Nat.unpair_pair, hi]
      have e2 : (ruleOf q).ok m (Nat.pair i n + 1) = {c | Held c.2 (memberAddress w.1 n) w.2.1} := by
        change okOf m (Nat.pair i n + 1) = _
        simp only [okOf, Nat.unpair_pair, hi]
      rw [e1, e2, hd.coord] at h2
      rcases h2 with h2 | h2
      · exact absurd hm (member_of_small _ _ _ h2)
      · exact (held_iff _ _ _ _).1 h2
  choose N hN using key
  let M := (Finset.range (named m).1.1.length).sup N + 1
  refine ⟨M,?_⟩
  filter_upwards [(Finset.eventually_all (Finset.range (named m).1.1.length)).2 fun i _ => hN i] with j hj d v hd hc
  constructor
  · intro w hw
    obtain ⟨i,hi,hiw⟩ := List.mem_iff_getElem.1 hw
    refine hj i (Finset.mem_range.2 hi) w (hiw ▸ List.getElem?_eq_getElem hi) d v hd fun n hn => hc n (hn.trans_le ?_)
    exact (Finset.le_sup (f := N) (Finset.mem_range.2 hi)).trans (Nat.le_succ _)
  · have h1 := hc 0 (Nat.succ_pos _)
    rcases h1 with h1 | h1
    · rw [hd.coord] at h1
      exact covers_of_small _ _ _ h1
    · exact absurd h1 (notMem_empty _)

/-- Ends and confinement of a fitting code at one sample. -/
theorem ends_ready {x : RawSurfaceData Ω} {ω : Ω} {a : S12.Address} {u : Bool} {q m k : ℕ}
    (h6 : ∀ A : Set ST1.Sphere,
      (Room (surfaceInput x ω) a A → ∀ᶠ j in atTop, ∀ d, finiteCaller (x.primary.finite j ω) a = some d →
        Within (x.primary.finite j ω).2.1 d (gaugePlacement .marks x ω j) A) ∧
      (¬ Room (surfaceInput x ω) a A → ∀ δ : ℝ, 0 < δ → ∀ᶠ j in atTop, ∀ d, finiteCaller (x.primary.finite j ω) a = some d →
        Beyond (x.primary.finite j ω).2.1 d (gaugePlacement .marks x ω j) A δ))
    (hf : Fit q m k (u,turned (content (surfaceInput x ω) a))) :
    ∀ᶠ j in atTop, ∀ d, finiteCaller (x.primary.finite j ω) a = some d →
      Within (x.primary.finite j ω).2.1 d (gaugePlacement .marks x ω j) (tests q k).confinement ∧
      ∀ (n : ℕ) (A : Set ST1.Sphere × Set ST1.Sphere), (tests q k).loops[n]? = some A →
        ((2*n ∉ (named m).1.2 → Within (x.primary.finite j ω).2.1 d (gaugePlacement .marks x ω j) A.1) ∧
          (2*n+1 ∉ (named m).1.2 → Within (x.primary.finite j ω).2.1 d (gaugePlacement .marks x ω j) A.2)) ∧
        (2*n ∈ (named m).1.2 → Beyond (x.primary.finite j ω).2.1 d (gaugePlacement .marks x ω j) A.1 (P705.slack k)) ∧
        (2*n+1 ∈ (named m).1.2 → Beyond (x.primary.finite j ω).2.1 d (gaugePlacement .marks x ω j) A.2 (P705.slack k)) := by
  obtain ⟨-,-,-,hr,he⟩ := hf
  have one : ∀ (A : Set ST1.Sphere) (s : ℕ), (s ∈ (named m).1.2 ↔ ¬ Roomy (turned (content (surfaceInput x ω) a)) A) →
      ∀ᶠ j in atTop, ∀ d, finiteCaller (x.primary.finite j ω) a = some d →
        (s ∉ (named m).1.2 → Within (x.primary.finite j ω).2.1 d (gaugePlacement .marks x ω j) A) ∧
        (s ∈ (named m).1.2 → Beyond (x.primary.finite j ω).2.1 d (gaugePlacement .marks x ω j) A (P705.slack k)) := by
    intro A s hs
    rw [room_iff] at hs
    by_cases hA : Room (surfaceInput x ω) a A
    · exact ((h6 A).1 hA).mono fun j hj d hd => ⟨fun _ => hj d hd,fun h => absurd hA (hs.1 h)⟩
    · exact ((h6 A).2 hA _ (P705.slack_pos k)).mono fun j hj d hd => ⟨fun h => absurd (hs.2 hA) h,fun _ => hj d hd⟩
  have all : ∀ᶠ j in atTop, ∀ n ∈ Finset.range (tests q k).loops.length, ∀ A, (tests q k).loops[n]? = some A →
      ∀ d, finiteCaller (x.primary.finite j ω) a = some d →
        ((2*n ∉ (named m).1.2 → Within (x.primary.finite j ω).2.1 d (gaugePlacement .marks x ω j) A.1) ∧
          (2*n+1 ∉ (named m).1.2 → Within (x.primary.finite j ω).2.1 d (gaugePlacement .marks x ω j) A.2)) ∧
        (2*n ∈ (named m).1.2 → Beyond (x.primary.finite j ω).2.1 d (gaugePlacement .marks x ω j) A.1 (P705.slack k)) ∧
        (2*n+1 ∈ (named m).1.2 → Beyond (x.primary.finite j ω).2.1 d (gaugePlacement .marks x ω j) A.2 (P705.slack k)) := by
    refine (Finset.eventually_all _).2 fun n _ => ?_
    cases hA : (tests q k).loops[n]? with
    | none => exact .of_forall fun j A h => by cases h
    | some A =>
      filter_upwards [one A.1 _ (he n A hA).1,one A.2 _ (he n A hA).2] with j h1 h2 B hB d hd
      cases hB
      exact ⟨⟨(h1 d hd).1,(h2 d hd).1⟩,(h1 d hd).2,(h2 d hd).2⟩
  filter_upwards [all,(h6 _).1 ((room_iff _ _ _).1 hr)] with j h1 h2 d hd
  exact ⟨h2 d hd,fun n A hA => h1 n (Finset.mem_range.2 (List.getElem?_eq_some_iff.1 hA).1) A hA d hd⟩

/-- Codes for every buffer: from a finite cover by small pieces. -/
theorem fine_codes {x : RawSurfaceData Ω} {T : CostUnits} {ω : Ω} {a : S12.Address} {u : Bool} {v : ℕ → ℕ → ℝ≥0∞}
    (h1 : ∀ᶠ j in atTop, ∃ d, Ready x T ω a u (v j) j d) {q k : ℕ} {l : List (Piece × ℕ × ℕ)} (w1 : Sound (l,[]) k)
    (w2 : ∀ᶠ j in atTop, ∀ d, finiteCaller (x.primary.finite j ω) a = some d → Covers (x.primary.finite j ω).2.1 d (l,[]))
    (w3 : ∀ w ∈ l, ∀ n, ∀ᶠ j in atTop, ∀ d, finiteCaller (x.primary.finite j ω) a = some d → Member (x.primary.finite j ω).2.1 d w.1 n →
      P598.core .marks (surfaceInput x ω) (P598.below' a (memberAddress w.1 n)) ⊆ closure (ballUnion w.2.1))
    (hr : Roomy (turned (content (surfaceInput x ω) a)) (tests q k).confinement) :
    ∃ m, Fit q m k (u,turned (content (surfaceInput x ω) a)) ∧
      ∀ n, ∀ᶠ j in atTop, v j ((ruleOf q).bit m n) ≤ 1 / 2 ∨ (u,turned (content (surfaceInput x ω) a)) ∈ (ruleOf q).ok m n := by
  let R := Roomy (turned (content (surfaceInput x ω) a))
  let m := Encodable.encode (((l,endList R q k),k,u) : Code × ℕ × Bool)
  have hn : named m = ((l,endList R q k),k,u) := named_encode _
  have hcov : ∀ᶠ j in atTop, v j (coverBit (named m).1) ≤ 1 / 2 := by
    filter_upwards [h1, w2] with j ⟨d,j1⟩ j2
    rw [j1.coord, reading_cover, hn, ite_eq_left (show Covers _ d (l,endList R q k) from j2 d j1.caller)]
    exact bot_le
  refine ⟨m,⟨by rw [hn],by rw [hn],by rw [hn]; exact w1,hr,by rw [hn]; exact endList_right _ _ _ _⟩,fun n => ?_⟩
  cases n with
  | zero => exact hcov.mono fun j hj => Or.inl hj
  | succ n =>
    cases hi : l[n.unpair.1]? with
    | none =>
      have e1 := bit_none q (m := m) (n := n) (by rw [hn]; exact hi)
      exact hcov.mono fun j hj => Or.inl (by rw [e1]; exact hj)
    | some w =>
      have hw : (named m).1.1[n.unpair.1]? = some w := by rw [hn]; exact hi
      filter_upwards [h1, w3 w (List.mem_of_getElem? hi) n.unpair.2] with j ⟨d,j1⟩ j2
      rw [bit_some q hw, ok_some q hw, j1.coord, reading_member]
      by_cases hm : Member (x.primary.finite j ω).2.1 d w.1 n.unpair.2
      · exact Or.inr ((held_iff _ _ _ _).2 (j2 d j1.caller hm))
      · exact Or.inl (by rw [ite_eq_right hm]; exact bot_le)

end Sample
end CriticalFK.P1948
