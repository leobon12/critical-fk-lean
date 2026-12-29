import CriticalFK.P2015Place
import CriticalFK.P1984Swap

/-! P2015. Two charts with one key at the same marks: equal sides give equal layouts, and equal births give equal rims. -/
noncomputable section
open Set
open scoped Classical BigOperators
namespace CriticalFK.P2015
open I01 P1923
open P1752 (pieceOf reqs)
open P1302 (callers)

variable {c : FiniteChartCode} {P : ℝ} {m : MosaicMarks} {x y : PalmSample}

/-- Times are the same steps. -/
theorem Duo.time (D : Duo c P m x m y) {a : S12.Address} {t : MosaicTime} (h : ValidTime x P (reqs c) m a t) (h' : ValidTime y P (reqs c) m a t) :
    requestStep x P (reqs c) m a t = requestStep y P (reqs c) m a t := by
  cases t with
  | start | mark => rfl
  | stop => exact absurd rfl h.2.1
  | beforeJump i =>
    obtain ⟨r, h1, h2, -, h3, -⟩ := P1959.named D.left.1 (h.2.2 i (.inl rfl))
    obtain ⟨r', h1', -, -, h3', -⟩ := P1959.named D.right.1 (h'.2.2 i (.inl rfl))
    obtain rfl := Option.some.inj (h1.symm.trans h1')
    rw [h3, h3', D.first h1 (.inr h2)]
  | afterJump i =>
    obtain ⟨r, h1, h2, -, -, h3⟩ := P1959.named D.left.1 (h.2.2 i (.inr rfl))
    obtain ⟨r', h1', -, -, -, h3'⟩ := P1959.named D.right.1 (h'.2.2 i (.inr rfl))
    obtain rfl := Option.some.inj (h1.symm.trans h1')
    rw [h3, h3', D.last h1 (.inr h2)]

theorem Duo.start (D : Duo c P m x m y) {i : ℕ} {r : MosaicRequest} (hi : (reqs c)[i]? = some r) :
    (pieceOf c x P m i r).first = (pieceOf c y P m i r).first := by
  by_cases h : r.isSweep = true ∨ r.isJump = true
  · exact D.first hi h
  have hv := (P1752.piece_valid D.left.1 hi).1.2.2.2
  have hv' := (P1752.piece_valid D.right.1 hi).1.2.2.2
  rw [P562.readMosaicPiece_request] at hv hv'
  cases r with
  | fresh | central => rfl
  | terminal a t => exact D.time hv.1 hv'.1
  | _ => simp [MosaicRequest.isSweep, MosaicRequest.isJump] at h

/-- **Equal sides, equal layouts.** -/
theorem Duo.layout (D : Duo c P m x m y) (h : (H22.layout c P m x).map Prod.fst = (H22.layout c P m y).map Prod.fst) :
    H22.layout c P m x = H22.layout c P m y := by
  refine List.ext_getElem? fun i => ?_
  have hi := congrArg (fun l : List (List F14.Side) => l[i]?) h
  unfold H22.layout P1751.piecesOf at hi ⊢
  simp only [List.getElem?_map, P865.pieces_get, P865.pieceAt] at hi ⊢
  cases hr : (reqs c)[i]? with
  | none =>
    have hr : (mosaicRequests c.key.requests)[i]? = none := hr
    simp [hr]
  | some r =>
    have hs := D.start hr
    have hr : (mosaicRequests c.key.requests)[i]? = some r := hr
    simp only [hr, Option.map_some, Option.some.injEq, Prod.mk.injEq] at hi ⊢
    exact ⟨hi, hs⟩

theorem root_perim {z : PalmSample} (hx : H22.Whole c P m z) :
    ([] ∈ callers c → P1598.perim z [] 0 = palmBlue z) ∧ ([0] ∈ callers c → P1598.perim z [0] 0 = palmRed z) := by
  obtain ⟨pair, hp⟩ := P1960.root_cut hx.1
  obtain ⟨-, h3, h4, -⟩ := P874.central_split z hp
  constructor <;> intro ha <;> obtain ⟨d, hd⟩ := P1920.caller_some hx ha <;> have hd' := hd <;> unfold mosaicCaller at hd' <;> rw [hp] at hd'
  · have : d = freshCaller z.2.1 pair.1 true := (Option.some.inj hd').symm
    rw [← h3]; simp [P1598.perim, mosaicState, hd, this, freshCaller]
  · have : d = freshCaller z.2.1 pair.2 true := (Option.some.inj hd').symm
    rw [← h4]; simp [P1598.perim, mosaicState, hd, this, freshCaller]

/-- The size of a child is the size of the jump at which it is born. -/
theorem kid_perim {z : PalmSample} (hx : H22.Whole c P m z) {a : S12.Address} (ha : a ∈ callers c) (h1 : a ≠ []) (h2 : a ≠ [0])
    {i : ℕ} {r : MosaicRequest} (B : P1986.By c P m z a i r) :
    ∃ e, (mosaicTrace z r.address)[(pieceOf c z P m i r).first]? = some e ∧ P1598.perim z a 0 = e.step.child := by
  obtain ⟨d', l, e, h3, h4, h5, h6⟩ := P1920.child_some hx ha h1 h2
  have h7 := P1921.piece_desig (P1921.st_of hx) B.get B.jump
  have hl : l = (pieceOf c z P m i r).first := by
    have := B.step
    rw [h4, ← B.addr] at this
    exact Option.some.inj (this.trans h7)
  have he : (mosaicTrace z r.address)[l]? = some e := by rw [B.addr]; simpa [mosaicTrace, h3] using h5
  refine ⟨e, hl ▸ he, ?_⟩
  have : (detachedCaller z.2.1 d' e).disk = e.child := by
    unfold detachedCaller
    split
    · rfl
    · dsimp only; split_ifs <;> rfl
  rw [(P1984.good_at he).1]
  simp [P1598.perim, mosaicState, h6, this]

/-- **The callers have the same sizes.** -/
theorem Duo.perim (D : Duo c P m x m y) (hD : P1893.Draft c P m x) (K : P1893.SameKind c P m x P m y) {a : S12.Address} (ha : a ∈ callers c) :
    P1598.perim x a 0 = P1598.perim y a 0 := by
  by_cases h1 : a = []
  · subst h1; rw [(root_perim D.left).1 ha, (root_perim D.right).1 ha, D.roots.1]
  by_cases h2 : a = [0]
  · subst h2; rw [(root_perim D.left).2 ha, (root_perim D.right).2 ha, D.roots.2]
  obtain ⟨i, r, B⟩ := P1986.by_ex hD ha h1 h2
  have B' : P1986.By c P m y a i r := ⟨B.get, B.jump, B.addr, (K.child a ha h1 h2 i (List.getElem?_eq_some_iff.1 B.get).1).2 B.step⟩
  obtain ⟨e, he, hp⟩ := kid_perim D.left ha h1 h2 B
  obtain ⟨e', he', hp'⟩ := kid_perim D.right ha h1 h2 B'
  rw [hp, hp']
  rcases D.size B.get B.jump he he' with ⟨s, s', k, q1, q2⟩ | ⟨s, s', R, R', q1, q2, -, q4⟩
  · rw [q1, q2]; rfl
  · rw [q1, q2]; exact q4

/-- **The rims of the births have the same lengths.** -/
theorem Duo.rim (D : Duo c P m x m y) (hD : P1893.Draft c P m x) (K : P1893.SameKind c P m x P m y) {b : S12.Address} (hb : b ∈ callers c) :
    P1751.rimLen y b = P1751.rimLen x b := by
  obtain ⟨d, hd⟩ := P1920.caller_some D.left hb
  obtain ⟨d', hd'⟩ := P1920.caller_some D.right hb
  have h1 := P1598.birth_perim D.left.1 hb hd
  have h2 := P1598.birth_perim D.right.1 hb hd'
  simp only [P1751.rimLen, hd, hd', Option.map_some, Option.getD_some]
  rw [h1, h2, K.birth b hb, D.perim hD K (P1598.birth_data D.left.1 hb hd).1]

end CriticalFK.P2015
