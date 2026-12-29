import CriticalFK.P2239Disk
import CriticalFK.P1487Rim

/-! P2239: the scene. If the base of a triangle near Z is used up by a sweep or a terminal, this piece has a corner of the triangle in its cell (`corner_cell`), so it belongs to the
block (`in_block`). Hence an open label near Z which nobody in the block uses up is used up by no sweep and no terminal at all (`lone_of`). -/
noncomputable section
open Set
open scoped Classical
namespace CriticalFK.P2239
open I01 S03 S08 P1856 P2051 P2129 P2133 P872 P873
open P2045 (Side)
open P865 (Adm isRing)

section edge
variable {n : ℕ+} {M : ST1.Decorated n}

/-- A triangle has a corner on its base. -/
theorem base_corner (t : ST1.Flag n) : ∃ i : Fin 3, ST1.flagInclusion M.1.val t (ST1.triangleCorner i) ∈ tutteSideTrace M (bs M t) := by
  set T := triangleFlag M (triangleOf M t) with hT
  have key : ∀ i₀ : Fin 3, ∃ i : Fin 3, ST1.barycentric (ST1.triangleCorner i) i₀ = 0 := fun i₀ => by
    refine ⟨i₀ + 1, ?_⟩
    rw [P490.bary_corner, ite_eq_right]
    fin_cases i₀ <;> decide
  obtain ⟨i, hi⟩ := key (if T.1.1 ∈ M.2 then 2 else 0)
  have h1 : t = T ∨ t = seam M T := (P70.triangleOf_eq_iff M T t).1 (P70.triangleOf_triangleFlag M _)
  refine ⟨i, ?_⟩
  rcases h1 with h1 | h1
  · exact .inl ⟨_, hi, congrArg (fun u => ST1.flagInclusion M.1.val u (ST1.triangleCorner i)) h1.symm⟩
  · exact .inr ⟨_, hi, congrArg (fun u => ST1.flagInclusion M.1.val u (ST1.triangleCorner i)) h1.symm⟩

theorem disk_trace {D : EmbeddedDisk M} {d} (h : d ∈ range D.dart) : tutteSideTrace M d ⊆ D.cell := by
  obtain ⟨a, rfl⟩ := h
  exact fun y hy => .inl (.inr (mem_iUnion.2 ⟨a, hy⟩))
end edge

section piece
variable {x : PalmSample} {P : ℝ} {q : MosaicRequests} {m : MosaicMarks} {i : ℕ} {r : MosaicRequest}

/-- The edges of the bases which a sweep or a terminal uses up lie in its cell. -/
theorem corner_cell (hr : (∃ n t u, r = .sweep n t u) ∨ ∃ n t, r = .terminal n t) {t} (h : bs (mp x) t ∈ Cons x P q m i r) :
    tutteSideTrace (mp x) (bs (mp x) t) ⊆ (readMosaicPiece x P q m i r).cell := by
  rcases hr with ⟨n, a, b, rfl⟩ | ⟨n, a, rfl⟩
  · obtain ⟨l, h1, h2, z, e, hz, he, h3, h4⟩ := h
    obtain ⟨c, hc⟩ := P1118.caller_of_state hz
    obtain ⟨z', hz', hv, hx, -, -⟩ := step_data hc he
    cases hz.symm.trans hz'
    refine Subset.trans ?_ (P872.sweep_covers hc P q m i a b h1 h2 he hz)
    by_cases h5 : bs (mp x) t ∈ range e.child.dart
    · exact (disk_trace h5).trans subset_union_left
    refine Subset.trans ?_ subset_union_right
    have h6 : activeEdgeTrace z ⊆ exposedOperation x.2.1 z e := by
      unfold exposedOperation; split
      · exact subset_rfl
      · exact subset_union_right
    refine Subset.trans ?_ h6
    have key : ∀ d ∈ range z.disk.dart, sideNumber d = z.frame.active → tutteSideTrace (mp x) d ⊆ activeEdgeTrace z := by
      rintro _ ⟨a, rfl⟩ ha y hy
      exact mem_iUnion.2 ⟨a, mem_iUnion.2 ⟨ha, hy⟩⟩
    rcases lost_active hx hv h3 h5 h4 with h7 | h7
    · exact key _ h3 h7
    · rw [← CriticalFK.P1487.trace_flip]; exact key _ (flip_mem hx h3) h7
  · obtain ⟨z, hz, h⟩ := h
    have : (readMosaicPiece x P q m i (.terminal n a)).after = some z := hz
    unfold MosaicPiece.cell
    rw [P865.request_eq, this]
    exact disk_trace h
end piece

section scene
variable {S : Scene}

/-- A piece which uses up a base near Z is in the block. -/
theorem in_block {Z : Set ℂ} (hZ : S.Covers Z) {i r} (hi : (rq S)[i]? = some r) (hr : (∃ n t u, r = .sweep n t u) ∨ ∃ n t, r = .terminal n t)
    {t : Fl S} (h : bs S.map t ∈ Cs S i r) (ht : (S.tile t ∩ IGBlueprint.pt '' Z).Nonempty) : ∃ k, Num S k i r := by
  obtain ⟨j, hj⟩ := base_corner (M := S.map) t
  have h1 : range (ST1.flagInclusion S.map.1.val t) ⊆ (pc S i r).star :=
    subset_iUnion₂_of_subset t ⟨j, corner_cell hr h hj⟩ subset_rfl
  have h2 : i ∈ S.code.groups.getD S.block.val [] := hZ.2 i (pc S i r) (P1159.piece_at hi) (by
    obtain ⟨y, hy, hy'⟩ := ht
    exact ⟨y, image_mono (h1.trans subset_union_right) hy, hy'⟩)
  obtain ⟨k, hk⟩ := List.mem_iff_getElem?.1 h2
  exact ⟨k, hk, hi⟩

/-- An open label is not used up by its own piece. -/
theorem open_kept (hF : S.Fit) {k i r} (H : Num S k i r) (hr : (∃ n t u, r = .sweep n t u) ∨ ∃ n t, r = .terminal n t) {t : Fl S} {y p : ℕ}
    (h : (label S t,p) ∈ port S k true y) : bs S.map t ∉ Cs S i r := by
  rcases hr with ⟨n, a, b, rfl⟩ | ⟨n, a, rfl⟩
  · obtain ⟨z, w, W⟩ := H.swept hF
    have f := P1118.state_fit W.after
    intro h1
    refine (W.cons.1 h1).2 ((bd_iff f.exact f.injective (t := t)).1 ?_).1
    exact label_on W.after W.alive ((W.out _ _ _).1 h).2.1
  · rw [H.ports, ite_eq_left rfl] at h
    simp [MosaicPiece.outputs, P865.request_eq] at h

/-- **An open label near Z which is not used up in the block is used up by no sweep and no terminal.** -/
theorem lone_of (hF : S.Fit) {Z : Set ℂ} (hZ : S.Covers Z) {a : Spot} (hn : S.Near Z a) (ho : ∃ y p, Open S a y p) (hu : ¬ Used S a) {t : Fl S} (ht : S.flag a = some t)
    {i r} (hi : (rq S)[i]? = some r) (hr : (∃ n t u, r = .sweep n t u) ∨ ∃ n t, r = .terminal n t) : bs S.map t ∉ Cs S i r := by
  intro h
  obtain ⟨y, p, t', ht', hp⟩ := ho
  obtain rfl := Option.some.inj (ht.symm.trans ht')
  have hne : (S.tile t ∩ IGBlueprint.pt '' Z).Nonempty := by
    unfold Scene.Near Scene.spot at hn; rwa [ht] at hn
  obtain ⟨k, H⟩ := in_block hZ hi hr h hne
  obtain ⟨i', r', H', h1⟩ := num_of_flag ht
  by_cases h2 : .inl t ∈ Cs S i r
  · have h3 := apart hF H H' (H.cons_side hF hr h2) h1
    subst h3
    obtain rfl : i = i' := Option.some.inj (H.1.symm.trans H'.1)
    exact open_kept hF H hr hp h
  · obtain ⟨y', b, h3⟩ := (H.slot_iff hF hr t).2 ⟨h, h2⟩
    exact hu ⟨t, ht, k, y', b, h3⟩

/-- An open label lies in one of the two disks of the central ring. -/
theorem open_roots (hF : S.Fit) {a : Spot} (ho : ∃ y p, Open S a y p) {t : Fl S} (ht : S.flag a = some t) :
    bs S.map t ∈ nameDarts S.real.sample [] ∪ nameDarts S.real.sample [0] := by
  obtain ⟨y, p, t', ht', hp⟩ := ho
  obtain rfl := Option.some.inj (ht.symm.trans ht')
  obtain ⟨i, r, H, h1⟩ := num_of_flag ht
  by_cases hc : ∃ u v, r = .central u v
  · obtain ⟨u, v, rfl⟩ := hc
    have hpan : (pc S i (.central u v)).panel = centralPanel S.real.sample := by unfold MosaicPiece.panel; rw [P865.request_eq]
    have hout : (pc S i (.central u v)).outputs = [(centralPanel S.real.sample).interface (pc S i (.central u v)).outerStart (pc S i (.central u v)).outerStop true,
        (centralPanel S.real.sample).interface (pc S i (.central u v)).outerStart (pc S i (.central u v)).outerStop false] := by
      unfold MosaicPiece.outputs; rw [P865.request_eq, hpan]
    rw [H.ports, ite_eq_left rfl, hout] at hp
    obtain ⟨o, hp⟩ : ∃ o, (label S t,p) ∈ (centralPanel S.real.sample).interface (pc S i (.central u v)).outerStart (pc S i (.central u v)).outerStop o := by
      match y with
      | 0 => exact ⟨true, hp⟩
      | 1 => exact ⟨false, hp⟩
      | y + 2 => simp at hp
    obtain ⟨j, -, hj⟩ := interface_iff.1 ⟨p, hp⟩
    obtain ⟨pair, hpr⟩ : ∃ pair, embeddedCut (markedLoop S.real.sample) = some pair := by
      by_contra hno
      have hq : embeddedCut (markedLoop S.real.sample) = none := by
        cases hq : embeddedCut (markedLoop S.real.sample) with
        | none => rfl
        | some w => exact absurd ⟨w, hq⟩ hno
      have hb := ((adm hF).valid i _ H.2).2.1
      simp [readMosaicPiece, MosaicRequest.address, mosaicState, mosaicCaller, hq] at hb
    rw [(P865.root_darts hpr).1, (P865.root_darts hpr).2]
    have key : ∀ {D : EmbeddedDisk S.map}, label S t ∈ D.boundary → bs S.map t ∈ range D.dart := fun h => by
      obtain ⟨d, -, h⟩ := P1312.mem_boundary.1 h
      exact ⟨d, P656.sideNumber_injective h⟩
    obtain ⟨g1, g2⟩ := (P1343.central_tidy hpr).2.2 j _ hj
    cases hob : (centralPanel S.real.sample).outerBase j
    · exact .inr (key (g2 hob))
    · exact .inl (key (g1 hob))
  · have hc' : ∀ u v, r ≠ .central u v := fun u v h => hc ⟨u, v, h⟩
    obtain ⟨c, hcl, h2⟩ := cons_sub ((adm hF).valid i r H.2) (H.real hF h1 hc') (H.side_cons hF hc' h1)
    obtain ⟨pair, hpr⟩ := P865.cut_of hcl
    rw [(P865.root_darts hpr).1, (P865.root_darts hpr).2]
    refine P865.in_roots hpr hcl ?_
    rw [P865.nameDarts_eq hcl] at h2 ⊢
    exact base_mem (P1118.mosaicCaller_fit hcl).exact h2
end scene
end CriticalFK.P2239
