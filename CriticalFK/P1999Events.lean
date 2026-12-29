import CriticalFK.P1999Sides
import CriticalFK.P1999Ring
import CriticalFK.P1351

/-! P1999: corresponding steps of two explorations take off corresponding parts of the sphere. -/
noncomputable section
open Set
open scoped Classical
namespace CriticalFK.P1999
open ST1 S03 S08 I01 P526 P656 P659

variable {k : ℕ} {x y : FiniteSample k} {π : Equiv.Perm (Dart (ST4.size k))}
  {S : Across x y}

theorem bridge_unique {T C C' E E' : S08.Filling} (hC : C = C') (hE : E = E')
    {e : BridgeDart C.2 E.2 ≃ DiskDart T.2} {e' : BridgeDart C'.2 E'.2 ≃ DiskDart T.2}
    (h : S48.IsJoin T (bridgeFlip C.2 E.2) (bridgeNext C.2 E.2) (bridgeCrossed C.2 E.2) (.inr false) e)
    (h' : S48.IsJoin T (bridgeFlip C'.2 E'.2) (bridgeNext C'.2 E'.2) (bridgeCrossed C'.2 E'.2) (.inr false) e')
    (b : Bool) : e (.inr b) = e' (.inr b) := by
  subst hC hE
  rw [P489.join_unique h h']

variable (h : Carries π (representative x.1.1) (representative y.1.1))
  (hS : ∀ a b, S.rel a b → b = sideOf π (representative x.1.1) (representative y.1.1) a)

include hS in
theorem DiskRel.moved {D E} (hd : DiskRel S.rel D E) : DiskRel (Moved π (representative x.1.1) (representative y.1.1)) D E :=
  ⟨hd.choose, fun a => hS _ _ (hd.choose_spec a)⟩

include hS in
theorem bridge_points {z : PeelState (representative x.1.1)} {z' : PeelState (representative y.1.1)} (hv : z.Valid)
    (hv' : z'.Valid) (hz : StateRel S z z') {D E D' E'} (hb : EmbeddedBridge z D E) (hb' : EmbeddedBridge z' D' E')
    (hD : D.filling = D'.filling) (hE : E.filling = E'.filling) :
    (D.filling.1 = 0 → D'.point = home h D.point) ∧ (E.filling.1 = 0 → E'.point = home h E.point) := by
  obtain ⟨T, r, hT⟩ := valid_rooted hv
  obtain ⟨r', hT', hrr⟩ := paired_root S hz hT
  obtain ⟨e, hm, -, -, -, -, h1, h2⟩ := hb
  obtain ⟨e', hm', -, -, -, -, h1', h2'⟩ := hb'
  have key : ∀ b, z'.disk.dart (e' (.inr b)) = sideOf π _ _ (z.disk.dart (e (.inr b))) := by
    intro b
    have hu := bridge_unique hD hE (hT.join hv.1 hm) (hT'.join hv'.1 hm') b
    simp only [Equiv.trans_apply] at hu
    have := hS _ _ (hrr (r.symm (e (.inr b))))
    rw [r.apply_symm_apply, hu, r'.apply_symm_apply] at this
    exact this
  refine ⟨fun h0 => ?_, fun h0 => ?_⟩
  · rw [h1' (hD ▸ h0), h1 h0, key, origin_move h]
  · rw [h2' (hE ▸ h0), h2 h0, key, origin_move h]

include hS in
/-- **A detached point disk is moved to the detached point disk.** -/
theorem child_point {z : PeelState (representative x.1.1)} {z' : PeelState (representative y.1.1)} (hz : StateRel S z z')
    (hl' : Located z'.disk) {a a'} (ha : IsPeelEvent x z a) (ha' : IsPeelEvent y z' a')
    (he : EventRel S false a a') (hp : a.child.filling.1 = 0) : a'.child.point = home h a.child.point := by
  have hv := ha.1
  have hv' := ha'.1
  obtain ⟨hs, hc, hr, hbl, -⟩ := he
  rw [Bool.false_xor] at hbl
  obtain ⟨-, -, -, -, hm⟩ := ha
  obtain ⟨-, -, -, -, hm'⟩ := ha'
  rw [← hs] at hm'
  revert hm hm'
  cases a.step with
  | bridge s j =>
    cases a.instruction <;> cases a'.instruction <;> intro hm hm' <;> try exact hm.elim
    · obtain ⟨-, -, -, hm, -⟩ := hm
      obtain ⟨-, -, -, hm', -⟩ := hm'
      split_ifs at hm hm'
      · exact (bridge_points h hS hv hv' hz hm hm' hc.choose hr.1.choose).1 hp
      · exact (bridge_points h hS hv hv' hz hm hm' hr.1.choose hc.choose).2 hp
    · exact hm'.elim
  | face s runs =>
    cases a.instruction <;> cases a'.instruction <;> intro hm hm' <;> try exact hm.elim
    · exact hm'.elim
    obtain ⟨-, -, hm, -⟩ := hm
    obtain ⟨-, -, hm', -⟩ := hm'
    obtain ⟨-, -, -, e, hm, -, -, hb, -, i, t, ht, -, hpt⟩ := hm
    obtain ⟨h1, h2, h3, e', hm', -, -, hb', -, i', t', ht', -, hpt'⟩ := hm'
    obtain ⟨T, r, hT⟩ := valid_rooted hv
    obtain ⟨r', hT', hrr⟩ := paired_root S hz hT
    have hu := P1351.ring_unique hc.choose hr.1.choose _ (hT.join hv.1 hm) (hT'.join hv'.1 hm') (i, (runWord s runs)[i])
    simp only [Equiv.trans_apply] at hu
    have h4 := hS _ _ (hrr (r.symm (e (.inr (i, (runWord s runs)[i])))))
    rw [r.apply_symm_apply, hu, r'.apply_symm_apply, ht] at h4
    have hp' : a'.child.filling.1 = 0 := by rw [← hc.choose]; exact hp
    rw [hpt' hp', hpt hp, ring_point hl' hv' hp' h1 h2 h3 hm' hb' i' i ht' h4, hbl]
    rfl

/-! ### The exposed triangles -/

include hS in
theorem edge_move {z : PeelState (representative x.1.1)} {z' : PeelState (representative y.1.1)}
    (hz : StateRel S z z') : home h '' activeEdgeTrace z = activeEdgeTrace z' := by
  have hd := DiskRel.moved hS hz.1
  obtain ⟨e, he⟩ := hd
  have hf : z'.frame.active = S.names z.frame.active := by rw [hz.2]; rfl
  have hn : ∀ a, sideNumber (z'.disk.dart (castDart e a)) = z'.frame.active ↔ sideNumber (z.disk.dart a) = z.frame.active := by
    intro a
    rw [S.number _ _ (hz.1.choose_spec a), hf]
    exact S.names.injective.eq_iff
  unfold activeEdgeTrace
  simp only [image_iUnion]
  ext q
  simp only [mem_iUnion, trace_move h]
  constructor
  · rintro ⟨a, ha, hq⟩; exact ⟨_, (hn a).2 ha, by rw [he a]; exact hq⟩
  · rintro ⟨b, hb, hq⟩
    obtain ⟨a, rfl⟩ := cast_surj e b
    exact ⟨a, (hn a).1 hb, by rw [← he a]; exact hq⟩

include h hS in
theorem panel_move {z : PeelState (representative x.1.1)} {z' : PeelState (representative y.1.1)} (hz : StateRel S z z')
    {a a'} (ha : IsPeelEvent x z a) (ha' : IsPeelEvent y z' a') (he : EventRel S false a a') (lo hi : ℕ) (t : ST1.Flag _) :
    moveFlag π t ∈ (facePanel y z' a').sliceFlags lo hi ↔ t ∈ (facePanel x z a).sliceFlags lo hi := by
  have tri : ∀ {k : ℕ} {x : FiniteSample k} (r : RingPanel (representative x.1.1)) {t u}, triangleOf (representative x.1.1) t = triangleOf (representative x.1.1) u →
      u ∈ r.sliceFlags lo hi → t ∈ r.sliceFlags lo hi := by
    rintro k x r t u htu ⟨i, h1, h2, v, hv, huv⟩
    exact ⟨i, h1, h2, v, hv, htu.trans huv⟩
  have inl : ∀ u s', S.rel (.inl u) s' → ∃ u', s' = .inl u' := fun u s' hr => ⟨moveFlag π u, hS _ _ hr⟩
  have inl' : ∀ u s', S.symm.rel (.inl u) s' → ∃ u', s' = .inl u' := fun u s' hr => by
    obtain ⟨t, ht, -⟩ := sideOf_inl (hS _ _ hr).symm
    exact ⟨t, ht⟩
  constructor
  · intro ht
    obtain ⟨-, hh⟩ := P1351.Gap2_of k k y x S.symm.rel S.symm.names S.symm.number inl' z' z a' a (hz.symm S) ha' ha
      he.1.symm he.2.1.symm he.2.2.1.1.symm
    obtain ⟨u', u, h2, h3, h4⟩ := hh lo hi _ ht
    have h5 : u' = moveFlag π u := Sum.inl.inj (hS _ _ h3)
    subst h5
    exact tri _ ((tri_iff h _ _).1 h2) h4
  · intro ht
    obtain ⟨-, hh⟩ := P1351.Gap2_of k k x y S.rel S.names S.number inl z z' a a' hz ha ha' he.1 he.2.1 he.2.2.1.1
    obtain ⟨u, u', h2, h3, h4⟩ := hh lo hi _ ht
    have h5 : u' = moveFlag π u := Sum.inl.inj (hS _ _ h3)
    subst h5
    exact tri _ ((tri_iff h _ _).2 h2) h4

include hS in
/-- **The exposed triangles of a step are moved to those of the other step.** -/
theorem exposed_move {z : PeelState (representative x.1.1)} {z' : PeelState (representative y.1.1)} (hz : StateRel S z z')
    {a a'} (ha : IsPeelEvent x z a) (ha' : IsPeelEvent y z' a') (he : EventRel S false a a') :
    home h '' exposedOperation x z a = exposedOperation y z' a' := by
  have ho : (facePanel y z' a').outer = (facePanel x z a).outer := by
    refine (P1351.Gap2_of k k x y S.rel S.names S.number (fun u s' hr => ⟨moveFlag π u, hS _ _ hr⟩) z z' a a' hz ha ha'
      he.1 he.2.1 he.2.2.1.1).1.symm
  unfold exposedOperation
  rw [← he.1]
  cases a.step with
  | bridge s j => exact edge_move h hS hz
  | face s runs =>
    dsimp only
    rw [image_union, edge_move h hS hz, ho]
    congr 1
    exact image_flags h (panel_move h hS hz ha ha' he _ _)

end CriticalFK.P1999
