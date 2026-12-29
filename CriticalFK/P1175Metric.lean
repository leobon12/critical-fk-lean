import CriticalFK.P1175Defs

/-! The metric part: three small flag diameters suffice. -/
noncomputable section
open Set Metric
open scoped Classical
namespace CriticalFK.P1175
open I01 S03 S48 ST1 P660

section Metric
variable {n m : ℕ+} {M : Decorated n} {N : Decorated m}
  {η : ℝ} {R : TutteSide M → TutteSide N → Prop}
  {f : FlagSphere M.1.val → ST3.Sphere} {g : FlagSphere N.1.val → ST3.Sphere}
  (hb : BesideRel η R f g)

include hb

theorem touch_within {s : TutteSide M} {s' : TutteSide N} (hs : R s s')
    {p : FlagSphere M.1.val}
    (hp : ∀ v, Attached M s v → ∃ u q, p = flagInclusion _ u q ∧ Touch M u v) :
    ∃ p' ∈ tutteSideTrace N s', dist (f p) (g p') < 3 * η := by
  obtain ⟨v, hv, p', hp', q, hq⟩ := hb.2 s s' hs
  obtain ⟨u, q', rfl, r, r', hr⟩ := hp v hv
  refine ⟨p', hp', ?_⟩
  have g1 := hb.1 u q' r
  have g2 := hb.1 v r' q
  rw [← hr] at g2
  have := dist_triangle4 (f (flagInclusion _ u q')) (f (flagInclusion _ u r))
    (f (flagInclusion _ v q)) (g p')
  linarith

theorem cell_within {D : EmbeddedDisk M} {D' : EmbeddedDisk N}
    (h : P659.DiskRel R D D') (hp : 0 < D.filling.1) :
    Within (3 * η) f g D.cell D'.cell := by
  intro p hmem
  obtain ⟨a, ha⟩ := cell_touch M hp hmem
  obtain ⟨he, hd⟩ := h
  obtain ⟨p', hp', hdist⟩ := touch_within hb (hd a) ha
  exact ⟨p', P872.mem_edge _ hp', hdist⟩

theorem trace_within {s : TutteSide M} {s' : TutteSide N} (hs : R s s') :
    Within (3 * η) f g (tutteSideTrace M s) (tutteSideTrace N s') := by
  intro p hp
  exact touch_within hb hs (fun v hv => trace_touch M hv hp)

theorem panel_within {r : RingPanel M} {r' : RingPanel N}
    (h : PanelRel R r r') (lo hi : ℕ) :
    Within (3 * η) f g (r.slice lo hi) (r'.slice lo hi) := by
  intro p hp
  obtain ⟨t, ht, q, rfl⟩ := mem_iUnion₂.mp hp
  obtain ⟨u, u', htu, hu, hu'⟩ := h.2 lo hi t ht
  obtain ⟨p', hp', hdist⟩ := touch_within hb hu (p := flagInclusion M.1.val t q) (by
    intro v hv
    rcases hv with hv | ⟨v', hv, -⟩
    · obtain rfl := Sum.inl.inj hv
      exact ⟨t, q, rfl, touch_of_triangle M htu⟩
    · cases hv)
  obtain ⟨q', -, rfl⟩ := hp'
  exact ⟨_, mem_iUnion₂.mpr ⟨u', hu', q', rfl⟩, hdist⟩

theorem active_within {φ : Equiv.Perm ℕ}
    (hn : ∀ s s', R s s' → sideNumber s' = φ (sideNumber s))
    {z : PeelState M} {z' : PeelState N} (hz : StateMatch R φ z z') :
    Within (3 * η) f g (activeEdgeTrace z) (activeEdgeTrace z') := by
  intro p hp
  obtain ⟨a, ha, hp⟩ := mem_iUnion₂.mp hp
  obtain ⟨he, hd⟩ := hz.1
  obtain ⟨p', hp', hdist⟩ := trace_within hb (hd a) p hp
  refine ⟨p', P872.active_trace ?_ hp', hdist⟩
  rw [hn _ _ (hd a), ha, hz.2]
  rfl

end Metric

section Events
variable {k k' : ℕ} {x : FiniteSample k} {x' : FiniteSample k'}
  {R : TutteSide (representative x.1.1) → TutteSide (representative x'.1.1) → Prop}
  {φ : Equiv.Perm ℕ} {η : ℝ}
  {f : FlagSphere (representative x.1.1).1.val → ST3.Sphere}
  {g : FlagSphere (representative x'.1.1).1.val → ST3.Sphere}
  (hb : BesideRel η R f g)
  (hn : ∀ s s', R s s' → sideNumber s' = φ (sideNumber s))

include hb hn

theorem operation_within {z z' e e'} (hz : StateMatch R φ z z')
    (hs : e.step = e'.step) (hp : PanelRel R (facePanel x z e) (facePanel x' z' e')) :
    Within (3 * η) f g (exposedOperation x z e) (exposedOperation x' z' e') := by
  have ha := active_within hb hn hz
  have hr := panel_within hb hp 0 (facePanel x z e).outer
  rw [hp.1] at hr
  intro p hmem
  cases hstep : e.step with
  | bridge s j =>
    have hstep' := hs.symm.trans hstep
    simp only [exposedOperation, hstep] at hmem
    simpa only [exposedOperation, hstep'] using ha p hmem
  | face s runs =>
    have hstep' := hs.symm.trans hstep
    simp only [exposedOperation, hstep] at hmem
    rcases hmem with hmem | hmem
    · obtain ⟨p', hp', hd⟩ := hr p (by rwa [← hp.1])
      exact ⟨p', by simp only [exposedOperation, hstep']; exact Or.inl hp', hd⟩
    · obtain ⟨p', hp', hd⟩ := ha p hmem
      exact ⟨p', by simp only [exposedOperation, hstep']; exact Or.inr hp', hd⟩


theorem steps_of
    (panels : ∀ z z' e e', StateMatch R φ z z' → IsPeelEvent x z e →
      IsPeelEvent x' z' e' → e.step = e'.step → P659.DiskRel R e.child e'.child →
      P659.DiskRel R e.after.disk e'.after.disk →
      PanelRel R (facePanel x z e) (facePanel x' z' e'))
    (emptyChild : ∀ z e, P872.Exact z.disk → IsPeelEvent x z e →
      e.child.filling.1 = 0 → e.child.cell ⊆ exposedOperation x z e)
    {c c'} (ht : TraceMatch x x' R φ c c') : StepsBeside (3 * η) x x' c c' f g := by
  constructor
  · intro l r p hp
    obtain ⟨i, e, hil, hir, he, hp⟩ := hp
    obtain ⟨z, hz⟩ := ht.1 i e he
    obtain ⟨z', hz', hpos, hm, hev⟩ := ht.2 i z hz
    obtain ⟨e', he', hv, hv', hex, hs, hc, ha⟩ := hev e he
    have hpanel := panels z z' e e' hm hv hv' hs hc ha
    have hop := operation_within hb hn hm hs hpanel
    have push : ∀ p ∈ exposedOperation x z e, ∃ p' ∈ takenCell x' c' l r,
        dist (f p) (g p') < 3 * η := by
      intro p hp
      obtain ⟨p', hp', hd⟩ := hop p hp
      exact ⟨p', ⟨i, e', hil, hir, he', Or.inr ⟨z', hz', hp'⟩⟩, hd⟩
    rcases hp with hp | ⟨z₀, hz₀, hp⟩
    · by_cases h0 : e.child.filling.1 = 0
      · exact push p (emptyChild z e hex hv h0 hp)
      · obtain ⟨p', hp', hd⟩ := cell_within hb hc (Nat.pos_of_ne_zero h0) p hp
        exact ⟨p', ⟨i, e', hil, hir, he', Or.inl hp'⟩, hd⟩
    · have heq : z₀ = z := Option.some.inj (hz₀.symm.trans hz)
      subst z₀
      exact push p hp
  · intro i z hz
    obtain ⟨z', hz', hp, hm, hev⟩ := ht.2 i z hz
    refine ⟨z', hz', cell_within hb hm.1 hp, ?_⟩
    intro e he
    obtain ⟨e', he', hv, hv', hex, hs, hc, ha⟩ := hev e he
    exact ⟨e', he', panel_within hb (panels z z' e e' hm hv hv' hs hc ha)⟩

end Events

end CriticalFK.P1175
#print axioms CriticalFK.P1175.touch_within
#print axioms CriticalFK.P1175.cell_within
#print axioms CriticalFK.P1175.panel_within
#print axioms CriticalFK.P1175.active_within
#print axioms CriticalFK.P1175.operation_within
#print axioms CriticalFK.P1175.steps_of
