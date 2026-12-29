import CriticalFK.P1488Names

/-! P1488, assembly without gaps: two stages with one record whose flags match (`match_of`), whose tips have the
same place, and the curve of the completion, give all clauses of `H19.Carried`. -/
noncomputable section
open Set
open scoped Classical
namespace CriticalFK.P1488
open I01 S03 ST1 P506 P579 P1492

section Mono
variable {n n' : ℕ+} {M : ST1.Decorated n} {M' : ST1.Decorated n'} {D : EmbeddedDisk M} {D' : EmbeddedDisk M'}
  {A B : Set (FlagSphere M.1.val)} {rel : Flag n → Flag n' → Prop} {g : Flag n' → Prop}

theorem star_mono (h : A ⊆ B) : starHull D A ⊆ starHull D B := by
  have hi : ∀ {S : Set (FlagSphere M.1.val)}, (S ∩ A).Nonempty → (S ∩ B).Nonempty := fun h1 => h1.mono (inter_subset_inter_right _ h)
  rintro x ((hx | hx) | hx)
  · exact .inl (.inl (h hx))
  · obtain ⟨t, ⟨h1, h2⟩, h3⟩ := mem_iUnion₂.1 hx
    exact star_flag h1 (hi h2) h3
  · obtain ⟨a, h1, h2⟩ := mem_iUnion₂.1 hx
    exact star_side (hi h1) h2

theorem side_mono (h : A ⊆ B) : SideSet D D' A rel g ⊆ SideSet D D' B rel g := by
  rintro x ⟨h1, u, p, h2, h3⟩
  exact ⟨h1, u, p, h2, h3.imp_right fun ⟨w, h4, h5⟩ => ⟨w, h4, star_mono h h5⟩⟩

theorem core_mono (h : A ⊆ B) {q : Flag n' × Triangle} (hq : Core A rel g q) : Core B rel g q :=
  hq.imp_right fun ⟨u, h1, h2⟩ => ⟨u, h1, h h2⟩
end Mono

section Facts
variable {n n' : ℕ+} {M : ST1.Decorated n} {M' : ST1.Decorated n'} (W : Stage M) (W' : Stage M') (e : PassageCase) (r P : ℝ)

/-- What the main blocks give besides the flags: the tips have the same place; the gap is near, the far steps are far. -/
structure TipsMatch : Prop where
  before : ∀ i ≤ outerCut e r false, Same W W' e r P (W.main.state (W.base - i)).tip (W'.main.state (W'.base - i)).tip
  after : ∀ i ≤ outerCut e r true, Same W W' e r P (W.main.state (W.base + i)).tip (W'.main.state (W'.base + i)).tip
  gap : ∀ j ∈ W'.gapSteps e r, W'.main.exposed j ∩ W'.disk.cell ⊆ NSide W W' e r P
  far : ∀ u ∈ W'.farSteps e r, u < W'.trace.steps.length → W'.main.exposed u ∩ W'.disk.cell ⊆ FSide W W' e r P

/-- The two tips of the step of the aperture are read at far places. -/
def SeamTips : Prop := W'.step < W'.trace.steps.length → ∀ u, u = W'.step ∨ u = W'.step + 1 →
  (W'.main.state u).tip ∈ W'.disk.cell ∧ ∃ f p, flagInclusion M'.1.val f p = (W'.main.state u).tip ∧
    Core (Far W e r P) (Rel W W' e r P) (Out W W' e r P) (f, p)
end Facts

/-- The curve of a completion between two times: it runs in the exposed part of the step, on at most four flags,
two from each end. -/
def Curve (red : Bool) {d : ℕ} (z : BalancedCompletion red d) : Prop :=
  let D := Coloured.interiorAt red z.joined
  let G := drawTrace (balancedTrace z.1.1.main.code) D
  let T := (finiteBalancedGeometry red z.1.1.main).trajectory
  let R := fun t => range (flagInclusion (JMap z.joined).1.val t)
  G.trace.steps.length = z.1.1.main.word.length ∧
  (∀ u ≤ G.trace.steps.length, T (u : ℝ) = z.joined.place (G.state u).tip) ∧
  ∀ u < G.trace.steps.length, ∃ f : Fin 4 → Flag (ST4.size z.joined.index),
    (∀ v ∈ Icc (u : ℝ) (u+1), ∃ x ∈ G.exposed u ∩ D.cell, x ∈ ⋃ i, R (f i) ∧ T v = z.joined.place x) ∧
    (G.state u).tip ∈ R (f 0) ∧ (G.state (u+1)).tip ∈ R (f 3) ∧
    (R (f 0) ∩ R (f 1) ∩ D.cell).Nonempty ∧ (R (f 3) ∩ R (f 2) ∩ D.cell).Nonempty

/-- The stage `W` draws the ordinary sample `y`. -/
structure Draws (red : Bool) (e : PassageCase) (r P : ℝ) (y : TargetedSample) (J : JoinedDisk y.main.1 y.main.2)
    (W : Stage (JMap J)) : Prop where
  disk : W.disk = Coloured.interiorAt red J
  trace : W.trace = y.trace
  base : W.base = y.base
  ok : W.Ok e r P
  whole : W.Whole
  reads : W.Reads e r P (passageRecord e r P (targetedView e r y))
  near : W.near e r P ⊆ nearY red e r P y J
  far : W.far e r P ⊆ farY red e r P y J

/-- The stage `W` draws the completion `z`. -/
structure DrawsCompletion {red : Bool} {d : ℕ} (e : PassageCase) (r P : ℝ) (a : Fin d) (z : BalancedCompletion red d)
    (W : Stage (JMap z.joined)) : Prop where
  disk : W.disk = Coloured.interiorAt red z.joined
  trace : W.trace = balancedTrace z.1.1.main.code
  base : W.base = completionBase a z
  ok : W.Ok e r P
  reads : W.Reads e r P (passageRecord e r P (actualView e r a z.1))

theorem exact_pos {red : Bool} {p : ℕ} {D : S03.Disk p} {J : JoinedDisk p D} (h : Coloured.ExactAt red J) : 0 < p := by
  obtain ⟨-, -, -, -, i, -, -⟩ := h
  exact (Nat.zero_le _).trans_lt i.2

section Main
variable {red : Bool} {e : PassageCase} {r P : ℝ} {y : TargetedSample} {J : JoinedDisk y.main.1 y.main.2}
  {d : ℕ} {a : Fin d} {z : BalancedCompletion red d} {W : Stage (JMap J)} {W' : Stage (JMap z.joined)} {R : PassageRecord}

theorem carried_of (hJ : Coloured.joinedAt red y.main.2 = some J) (h : Draws red e r P y J W)
    (h' : DrawsCompletion e r P a z W') (hi : 1 ≤ innerCut e r) (hio : innerCut e r ≤ outerCut e r true) (hk : e.kind ≠ .initialWall)
    (m0 : Match W.disk W'.disk (Near W e r P) (Far W e r P) (Rel W W' e r P) (W'.Gap e r P) (Out W W' e r P))
    (hg : ∀ {u'}, W'.Gap e r P u' → u' ∈ W'.disk.flags)
    (hr : ∀ {u u'}, Rel W W' e r P u u' → u ∈ W.disk.flags ∧ u' ∈ W'.disk.flags)
    (ht : TipsMatch W W' e r P) (hs : SeamTips W W' e r P) (hc : Curve red z)
    (hd : Disjoint ((starHull (Coloured.interiorAt red J))^[3] (nearY red e r P y J)) (farY red e r P y J)) :
    ∃ φ σ N F, H19.Carried red e r P y J a z φ σ N F := by
  obtain ⟨hc1, hc2, hc3⟩ := hc
  have hp : 0 < (Coloured.interiorAt red J).filling.1 := exact_pos (P579.exact_of hJ)
  have hG : W'.main = drawTrace (balancedTrace z.1.1.main.code) (Coloured.interiorAt red z.joined) := by
    rw [Stage.main, h'.trace, h'.disk]
  have hG0 : W.main = drawnMain red y J := by rw [Stage.main, h.trace, h.disk]; rfl
  have hl : W'.trace.steps.length = z.1.1.main.word.length := by rw [h'.trace]; exact hc1
  have hl' : (balancedTrace z.1.1.main.code).steps.length = z.1.1.main.word.length := hc1
  simp only [drawTrace] at hc1
  -- the match with the sets of the statement
  have gD := h.ok.geo
  have gD' := h'.ok.geo
  have hcl' := cell_closed W'.disk
  have hn := h.near
  have hf := h.far
  have hcut := h'.ok.cuts
  have hcut0 := h.ok.cuts
  have tb := ht.before
  have ta := ht.after
  have tg := ht.gap
  have tf := ht.far
  rw [hG, hG0, h.base, h'.base] at tb ta
  rw [hG] at tg tf
  rw [SeamTips, hG, hl] at hs
  unfold Same at tb ta
  unfold Near Far at m0
  unfold Stage.gapSteps at tg
  unfold Stage.farSteps at tf
  simp only [h.base, h'.base] at hcut hcut0 tg tf
  rw [hl] at tf hcut
  unfold Far at hs
  unfold NSide at tb ta tg
  unfold FSide at tb ta tf
  rw [h.disk] at m0 hr tb ta tg tf hs gD
  rw [h'.disk] at m0 hr hg tb ta tg tf hs gD' hcl'
  generalize Rel W W' e r P = rel at *
  generalize W'.Gap e r P = gap at *
  generalize Out W W' e r P = out at *
  generalize W.near e r P = A at *
  generalize W.far e r P = B at *
  have m1 := (Match.mono_far (Match.mono_far m0 (fat_mono _ hf)).symm (fat_mono _ hn)).symm
  have hr1 : ∀ {u u'}, rel u u' → u ∈ (Coloured.interiorAt red J).flags := fun h => (hr h).1
  have cn : IsClosed (nearY red e r P y J) := isClosed_closure
  have cf : IsClosed (farY red e r P y J) := isClosed_closure
  let N := NN (Coloured.interiorAt red J) (Coloured.interiorAt red z.joined) (nearY red e r P y J) rel gap
  let F := FF (Coloured.interiorAt red J) (Coloured.interiorAt red z.joined) (farY red e r P y J) rel out
  let φ := phi (M := JMap J) (JMap z.joined) rel
  have nN : ∀ {x}, x ∈ NN (Coloured.interiorAt red J) (Coloured.interiorAt red z.joined) A rel gap → x ∈ N :=
    fun hx => side_mono (fat_mono _ hn) hx
  have fF : ∀ {x}, x ∈ FF (Coloured.interiorAt red J) (Coloured.interiorAt red z.joined) B rel out → x ∈ F :=
    fun hx => side_mono (star_mono hf) hx
  have q1 : quiet red (Coloured.interiorAt red J) (fat (Coloured.interiorAt red J) (nearY red e r P y J) ∪
      fat (Coloured.interiorAt red J) (farY red e r P y J)) = quietY red e r P y J := quiet_fat red
  have q2 : quietDarts red (Coloured.interiorAt red J) (fat (Coloured.interiorAt red J) (nearY red e r P y J) ∪
      fat (Coloured.interiorAt red J) (farY red e r P y J)) = quietDartsY red e r P y J := quietDarts_fat red
  have q3 := quietFlags_fat (D := Coloured.interiorAt red J) (A := nearY red e r P y J) (B := farY red e r P y J)
  have place : ∀ {x x'}, (Pair (M := JMap J) (M' := JMap z.joined) rel x x' ∨
      (x ∈ starHull (Coloured.interiorAt red J) A ∧ x' ∈ NN (Coloured.interiorAt red J) (Coloured.interiorAt red z.joined) A rel gap) ∨
      (x ∈ starHull (Coloured.interiorAt red J) B ∧ x' ∈ FF (Coloured.interiorAt red J) (Coloured.interiorAt red z.joined) B rel out)) →
      H19.SamePlace red e r P y J z φ N F {x} {x'} := by
    intro x x' hx
    have key : (x ∈ quietY red e r P y J ∧ x' = φ x) ∨
        (x ∈ starHull (Coloured.interiorAt red J) (nearY red e r P y J) ∧ x' ∈ N) ∨
        (x ∈ starHull (Coloured.interiorAt red J) (farY red e r P y J) ∧ x' ∈ F) := by
      rcases hx with hx | hx | hx
      · have hxc : x ∈ (Coloured.interiorAt red J).cell := by
          obtain ⟨u, u', p, h1, rfl, -⟩ := hx
          exact P1487.flag_cell (hr1 h1) ⟨p, rfl⟩
        exact carry_point m1 gD rfl hp hxc (.inl hx)
      · exact .inr (.inl ⟨star_mono hn hx.1, nN hx.2⟩)
      · exact .inr (.inr ⟨star_mono hf hx.1, fF hx.2⟩)
    rcases key with hk | hk | hk
    · exact .inl ⟨singleton_subset_iff.2 hk.1, by rw [image_singleton, hk.2]⟩
    · exact .inr (.inl ⟨singleton_subset_iff.2 (star_two hk.1), singleton_subset_iff.2 hk.2⟩)
    · exact .inr (.inr ⟨singleton_subset_iff.2 (star_two hk.1), singleton_subset_iff.2 hk.2⟩)
  refine ⟨φ, sigma rel, N, F, ?_⟩
  exact {
    cont := q1 ▸ m1.phi_cont
    inj := q1 ▸ m1.phi_injOn
    cell := q1 ▸ m1.phi_cell
    flag := fun t ht => m1.quiet_flag (q3.symm ▸ ht)
    edge := fun d hd p hp => m1.sigma_edge (q2.symm ▸ hd) p hp
    flip := fun d hd => m1.sigma_flip (q2.symm ▸ hd)
    dart := q2 ▸ m1.sigma_inj
    closed := ⟨sideSet_closed _ hcl' (fat_closed cn), sideSet_closed _ hcl' (star_closed cf), two_disjoint m1 hd⟩
    cover := carry_cover m1 gD rfl hp
    near := fun x hx h1 => carry_near m1 hd hx h1
    far := fun x hx h1 => carry_far m1 hd hx h1
    room := hcut
    outer := fun u hu hu' v hv => by
      obtain ⟨f, f1, f2, f3, f4, f5⟩ := hc3 u (by simpa [drawTrace, hl'] using hu)
      obtain ⟨x, hx, hxf, he⟩ := f1 v hv
      rw [he]
      refine mem_image_of_mem _ ?_
      by_cases hus : u = W'.step
      · subst hus
        obtain ⟨c1, g, p, e1, k1⟩ := hs hu _ (.inl rfl)
        obtain ⟨c2, g', p', e2, k2⟩ := hs hu _ (.inr rfl)
        obtain ⟨s, hs1⟩ := f2
        obtain ⟨s', hs2⟩ := f3
        have hdj : Disjoint (fat (Coloured.interiorAt red J) (nearY red e r P y J)) (fat (Coloured.interiorAt red J) (farY red e r P y J)) :=
          (near_far m1 hd).mono (subset_starHull _ _) (fat_star.trans (subset_starHull _ _))
        have t1 := core_all m1 hdj (e1.trans hs1.symm) (e1 ▸ c1) (core_mono (fat_mono _ hf) k1)
        have t2 := core_all m1 hdj (e2.trans hs2.symm) (e2 ▸ c2) (core_mono (fat_mono _ hf) k2)
        exact four_flags m1 hd hr1 (hs1.symm ▸ c1) t1 f4 f5 (hs2.symm ▸ c2) t2 ⟨hxf, hx.2⟩
      · refine fF (tf u ⟨hu'.imp_right fun h1 => ⟨h1, hu⟩, hus⟩ hu hx)
    gap := fun v hv => by
      have hv0 : (0 : ℝ) ≤ v := (Nat.cast_nonneg _).trans hv.1
      obtain ⟨u, h1, h2, h3⟩ : ∃ u : ℕ, u ∈ Ico (completionBase a z - innerCut e r) (completionBase a z + innerCut e r) ∧
          (u : ℝ) ≤ v ∧ v ≤ u + 1 := by
        by_cases hlt : v < ((completionBase a z + innerCut e r : ℕ) : ℝ)
        · exact ⟨⌊v⌋₊, ⟨Nat.le_floor hv.1, (Nat.floor_lt hv0).2 hlt⟩, Nat.floor_le hv0, (Nat.lt_floor_add_one v).le⟩
        · have he : v = ((completionBase a z + innerCut e r : ℕ) : ℝ) := le_antisymm hv.2 (not_lt.1 hlt)
          refine ⟨completionBase a z + innerCut e r - 1, ⟨by omega, by omega⟩, ?_, ?_⟩
          · rw [he]; exact_mod_cast Nat.sub_le _ _
          · rw [he]; exact_mod_cast (by omega : completionBase a z + innerCut e r ≤ completionBase a z + innerCut e r - 1 + 1)
      obtain ⟨f, f1, -⟩ := hc3 u (by simp only [drawTrace, hl']; have := h1.2; omega)
      obtain ⟨x, hx, -, he⟩ := f1 v ⟨h2, h3⟩
      rw [he]
      exact mem_image_of_mem _ (nN (tg u h1 hx))
    before := fun i hi => ⟨_, hc2 _ (by simp only [drawTrace, hl']; omega), place (tb i hi)⟩
    after := fun i hi => ⟨_, hc2 _ (by simp only [drawTrace, hl']; omega), place (ta i hi)⟩
    rim := fun _ i hi => carry_rim m1 gD' (fun h => (hr h).2) hg hi
    wall := fun h => (hk h).elim }
end Main
end CriticalFK.P1488
