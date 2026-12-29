import CriticalFK.P2067Tree
import CriticalFK.P2067Free

/-! P2067: **the exact cut** (`P1995.Gap2`) from three pieces about ONE surface: what a chart cuts is a list of shapes (`Gap1`), and shapes are limits of pieces (`Gap2` for passages,
ends and points, `Gap3` for rings). Everything about two surfaces is proved: new addresses with one cutoff for all children of one caller and with large codes, cutoffs, ranks, bands and marks (`P2067Codes`, `P2067Write`, `P2067Transfer`), equal sets (`P2067Sets`), matching rings (`P2067Rim`, `P2067Tree`). -/
noncomputable section
open Set MeasureTheory ProbabilityTheory Filter Topology IGBlueprint
open scoped ENNReal NNReal Classical
namespace CriticalFK.P2067
open I01 P701 P1621 P1622 P598 P1998 P1995 P1996

/-- **A chart cuts shapes, one surface.** For almost every sample, almost all marks and every chart which holds there with names below m: every request cuts out a `Shape` of the tree. No sets of the sphere occur, only times: S is
defined by the shape and ρ is arbitrary. Idea. The caller b has the finite partner of the mosaic address (`P873.Follows`; `P1153Rank`, `P1374.jump_kid`, `P1374.jump_selected`: `Picks` selects the finite jump with this rank, since no
size is a rational number, `P1160.Good.free`; `BornAt` against `P1153.G`: `P2036.Ready.born`). From some size on the pieces are `Valid` and pairwise `Separate`. A cut `.mark` stands at the time `mosaicTime`; it is no birth and not the end
of b for almost all marks (`P1159.quiet_ae`), and positive, as its band is. A cut `.beforeJump i`, `.afterJump i` stands at the birth of the child of request i (`P1866.cut_end`). A sweep begins late and ends early:
`P1866.sweep_avoids`, `sweep_ends`; a terminal begins late: `P1866.terminal_avoids`. Order s < s' and s' before the end of b: `P1866.sweep_ends`. Jumps: `Below` gives `Picks`, `Valid` gives a positive cutoff. Rings: `Valid` leaves only
`.start`, `.stop` and marks, with first slot < last slot, so c < c' and c' ≤ 1; c' = 1 has probability 0 for a mark (`P1867.Fair`). Named steps: S48.TreeExists, S48.FanTheorem, those of `P1860.CutInputs`. -/
def Gap1 : Prop := ∀ (κ : SurfaceKind) (Ω : Type) [MeasurableSpace Ω] (x : RawSurfaceData Ω), IsSurface κ x → K13.HasExploration (inputLaw x) → ∀ (c : FiniteChartCode) (m : ℕ),
  ∀ᵐ ω ∂x.primary.law, ∀ᵐ u ∂mosaicMarkLaw, (∃ bound, (ω,u) ∈ stableChartEvent x.primary c bound) → Below m (surfaceInput x ω) (mosaicRequests c.key.requests) u →
    ∀ (i : ℕ) (r : MosaicRequest), (mosaicRequests c.key.requests)[i]? = some r → ∀ b, TreeName (surfaceInput x ω) r.address b → ∀ ρ, ∃ S, Shape (surfaceInput x ω) ρ (mosaicRequests c.key.requests) u i b S r

/-- **Limits of passages, ends and points, one surface, for ALL lists of requests and ALL marks** (the list need not be a chart). The disk of a named caller converges to what is left of it at time 0; the pieces which are no slices of rings
converge to their shapes; the disk behind a designated jump converges to what is left of the child at time 0. Idea. `TreeName` gives `P873.Follows` and `Picks` gives `P1374.At` for the finite jump of this rank (as in Gap1).
So `requestStep` of a cut is from some size on a `P1823.Stop` (role 1 for a late cut, 0 for an early one): `CutAt` says that a mark is no birth and that the other cuts are births. Then the cell of a sweep follows a window
(`P1823.FollowsWindow`) and the cell of a terminal, a caller or a child a rest (`FollowsRest`; `P1866One`: `sweep_settles`, `terminal_settles`; a child at time 0: `P1374.jump_kid`), and `P1996.Gap1` gives `span` and `rest`.
A bridge shows the active edge before the jump (`P1866One.bridge_settles`): `P1848.point_edge` gives one point as the limit; it lies in every `span` just before the jump, and these sets shrink (`P1848.run_small`), so it is `tip`.
A fresh piece is empty. Files: P1374*, P1153Rank, P1823Defs, P1848Jump, P1866One, P1996Defs. Use `P1996.Gap1`; named steps: S48.TreeExists, S48.FanTheorem. -/
def Gap2 : Prop := ∀ (κ : SurfaceKind) (Ω : Type) [MeasurableSpace Ω] (x : RawSurfaceData Ω), IsSurface κ x → K13.HasExploration (inputLaw x) → ∀ᵐ ω ∂x.primary.law,
  (∀ A b, TreeName (surfaceInput x ω) A b → callerAt x ω A = rest .marks (surfaceInput x ω) b 0) ∧
  ∀ (h : ℕ) (u : MosaicMarks) (i : ℕ) (r : MosaicRequest), (mosaicRequests h)[i]? = some r → ∀ b, TreeName (surfaceInput x ω) r.address b →
    (P1823.isRing r = false → ∀ ρ S, Shape (surfaceInput x ω) ρ (mosaicRequests h) u i b S r → pieceAt x h (ω,u) i = S) ∧
    ∀ n k τ, JumpIs (surfaceInput x ω) (mosaicRequests h) u i r.address b n k τ → jumpAt x h (ω,u) i = rest .marks (surfaceInput x ω) (kid b n) 0

/-- **Limits of slices of rings, one surface, for ALL lists of requests and ALL marks**: the slice between the fractions c < c' converges to the arc of the rim between them, by length, counted from the point where the rim was touched
(central ring: from the root point of the exploration), in the direction of the slices. For EVERY nice exploration D which the input shows and its visits V, not only for almost every one. Idea. Slices with converging ends follow an arc of
labels, mirrored by the direction bit: `P1867.RingRun.arc`, `Seen.face_run`, `Seen.central_run`, `ends`. The edge of the target n of the rim converges to the target n of the exploration: this is `P1887.target_near` for the blue root,
and its proof works for a positive child b in place of [] (`P1848.rest_exists`, `P1848.edge_stays`, `P1860.Tour.rest_goal`, `P1860.trunk_end`). This point is `ringPath` at the label of n: `P1860.fresh_label`, `P468.label_coord`
(`P1888.rim_path` does it for []). Labels are dense (`P1867.Seen.dense`) and the rim is continuous (`P91.label_cont`), so the closure of the points between is the image of the closed interval. The designated jump: `P1374.jump_kid`.
Compare `P2068.Gap2`: the same limit, for almost every D and without the base point. Files: P1867*, P1887, P1848*, P1888Rim, P1860Visit. Named steps: S48.TreeExists, S48.FanTheorem, P1860.CutInputs. -/
def Gap3 : Prop := ∀ (κ : SurfaceKind) (Ω : Type) [MeasurableSpace Ω] (x : RawSurfaceData Ω), IsSurface κ x → K13.HasExploration (inputLaw x) → ∀ᵐ ω ∂x.primary.law,
  ∀ D V, Toured (surfaceInput x ω) D V → ∀ (h : ℕ) (u : MosaicMarks) (i : ℕ) (r : MosaicRequest), (mosaicRequests h)[i]? = some r → P1823.isRing r = true → ∀ b, TreeName (surfaceInput x ω) r.address b →
    ∀ S, Shape (surfaceInput x ω) (ringPath (surfaceInput x ω) D V) (mosaicRequests h) u i b S r → pieceAt x h (ω,u) i = S

/-! ### Assembly -/

/-- Almost every sample, under the law with a wall sample. -/
theorem sample_ae (hi : FieldInputMeasurable) {κ : SurfaceKind} {Ω : Type} [MeasurableSpace Ω] {x : RawSurfaceData Ω} (hx : IsSurface κ x) {A : Ω → Prop} (h : ∀ᵐ ω ∂x.primary.law, A ω) :
    ∀ᵐ s ∂surfaceLaw .marks x, A s.1 := by
  rw [← (hi _ _ x hx .marks (by decide)).2.1] at h
  exact ae_of_ae_map measurable_fst.aemeasurable h

/-- Every caller lives and has a positive perimeter. -/
theorem live_ae (h1 : S48.TreeExists) (h3 : S48.FanTheorem) {κ : SurfaceKind} {Ω : Type} [MeasurableSpace Ω] {x : RawSurfaceData Ω} (hx : IsSurface κ x) :
    ∀ᵐ ω ∂x.primary.law, ∀ a, ∃ p, nodeAt (surfaceInput x ω) a = some p ∧ 0 < lifeOf p ∧ 0 < perimOf p := by
  filter_upwards [P1848.sam_ae h1 h3 hx] with ω S a
  obtain ⟨p,hp,hg⟩ := P964.present S.typ.conv.good a
  exact ⟨p,by show (match (x.primary.limit ω).tree a with | .inl _ => none | .inr p => some p) = some p; rw [hp],hg.life_pos,hg.start⟩

/-- The names of callers do not see the marks. -/
theorem follows_reframe (z a : ℂ) (v : SurfaceInput) (c : ℝ) : ∀ l b d, P1995.Follows (reframe z a v) c b l d = P1995.Follows v c b l d
  | [], b, d => rfl
  | i :: l, b, d => by simp only [P1995.Follows, follows_reframe z a v c l]; rfl

theorem name_reframe (z a : ℂ) (v : SurfaceInput) (A b : S12.Address) : TreeName (reframe z a v) A b = TreeName v A b := by
  match A with
  | [] => rfl
  | 0 :: l => exact follows_reframe z a v _ l _ _
  | (i + 1) :: l => exact follows_reframe z a v _ (i :: l) _ _

theorem upper_empty {A : ℕ → Set ST1.Sphere} (h : ∀ j, A j = ∅) : spatialUpperLimit A = ∅ := by
  refine subset_empty_iff.1 fun z hz => ?_
  have := mem_iInter.1 hz 0
  simp [h] at this

theorem piece_none {Ω : Type} [MeasurableSpace Ω] (x : RawSurfaceData Ω) (h : ℕ) (p : Ω × MosaicMarks) (i : ℕ) (hn : (mosaicRequests h)[i]? = none) : pieceAt x h p i = ∅ := by
  refine upper_empty fun j => ?_
  have : (finiteMosaicPieces (x.primary.finite j p.1) (x.primary.scale j) h p.2)[i]? = none := by
    rw [List.getElem?_eq_none_iff] at hn ⊢
    simpa [finiteMosaicPieces] using hn
  rw [this]; exact image_empty _

theorem ring_same {r r' : MosaicRequest} (h : SameRequest r r') : P1823.isRing r' = P1823.isRing r := by cases r <;> cases r' <;> first | rfl | exact h.elim

theorem shape_jump {v : SurfaceInput} {ρ q u i b S r} (h : Shape v ρ q u i b S r) (hj : r.isJump = true) : ∃ n k τ, JumpIs v q u i r.address b n k τ := by
  cases r with
  | bridge A ε => obtain ⟨n,k,τ,h,-⟩ := h; exact ⟨n,k,τ,h⟩
  | face A ε => obtain ⟨n,k,τ,h,-⟩ := h; exact ⟨n,k,τ,h⟩
  | chunk A ε t t' => obtain ⟨n,k,τ,-,-,h,-⟩ := h; exact ⟨n,k,τ,h⟩
  | _ => cases hj

/-- **`P2067.ExactCuts` from three pieces.** -/
theorem ExactCuts_plan (hi : CriticalFK.I01.FieldInputMeasurable) (hT : CriticalFK.S48.TreeExists) (hF : CriticalFK.S48.FanTheorem)
    (g1 : CriticalFK.P2067.Gap1) (g2 : CriticalFK.P2067.Gap2) (g3 : CriticalFK.P2067.Gap3) : CriticalFK.P2067.ExactCuts := by
  intro κ κ' Ω Ω' _ _ _ _ x y T T' F F' L N t hx hy ex ey hv ht hr z a Z ha U W hW K hK hKW e G hG hg ρ hρ hZ m Γ hΓ hl hnorm
  have fx := hΓ.fst_ae (sample_ae hi hx.1 ((P2036.facts_sample hT hF hx.1).and ((live_ae hT hF hx.1).and ((P703.surface_marks hx.1).and ((g1 κ Ω x hx.1 ex e.1 m).and ((g2 κ Ω x hx.1 ex).and (g3 κ Ω x hx.1 ex)))))))
  have fy := hΓ.snd_ae (sample_ae hi hy.1 ((P2036.facts_sample hT hF hy.1).and ((live_ae hT hF hy.1).and ((g2 κ' Ω' y hy.1 ey).and (g3 κ' Ω' y hy.1 ey)))))
  filter_upwards [fx,fy,hl] with r ⟨x1,x2,x3,x4,⟨x5,x6⟩,x7⟩ ⟨y1,y2,⟨y5,y6⟩,y7⟩ hr
  filter_upwards [x4] with u hu hGu hB
  replace hu := hu (hg _ hGu).1.2.1 hB
  set v := surfaceInput x r.1.1 with hv
  set v' := surfaceInput y r.2.1 with hv'
  set q := mosaicRequests e.1.key.requests with hq
  obtain ⟨D,D',R,R',N1,N2,hroot⟩ := hr.start
  obtain ⟨V,TV⟩ := toured R N1
  obtain ⟨V',TV'⟩ := toured R' N2
  change Toured v D V at TV
  change Toured v' D' V' at TV'
  have Fv := tree_fine x1 TV x2
  have Fv' := tree_fine y1 TV' y2
  obtain ⟨φ,θ,s1,s2,s3,s4⟩ := hr.link.skeleton
  have P : Partners m (reframe z a v) v' φ θ := ⟨s1,s2,s3,s4⟩
  obtain ⟨hsh,hfr⟩ : marksHaveShape q u ∧ CutFree q := by
    obtain ⟨bound,hb⟩ := (hg _ hGu).1.2.1
    obtain ⟨j,hj⟩ := (show ∀ᶠ j in atTop, (r.1.1,u) ∈ finiteChartEvent x.primary e.1 bound j from hb).exists
    exact ⟨hj.1.1,free_of hj.2.1⟩
  have hB' : Below m (reframe z a v) q u := by
    intro i r₀ h
    simp only [name_reframe]
    exact hB i r₀ h
  have C : Cast m (reframe z a v) v' φ θ q u := ⟨⟨Fv.apart,Fv.once,Fv.big,Fv.live⟩,Fv',P,hB',hsh⟩
  have hinj : Function.Injective v.2.1.1.1.2 := x3
  have rings : ∀ d, ∃ g, Encodable.encode d < m → (d = [] ∨ ∃ b n k τ c, d = kid b n ∧ Encodable.encode b < m ∧ BornAt (reframe z a v) b n k τ ∧ nodeAt (reframe z a v) d = some c ∧ c.2.1 = true) →
      RingMatch (fun c => (P1991.move z a ha).symm (ringPath v D V d c)) (ringPath v' D' V' (φ d)) g := fun d => by
    by_cases h : Encodable.encode d < m ∧ (d = [] ∨ ∃ b n k τ c, d = kid b n ∧ Encodable.encode b < m ∧ BornAt (reframe z a v) b n k τ ∧ nodeAt (reframe z a v) d = some c ∧ c.2.1 = true)
    · obtain ⟨g,hg⟩ := rings_match x1 y1 TV TV' ha hinj hroot P d h.1 h.2
      exact ⟨g,fun _ _ => hg⟩
    · exact ⟨id,fun h1 h2 => absurd ⟨h1,h2⟩ h⟩
  choose H hH using rings
  obtain ⟨q',l',w,w1,w2,w3,w4,w6,w7,w5⟩ := transfer C (hnorm.form.cut) hfr (ρ := fun d c => (P1991.move z a ha).symm (ringPath v D V d c)) (ρ' := ringPath v' D' V') (H := H) hH
  replace w5 : ∀ (i : ℕ) (r r' : MosaicRequest), q[i]? = some r → q'[i]? = some r' →
      (∀ n b, TreeName v (r.address.take n) b → n ≤ r.address.length → TreeName v' (r'.address.take n) (φ b)) ∧
      (∀ b S, TreeName v r.address b → Shape (reframe z a v) (fun d c => (P1991.move z a ha).symm (ringPath v D V d c)) q u i b S r → Shape v' (ringPath v' D' V') q' (w,l') i (φ b) S r') ∧
      ∀ b n k τ, TreeName v r.address b → JumpIs v q u i r.address b n k τ → ∃ n', φ (kid b n) = kid (φ b) n' ∧ JumpIs v' q' (w,l') i r'.address (φ b) n' k (θ b τ) := by
    simp only [name_reframe] at w5
    exact w5
  have eq' : mosaicRequests (Encodable.encode q') = q' := by simp [mosaicRequests]
  have zero : ∀ b, θ b 0 = 0 := fun b => map_bot (θ b)
  -- what is left at time 0
  have left0 : ∀ b, Encodable.encode b < m → rest .marks v' (φ b) 0 = affineSphere z a ⁻¹' rest .marks v b 0 := fun b hb => by
    obtain ⟨p,p1,p2,-⟩ := x2 b
    have := rest_same (P.route b hb) (s := 0) ⟨p,p1,by exact_mod_cast p2⟩
    rw [zero, P1991.rest_reframe ha hinj] at this
    exact this
  have partner : ∀ {i : ℕ} {r₀ : MosaicRequest}, q[i]? = some r₀ → ∃ r', q'[i]? = some r' := fun {i r₀} h => by
    have hlt : i < q'.length := by rw [w1.length]; exact (List.getElem?_eq_some_iff.1 h).1
    exact ⟨_,List.getElem?_eq_getElem hlt⟩
  have nameOf : ∀ {i : ℕ} {r₀ : MosaicRequest}, q[i]? = some r₀ → ∃ b, TreeName v r₀.address b ∧ Encodable.encode b < m := fun {i r₀} h => by
    obtain ⟨b,b1,b2⟩ := (hB i r₀ h).1 _ le_rfl
    rw [List.take_length] at b1
    exact ⟨b,b1,b2⟩
  have nameOf' : ∀ {i : ℕ} {r₀ r' : MosaicRequest} {b : S12.Address}, q[i]? = some r₀ → q'[i]? = some r' → TreeName v r₀.address b → TreeName v' r'.address (φ b) := fun {i r₀ r' b} h h' hb => by
    have := (w5 i r₀ r' h h').1 r₀.address.length b (by rw [List.take_length]; exact hb) le_rfl
    rwa [← (w1.form i r₀ r' h h').2.2, List.take_length] at this
  refine ⟨Encodable.encode q',l',w,?_⟩
  refine ⟨by rw [eq']; exact w1,by rw [eq']; exact w2,by rw [eq']; exact w3,w4,fun i => ?_,fun i r₀ h hj => ?_,fun i r₀ r' h h' n hn => ?_,by rw [eq']; exact w6,by rw [eq']; exact w7⟩
  · cases h : q[i]? with
    | none =>
      have h' : q'[i]? = none := by rw [List.getElem?_eq_none_iff] at h ⊢; rw [w1.length]; exact h
      rw [piece_none x _ _ i h, piece_none y _ _ i (by rw [eq']; exact h')]
      exact preimage_empty.symm
    | some r₀ =>
      obtain ⟨r',h'⟩ := partner h
      obtain ⟨b,b1,b2⟩ := nameOf h
      obtain ⟨S,hS⟩ := hu i r₀ h b b1 (ringPath v D V)
      have e1 : pieceAt x e.1.key.requests (r.1.1,u) i = S := by
        cases hk : P1823.isRing r₀ with
        | false => exact ((x6 _ u i r₀ h b b1).1 hk) _ S hS
        | true => exact x7 D V TV _ u i r₀ h hk b b1 S hS
      have hS' := (w5 i r₀ r' h h').2.1 b _ b1 (shape_reframe ha hinj (ρ₀ := fun d c => (P1991.move z a ha).symm (ringPath v D V d c))
        (fun d c => by rw [← P1991.move_apply ha, Homeomorph.apply_symm_apply]) hS)
      have b1' := nameOf' h h' b1
      rw [← eq'] at h' hS'
      have k1 := ring_same (w1.form i r₀ r' h (by rw [← eq']; exact h')).1
      rw [e1]
      cases hk : P1823.isRing r' with
      | false => exact ((y6 _ (w,l') i r' h' _ b1').1 hk) _ _ hS'
      | true => exact y7 D' V' TV' _ (w,l') i r' h' hk _ b1' _ hS'
  · obtain ⟨r',h'⟩ := partner h
    obtain ⟨b,b1,b2⟩ := nameOf h
    obtain ⟨S,hS⟩ := hu i r₀ h b b1 (ringPath v D V)
    obtain ⟨n,k,τ,hJ⟩ := shape_jump hS hj
    obtain ⟨n',e1,hJ'⟩ := (w5 i r₀ r' h h').2.2 b n k τ b1 hJ
    have b1' := nameOf' h h' b1
    have hlt := C.child_lt (by rw [name_reframe]; exact b1) hJ
    rw [← eq'] at h' hJ'
    rw [(x6 _ u i r₀ h b b1).2 n k τ hJ, (y6 _ (w,l') i r' h' _ b1').2 n' k _ hJ', ← e1]
    exact left0 _ hlt
  · rw [eq'] at h'
    obtain ⟨b,b1,b2⟩ := (hB i r₀ h).1 n hn
    rw [x5 _ b b1, y5 _ _ ((w5 i r₀ r' h h').1 n b b1 hn)]
    exact left0 b b2

/-- **`P1995.Gap2` from three pieces.** -/
theorem Gap2_plan (hi : CriticalFK.I01.FieldInputMeasurable) (hT : CriticalFK.S48.TreeExists) (hF : CriticalFK.S48.FanTheorem)
    (g1 : CriticalFK.P2067.Gap1) (g2 : CriticalFK.P2067.Gap2) (g3 : CriticalFK.P2067.Gap3) : CriticalFK.P1995.Gap2 :=
  OnLinks.iff.1 (ExactCuts_plan hi hT hF g1 g2 g3)

end CriticalFK.P2067
#print axioms CriticalFK.P2067.Gap2_plan
