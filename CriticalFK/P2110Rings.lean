import CriticalFK.P2110Ticks
import CriticalFK.P2110Slots

/-! P2110, part 13: the slices of the rings (`Env.ring`): numbers of bases, places in x and y, and their order (`Env.slices`). -/
noncomputable section
open Set MeasureTheory Filter Topology
open scoped ENNReal NNReal Classical
namespace CriticalFK.P2110
open I01 P701 P1621 P1622 P1998 P1995 P598 P2067 P2069
open P2036 (nd)
open P1374 (At)

/-- The root or a positive child: its rim is run through from the point where it was touched. -/
def Whole' (v : SurfaceInput) (m : ℕ) (d : S12.Address) : Prop := d = [] ∨ ∃ b n k τ c, d = kid b n ∧ Encodable.encode b < m ∧ BornAt v b n k τ ∧ nodeAt v d = some c ∧ c.2.1 = true

section
variable {Ω Ω' : Type} [MeasurableSpace Ω] [MeasurableSpace Ω']

/-- What is used of the rims ρ of x and ρ' of y (`P2067.Gap3` at one sample, `P2067.rings_match`, `rim_once`). -/
structure Rims (x : RawSurfaceData Ω) (y : RawSurfaceData Ω') (z a : ℂ) (h : ℕ) (ω : Ω) (u : MosaicMarks) (ω' : Ω') (m : ℕ) (φ : S12.Address → S12.Address) (ρ ρ' : S12.Address → ℝ → ST1.Sphere) (H : S12.Address → ℝ → ℝ) : Prop where
  change : ∀ d, Encodable.encode d < m → Whole' (surfaceInput x ω) m d → Change (H d)
  arcs : ∀ d, Encodable.encode d < m → Whole' (surfaceInput x ω) m d → ∀ c ∈ Icc (0 : ℝ) 1, ∀ c' ∈ Icc (0 : ℝ) 1, c < c' → ρ' (φ d) '' Icc (H d c) (H d c') = affineSphere z a ⁻¹' (ρ d '' Icc c c')
  once' : ∀ d, (d = [] ∨ ∃ b n k τ c, d = kid b n ∧ BornAt (surfaceInput y ω') b n k τ ∧ nodeAt (surfaceInput y ω') d = some c ∧ c.2.1 = true) → Once (ρ' d)
  read : ∀ (i : ℕ) (r : MosaicRequest), (mosaicRequests h)[i]? = some r → P1823.isRing r = true → ∀ b, TreeName (surfaceInput x ω) r.address b → ∀ S, Shape (surfaceInput x ω) ρ (mosaicRequests h) u i b S r → pieceAt x h (ω,u) i = S
  read' : ∀ (h : ℕ) (u : MosaicMarks) (i : ℕ) (r : MosaicRequest), (mosaicRequests h)[i]? = some r → P1823.isRing r = true → ∀ b, TreeName (surfaceInput y ω') r.address b →
    ∀ S, Shape (surfaceInput y ω') ρ' (mosaicRequests h) u i b S r → pieceAt y h (ω',u) i = S

/-- The slices of a request at one stage. -/
theorem slice_eq {S : Stage} {i : ℕ} {r : MosaicRequest} (hr : S.req i = some r) (hc : r.isChunk = true)
    (he : r.isJump = true → ∀ ε, jumpOf r = some (true,ε) → ∃ k e, mosaicJump S.x r.address S.P ε true (S.m.2[i]?.getD 0) = some (k,e)) :
    ∀ b, S.slice i b = ⌊(S.ring i : ℝ) * mosaicTime S.m (cutOf r b)⌋₊ := by
  cases r with
  | central t t' =>
    obtain ⟨-,h1,h2⟩ := central_ends hr
    intro b; rw [h2,h1]; rfl
  | chunk A ε t t' =>
    obtain ⟨k,e,h⟩ := he rfl ε rfl
    obtain ⟨h1,h2⟩ := chunk_ends hr h
    intro b; rw [h2,h1]; rfl
  | face A ε =>
    obtain ⟨k,e,h⟩ := he rfl ε rfl
    simp only [MosaicRequest.address] at h
    intro b
    unfold Stage.slice Stage.ring
    rw [piece_eq hr]
    simp only [Option.map_some, Option.getD_some, readMosaicPiece, MosaicRequest.address, h]
    cases b <;> cases hs : e.step <;> simp [cutOf, mosaicTime]
  | _ => cases hc

theorem ring_eq {S : Stage} {i : ℕ} {r : MosaicRequest} (hr : S.req i = some r) (hc : r.isChunk = true) {ε} (hj : jumpOf r = some (true,ε)) {k e} (h : mosaicJump S.x r.address S.P ε true (S.m.2[i]?.getD 0) = some (k,e)) :
    S.ring i = (runsOf e.step).length := by
  cases r with
  | central t t' => cases hj
  | chunk A ε t t' => cases hj; exact (chunk_ends hr h).1
  | face A ε =>
    cases hj
    simp only [MosaicRequest.address] at h
    unfold Stage.ring
    rw [piece_eq hr]
    simp only [Option.map_some, Option.getD_some, readMosaicPiece, MosaicRequest.address, h]
    cases hs : e.step <;> simp [runsOf]
  | _ => cases hc

/-- The step of a jump with a face. -/
theorem face_step {X : PalmSample} {A P ε r k e} (h : mosaicJump X A P ε true r = some (k,e)) : (mosaicTrace X A)[k]? = some e ∧ ∃ side runs, e.step = .face side runs := by
  unfold mosaicJump at h
  obtain ⟨k',h1,h2⟩ := Option.bind_eq_some_iff.1 h
  obtain ⟨e',h3,h4⟩ := Option.bind_eq_some_iff.1 h2
  cases h4
  refine ⟨h3,?_⟩
  have := (List.mem_filter.1 (List.mem_of_getElem? h1)).2
  rw [h3] at this
  simp only [Option.map_some] at this
  cases hs : e.step with
  | bridge s j => rw [hs] at this; simp at this
  | face s v => exact ⟨s,v,rfl⟩

theorem ring_large' {x : RawSurfaceData Ω} {ω : Ω} (S : P1860.Fit x ω) {A b : S12.Address} (hf : P873.Follows x.primary ω A b) {n l τ} (hb : BornAt (surfaceInput x ω) b n l τ) {I : ℕ → ℕ}
    (hI : At x.primary ω b (nd (surfaceInput x ω) b) I τ) {N : ℕ → ℕ} {ε : ℚ} {k : ℕ}
    (hN : ∀ᶠ j in atTop, ∃ e, mosaicJump (x.primary.finite j ω) A (x.primary.scale j) ε true k = some (I j,e) ∧ N j = (runsOf e.step).length) : Tendsto N atTop atTop := by
  have F := P2066.facts_of S
  refine tendsto_atTop.2 fun M => ?_
  filter_upwards [hN,P1514.ring_large S.sam.fine.base (F.tree.node b) hf (F.jump_of hb).1 hI M] with j ⟨e,h1,h2⟩ h3
  obtain ⟨h4,side,runs,h5⟩ := face_step h1
  rw [h2,h5]; exact h3 e side runs h4 h5

variable {x : RawSurfaceData Ω} {y : RawSurfaceData Ω'} {z a : ℂ} {h : ℕ} {ω : Ω} {u : MosaicMarks} {ω' : Ω'} {h' : ℕ} {l' : List ℕ} {w₀ : Seeds} {m : ℕ} {φ : S12.Address → S12.Address}
  {θ : S12.Address → ℝ≥0 ≃o ℝ≥0} {ρ ρ' : S12.Address → ℝ → ST1.Sphere} {H : S12.Address → ℝ → ℝ}

theorem moves_jump {r : MosaicRequest} (h : r.isJump = true) : P866.moves r = true := by cases r <;> first | rfl | cases h

theorem blue_pos (S : P1860.Fit x ω) : ∀ᶠ j in atTop, 0 < palmBlue (x.primary.finite j ω) := (P1514.blue_tendsto S.sam.fine.base).eventually_gt_atTop 0

/-- The ring behind the request i. -/
structure RingAt (x : RawSurfaceData Ω) (y : RawSurfaceData Ω') (h : ℕ) (ω : Ω) (u : MosaicMarks) (ω' : Ω') (h' : ℕ) (l' : List ℕ) (w₀ : Seeds) (m : ℕ) (φ : S12.Address → S12.Address)
    (θ : S12.Address → ℝ≥0 ≃o ℝ≥0) (H : S12.Address → ℝ → ℝ) (K : Set ℕ) (i : ℕ) (r r' : MosaicRequest) (d : S12.Address) (c : Bool → ℝ) : Prop where
  change : Change (H d)
  slot : ∀ b, Slot (mosaicRequests h) u (mosaicRequests h') (w₀,l') (H d) (c b) (cutOf r b) (cutOf r' b)
  large : Tendsto (fun j => (stages x h (ω,u) j).ring i) atTop atTop
  large' : ∀ w, Tendsto (fun j => (late y h' ω' l' w₀ K w j).ring i) atTop atTop
  slice : ∀ᶠ j in atTop, ∀ b, (stages x h (ω,u) j).slice i b = ⌊((stages x h (ω,u) j).ring i : ℝ) * mosaicTime u (cutOf r b)⌋₊
  slice' : ∀ w, ∀ᶠ j in atTop, ∀ b, (late y h' ω' l' w₀ K w j).slice i b = ⌊((late y h' ω' l' w₀ K w j).ring i : ℝ) * mosaicTime (mix K w₀ w,l') (cutOf r' b)⌋₊
  kind : (P866.moves r = false ∧ d = []) ∨ (P866.moves r = true ∧ ∃ b n n' l τ I I', d = kid b n ∧ TreeName (surfaceInput x ω) r.address b ∧ Env.Jumps x y h ω u ω' h' l' m φ θ i r r' b n n' l τ I I')

namespace Env
variable (E : Env x y z a h ω u ω' h' l' w₀ m φ θ) (R : Rims x y z a h ω u ω' m φ ρ ρ' H)
include E R

/-- Two cuts of a ring, seen in y. -/
theorem slots {mk mk' : MosaicTime → MosaicTime → MosaicRequest} (hmk : Ringy mk) (hmk' : Ringy mk') {i : ℕ} {t t' t₁ t₁' : MosaicTime} (hr : (mosaicRequests h)[i]? = some (mk t t')) (hr' : (mosaicRequests h')[i]? = some (mk' t₁ t₁')) (e1 : SameTime t t₁) (e2 : SameTime t' t₁')
    {d : S12.Address} (hd : Encodable.encode d < m) (hw : Whole' (surfaceInput x ω) m d) {c c' : ℝ} (hc : RingCut u t c) (hc' : RingCut u t' c') (hcc : c < c') (hp : pieceAt x h (ω,u) i = ρ d '' Icc c c')
    (hO : Once (ρ' (φ d)))
    (hread : ∀ h₁ t', (mosaicRequests h₁)[i]? = some (mk' t₁ t') → ∀ c c', RingCut (w₀,l') t₁ c → RingCut (w₀,l') t' c' → c < c' → pieceAt y h₁ (ω',(w₀,l')) i = ρ' (φ d) '' Icc c c') :
    Slot (mosaicRequests h) u (mosaicRequests h') (w₀,l') (H d) c t t₁ ∧ Slot (mosaicRequests h) u (mosaicRequests h') (w₀,l') (H d) c' t' t₁' := by
  have G := R.change d hd hw
  have tm : ∀ s s', s ∈ (mk s s').times ∧ s' ∈ (mk s s').times := fun s s' => by rcases hmk with rfl | ⟨A,ε,rfl⟩ <;> simp [MosaicRequest.times]
  have tm' : ∀ s s', s ∈ (mk' s s').times ∧ s' ∈ (mk' s s').times := fun s s' => by rcases hmk' with rfl | ⟨A,ε,rfl⟩ <;> simp [MosaicRequest.times]
  have mem : ∀ {t c}, RingCut u t c → c ∈ Icc (0:ℝ) 1 := fun {t c} h => by
    cases t <;> first | exact h.elim | skip
    · exact ⟨h.2.1.le,h.2.2.le⟩
    · rw [show c = 0 from h]; simp
    · rw [show c = 1 from h]; simp
  have m1 := mem hc
  have m2 := mem hc'
  have hin := E.bands' _ (List.mem_of_getElem? hr')
  have place := arc_place (m := (w₀,l')) hmk' (blue_pos E.fit') hr' hO hread (A := H d c) (B := H d c') (by rw [← G.zero]; exact G.mono.monotoneOn ⟨le_rfl,zero_le_one⟩ m1 m1.1) (G.mono m1 m2 hcc)
    (by rw [← G.one]; exact G.mono.monotoneOn m2 ⟨zero_le_one,le_rfl⟩ m2.2)
    (by
      cases t <;> cases t₁ <;> first | exact e1.elim | exact hc.elim | skip
      · exact .inr ⟨_,_,_,rfl⟩
      · exact .inl ⟨rfl,by rw [show c = 0 from hc]; exact G.zero⟩
      · rw [show c = 1 from hc] at hcc; exact absurd m2.2 (not_le.2 hcc))
    (by
      cases t' <;> cases t₁' <;> first | exact e2.elim | exact hc'.elim | skip
      · exact .inr ⟨⟨_,_,_,rfl⟩,by rw [← G.one]; exact G.mono m2 ⟨zero_le_one,le_rfl⟩ hc'.2.2⟩
      · rw [show c' = 0 from hc'] at hcc; exact absurd m1.1 (not_le.2 hcc)
      · exact .inl ⟨rfl,by rw [show c' = 1 from hc']; exact G.one⟩)
    (hin _ (tm' _ _).1) (hin _ (tm' _ _).2) (by rw [E.pieces i, hp]; exact (R.arcs d hd hw c m1 c' m2 hcc).symm)
  have one : ∀ {t t₁ c}, SameTime t t₁ → RingCut u t c → mosaicTime (w₀,l') t₁ = H d c → (∀ lo hi k, t = .mark lo hi k → Band (mosaicRequests h) k lo hi) →
      (∀ lo hi k, t₁ = .mark lo hi k → Band (mosaicRequests h') k lo hi) → Slot (mosaicRequests h) u (mosaicRequests h') (w₀,l') (H d) c t t₁ := fun {t t₁ c} e hc hv b1 b2 => by
    cases t <;> cases t₁ <;> first | exact e.elim | exact hc.elim | skip
    · obtain rfl : _ = _ := e
      exact .inr (.inr ⟨_,_,_,_,_,rfl,rfl,b1 _ _ _ rfl,b2 _ _ _ rfl,hc.1,hv,hc.2⟩)
    · exact .inl ⟨rfl,rfl,hc⟩
    · exact .inr (.inl ⟨rfl,rfl,hc⟩)
  exact ⟨one e1 hc place.1 (fun lo hi k e => ⟨i,_,hr,e ▸ (tm _ _).1⟩) (fun lo hi k e => ⟨i,_,hr',e ▸ (tm' _ _).1⟩),
    one e2 hc' place.2 (fun lo hi k e => ⟨i,_,hr,e ▸ (tm _ _).2⟩) (fun lo hi k e => ⟨i,_,hr',e ▸ (tm' _ _).2⟩)⟩

/-- **The ring of a request.** -/
theorem ring (K : Set ℕ) {i : ℕ} {r r' : MosaicRequest} (hr : (mosaicRequests h)[i]? = some r) (hr' : (mosaicRequests h')[i]? = some r') (hc : r.isChunk = true) :
    ∃ d c, RingAt x y h ω u ω' h' l' w₀ m φ θ H K i r r' d c := by
  have hs := (E.form.form i r r' hr hr').1
  obtain ⟨b,hbm,hb,hf,hb',hf'⟩ := E.owner hr hr'
  -- a jump with a face
  have jumping : r.isJump = true → r'.isChunk = true → ∀ ε ε', jumpOf r = some (true,ε) → jumpOf r' = some (true,ε') →
      (∀ n k τ, JumpIs (surfaceInput x ω) (mosaicRequests h) u i r.address b n k τ → Encodable.encode (kid b n) < m → Whole' (surfaceInput x ω) m (kid b n) → Change (H (kid b n)) → Once (ρ' (φ (kid b n))) →
        (∃ n' k' τ', φ (kid b n) = kid (φ b) n' ∧ JumpIs (surfaceInput y ω') (mosaicRequests h') (w₀,l') i r'.address (φ b) n' k' τ') →
        ∃ c : Bool → ℝ, ∀ b', Slot (mosaicRequests h) u (mosaicRequests h') (w₀,l') (H (kid b n)) (c b') (cutOf r b') (cutOf r' b')) →
      ∃ d c, RingAt x y h ω u ω' h' l' w₀ m φ θ H K i r r' d c := by
    intro hj hc₁ ε ε' q q' hslot
    obtain ⟨S,hS⟩ := E.cuts i r hr b hb ρ
    obtain ⟨n,l,τ,hJ⟩ := shape_jump hS hj
    obtain ⟨n',I,I',J⟩ := E.jump hr hr' hb hJ
    have hw : Whole' (surfaceInput x ω) m (kid b n) := by
      obtain ⟨r₀,f,ε₀,q1,q2,q3,-,⟨σ,⟨k,c,a1,a2,a3,-⟩,-⟩,-⟩ := id hJ
      cases hr.symm.trans q1; cases q.symm.trans q3
      exact .inr ⟨b,n,k,σ,c,rfl,hbm,a1,a2,a3⟩
    have hO : Once (ρ' (φ (kid b n))) := by
      refine R.once' _ (.inr ?_)
      obtain ⟨r₀,f,ε₀,q1,q2,q3,-,⟨σ,⟨k,c,a1,a2,a3,-⟩,-⟩,-⟩ := J.is' w₀
      cases hr'.symm.trans q1; cases q'.symm.trans q3
      exact ⟨φ b,n',k,σ,c,J.kid_,a1,by rw [J.kid_]; exact a2,a3⟩
    have G := R.change _ J.low hw
    obtain ⟨c,hslots⟩ := hslot n l τ hJ J.low hw G hO ⟨n',l,_,J.kid_,J.is' w₀⟩
    refine ⟨kid b n,c,G,hslots,?_,fun w => ?_,?_,fun w => ?_,.inr ⟨moves_jump hj,b,n,n',l,τ,I,I',rfl,hb,J⟩⟩
    · exact ring_large' E.fit hf J.born J.at_ ((J.step true ε q).mono fun j ⟨e,he⟩ => ⟨e,he,ring_eq (S := stages x h (ω,u) j) hr hc q he⟩)
    · exact ring_large' E.fit' hf' J.born' J.at' ((J.step' true ε' q').mono fun j ⟨e,he⟩ => ⟨e,he,ring_eq (S := late y h' ω' l' w₀ K w j) hr' hc₁ q' he⟩)
    · filter_upwards [J.step true ε q] with j ⟨e,he⟩
      exact slice_eq (S := stages x h (ω,u) j) hr hc fun _ ε₁ q₁ => by cases q.symm.trans q₁; exact ⟨_,e,he⟩
    · filter_upwards [J.step' true ε' q'] with j ⟨e,he⟩
      exact slice_eq (S := late y h' ω' l' w₀ K w j) hr' hc₁ fun _ ε₁ q₁ => by cases q'.symm.trans q₁; exact ⟨_,e,he⟩
  cases r with
  | central t t' =>
    cases r' with
    | central t₁ t₁' =>
      have hbn : b = [] := hb
      subst hbn
      have hw : Whole' (surfaceInput x ω) m [] := .inl rfl
      have G := R.change _ hbm hw
      obtain ⟨S,hS⟩ := E.cuts i _ hr [] hb ρ
      have hp := R.read i _ hr rfl [] hb S hS
      obtain ⟨c,c',c1,c2,c3,rfl⟩ := hS
      have e0 := E.partners.blue
      have hsl := E.slots R (.inl rfl) (.inl rfl) hr hr' hs.1 hs.2 hbm hw c1 c2 c3 hp (R.once' _ (.inl e0)) fun h₁ t'' hr₁ d d' a1 a2 a3 => by
        rw [e0]; exact R.read' h₁ (w₀,l') i _ hr₁ rfl [] rfl _ ⟨d,d',a1,a2,a3,rfl⟩
      refine ⟨[],fun b => if b then c' else c,G,Bool.rec hsl.1 hsl.2,?_,fun w => ?_,.of_forall fun j => ?_,fun w => .of_forall fun j => ?_,.inl ⟨rfl,rfl⟩⟩
      · exact (P1514.blue_tendsto E.fit.sam.fine.base).congr fun j => (central_ends (S := stages x h (ω,u) j) hr).2.1.symm
      · exact (P1514.blue_tendsto E.fit'.sam.fine.base).congr fun j => (central_ends (S := late y h' ω' l' w₀ K w j) hr').2.1.symm
      · exact slice_eq (S := stages x h (ω,u) j) hr rfl fun h => by cases h
      · exact slice_eq (S := late y h' ω' l' w₀ K w j) hr' rfl fun h => by cases h
    | _ => exact hs.elim
  | face A ε =>
    cases r' with
    | face A' ε' =>
      refine jumping rfl rfl ε ε' rfl rfl fun n k τ hJ _ _ _ _ _ => ⟨fun b => if b then 1 else 0,fun b => ?_⟩
      cases b
      · exact .inl ⟨rfl,rfl,rfl⟩
      · exact .inr (.inl ⟨rfl,rfl,rfl⟩)
    | _ => exact hs.elim
  | chunk A ε t t' =>
    cases r' with
    | chunk A' ε' t₁ t₁' =>
      refine jumping rfl rfl ε ε' rfl rfl fun n k τ hJ hlow hw G hO ⟨n',k',τ',e0,hJ'⟩ => ?_
      obtain ⟨S,hS⟩ := E.cuts i _ hr b hb ρ
      have hp := R.read i _ hr rfl b hb S hS
      obtain ⟨n₂,k₂,τ₂,c,c',hJ₂,c1,c2,c3,rfl⟩ := hS
      have en : n₂ = n := by
        obtain ⟨_,_,_,q1,q2,q3,q4,q5,-⟩ := hJ
        obtain ⟨_,_,_,p1,p2,p3,p4,p5,-⟩ := hJ₂
        cases q1.symm.trans p1; cases q3.symm.trans p3
        exact picks_unique E.fine (by exact_mod_cast q4) p5 q5
      subst en
      have hsl := E.slots R (mk := .chunk A ε) (mk' := .chunk A' ε') (.inr ⟨A,ε,rfl⟩) (.inr ⟨A',ε',rfl⟩) hr hr' hs.1 hs.2 hlow hw c1 c2 c3 hp hO fun h₁ t'' hr₁ d d' a1 a2 a3 => by
        obtain ⟨_,_,_,q1,q2,q3,q4,q5,q6⟩ := hJ'
        cases hr'.symm.trans q1; cases q3
        rw [e0]
        exact R.read' h₁ (w₀,l') i _ hr₁ rfl (φ b) hb' _ ⟨n',k',τ',d,d',⟨_,true,ε',hr₁,rfl,rfl,q4,q5,q6⟩,a1,a2,a3,rfl⟩
      exact ⟨fun b => if b then c' else c,Bool.rec hsl.1 hsl.2⟩
    | _ => exact hs.elim
  | _ => cases hc
end Env
end
end CriticalFK.P2110
