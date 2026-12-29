import CriticalFK.P2110Env

/-! P2110, part 8: every cut of a clock of the chart has its partner in y (`Env.tick`): first and last step of every moving request, and the births of the named children (`Env.birth`). -/
noncomputable section
open Set MeasureTheory Filter Topology
open scoped ENNReal NNReal Classical
namespace CriticalFK.P2110
open I01 P701 P1621 P1622 P1998 P1995 P598 P2067 P2069
open P2036 (nd)
open P1374 (At)

section
variable {Ω Ω' : Type} [MeasurableSpace Ω] [MeasurableSpace Ω']
variable {x : RawSurfaceData Ω} {y : RawSurfaceData Ω'} {z a : ℂ} {h : ℕ} {ω : Ω} {u : MosaicMarks} {ω' : Ω'} {h' : ℕ} {l' : List ℕ} {w₀ : Seeds} {m : ℕ} {φ : S12.Address → S12.Address}
  {θ : S12.Address → ℝ≥0 ≃o ℝ≥0}

/-- The stages of y at the seeds which are w₀ on K and w elsewhere. -/
abbrev late (y : RawSurfaceData Ω') (h' : ℕ) (ω' : Ω') (l' : List ℕ) (w₀ : Seeds) (K : Set ℕ) (w : Seeds) (j : ℕ) : Stage := stages y h' (ω',(mix K w₀ w,l')) j

/-- Two sequences of steps belong to one cut of the clock of b. -/
def Tied (x : RawSurfaceData Ω) (y : RawSurfaceData Ω') (h : ℕ) (ω : Ω) (u : MosaicMarks) (ω' : Ω') (h' : ℕ) (l' : List ℕ) (w₀ : Seeds) (φ : S12.Address → S12.Address)
    (θ : S12.Address → ℝ≥0 ≃o ℝ≥0) (K : Set ℕ) (b : S12.Address) (f : ℕ → ℕ) (g : Seeds → ℕ → ℕ) : Prop :=
  ∃ s κ, Twin x y ω u (mosaicRequests h) ω' l' w₀ (mosaicRequests h') φ b (θ b) K s f g κ

theorem Twin.congr {q q' : MosaicRequests} {b : S12.Address} {θ : ℝ≥0 ≃o ℝ≥0} {K : Set ℕ} {s f f' g g' κ} (H : Twin x y ω u q ω' l' w₀ q' φ b θ K s f g κ) (e : ∀ᶠ j in atTop, f' j = f j)
    (e' : ∀ w, ∀ᶠ j in atTop, g' w j = g w j) : Twin x y ω u q ω' l' w₀ q' φ b θ K s f' g' κ := by
  cases κ with
  | start =>
    obtain ⟨h0,h1,h2⟩ := H
    exact ⟨h0,(e.and h1).mono fun j h => h.1.trans h.2,fun w => ((e' w).and (h2 w)).mono fun j h => h.1.trans h.2⟩
  | mark k =>
    obtain ⟨lo,hi,lo',hi',h1,h2,h3,h4,h5,h6,h7,h8⟩ := H
    exact ⟨lo,hi,lo',hi',h1,h2,h3,h4,h5,h6,(e.and h7).mono fun j h => h.1.trans h.2,fun w => ((e' w).and (h8 w)).mono fun j h => h.1.trans h.2⟩
  | kid n c =>
    obtain ⟨n',l,I,I',h1,h2,h3,h4,h5,h6⟩ := H
    exact ⟨n',l,I,I',h1,h2,h3,h4,(e.and h5).mono fun j h => h.1.trans h.2,fun w => ((e' w).and (h6 w)).mono fun j h => h.1.trans h.2⟩

namespace Env
variable (E : Env x y z a h ω u ω' h' l' w₀ m φ θ)
include E

theorem pair (b : S12.Address) : Pair x y ω u (mosaicRequests h) ω' l' w₀ (mosaicRequests h') φ b (θ b) := ⟨E.fit,E.fit',E.fine,E.fine',E.shape,E.shape',E.apart⟩

/-- Requests of one caller have partners of one caller. -/
theorem address_same {i i₀ : ℕ} {r r' r₀ r₀' : MosaicRequest} (hr : (mosaicRequests h)[i]? = some r) (hr' : (mosaicRequests h')[i]? = some r') (hr₀ : (mosaicRequests h)[i₀]? = some r₀) (hr₀' : (mosaicRequests h')[i₀]? = some r₀')
    (e : r₀.address = r.address) : r₀'.address = r'.address := by
  have := (E.form.names i₀ i r₀ r r₀' r' hr₀ hr hr₀' hr' _ le_rfl _ le_rfl).2 (by rw [List.take_length,List.take_length]; exact e)
  rwa [← (E.form.form i₀ r₀ r₀' hr₀ hr₀').2.2, ← (E.form.form i r r' hr hr').2.2, List.take_length, List.take_length] at this

variable (K : Set ℕ)

/-- The two steps at a designated jump. -/
theorem jump_tied {i : ℕ} {r r' : MosaicRequest} (hr : (mosaicRequests h)[i]? = some r) (hr' : (mosaicRequests h')[i]? = some r') {b : S12.Address} {n n' l τ I I'}
    (J : Jumps x y h ω u ω' h' l' m φ θ i r r' b n n' l τ I I') (hj : r.isJump = true) (c : ℕ) :
    Twin x y ω u (mosaicRequests h) ω' l' w₀ (mosaicRequests h') φ b (θ b) K τ (fun j => I j + c) (fun _ j => I' j + c) (.kid n c) :=
  ⟨n',l,I,I',J.born,J.kid_,J.at_,J.at',.of_forall fun _ => rfl,fun _ => .of_forall fun _ => rfl⟩

/-- **Partners of cuts.** -/
theorem cut {i : ℕ} {r r' : MosaicRequest} (hr : (mosaicRequests h)[i]? = some r) (hr' : (mosaicRequests h')[i]? = some r') {b : S12.Address} (hb : TreeName (surfaceInput x ω) r.address b)
    {t t' : MosaicTime} (ht : t ∈ r.times) (ht' : t' ∈ r'.times) (hs : SameTime t t') {q : Bool} {s : ℝ≥0} (hc : CutAt (surfaceInput x ω) (mosaicRequests h) u r.address b q t s)
    (hm : ∀ lo hi k, t' = .mark lo hi k → mosaicTime (w₀,l') t' = θ b s) :
    Tied x y h ω u ω' h' l' w₀ φ θ K b (fun j => stepAt (stages x h (ω,u) j) r.address t) (fun w j => stepAt (late y h' ω' l' w₀ K w j) r'.address t') := by
  have desig : ∀ {i₀}, (∃ n l, JumpIs (surfaceInput x ω) (mosaicRequests h) u i₀ r.address b n l s) → ∃ (n : ℕ) (I I' : ℕ → ℕ),
      Twin x y ω u (mosaicRequests h) ω' l' w₀ (mosaicRequests h') φ b (θ b) K s (fun j => I j + 0) (fun _ j => I' j + 0) (.kid n 0) ∧
      Twin x y ω u (mosaicRequests h) ω' l' w₀ (mosaicRequests h') φ b (θ b) K s (fun j => I j + 1) (fun _ j => I' j + 1) (.kid n 1) ∧
      (∀ᶠ j in atTop, stepAt (stages x h (ω,u) j) r.address (.beforeJump i₀) = I j ∧ stepAt (stages x h (ω,u) j) r.address (.afterJump i₀) = I j + 1) ∧
      ∀ w, ∀ᶠ j in atTop, stepAt (late y h' ω' l' w₀ K w j) r'.address (.beforeJump i₀) = I' j ∧ stepAt (late y h' ω' l' w₀ K w j) r'.address (.afterJump i₀) = I' j + 1 := by
    rintro i₀ ⟨n,l,hJ⟩
    obtain ⟨r₀,f,ε,q1,q2,q3,-⟩ := id hJ
    obtain ⟨r₀',q1'⟩ := E.partner q1
    rw [← q2] at hJ hb
    obtain ⟨n',I,I',J⟩ := E.jump q1 q1' hb hJ
    have hj : r₀.isJump = true := by cases r₀ <;> first | rfl | cases q3
    obtain ⟨ε',q3'⟩ := jumpOf_same (E.form.form i₀ r₀ r₀' q1 q1').1 q3
    have q2' := E.address_same hr hr' q1 q1' q2
    refine ⟨n,I,I',E.jump_tied K q1 q1' J hj 0,E.jump_tied K q1 q1' J hj 1,?_,fun w => ?_⟩
    · filter_upwards [J.step f ε q3] with j ⟨e,he⟩
      rw [← q2]; exact designated_eq (S := stages x h (ω,u) j) q1 q3 he
    · filter_upwards [J.step' f ε' q3'] with j ⟨e,he⟩
      rw [← q2']; exact designated_eq (S := late y h' ω' l' w₀ K w j) q1' q3' he
  cases t <;> cases t' <;> try exact hs.elim
  · obtain rfl : _ = _ := hs
    obtain ⟨h1,h2,h3⟩ := hc
    exact ⟨s,.mark _,_,_,_,_,⟨i,r,hr,ht⟩,⟨i,r',hr',ht'⟩,h1,h2,h3,hm _ _ _ rfl,.of_forall fun _ => rfl,fun w => .of_forall fun _ => rfl⟩
  · exact ⟨s,.start,hc.2,.of_forall fun _ => rfl,fun w => .of_forall fun _ => rfl⟩
  · exact hc.elim
  · obtain rfl : _ = _ := hs
    obtain ⟨n,I,I',T0,-,e,e'⟩ := desig hc.2
    exact ⟨s,_,T0.congr (e.mono fun j h => h.1) fun w => (e' w).mono fun j h => h.1⟩
  · obtain rfl : _ = _ := hs
    obtain ⟨n,I,I',-,T1,e,e'⟩ := desig hc.2
    exact ⟨s,_,T1.congr (e.mono fun j h => h.2) fun w => (e' w).mono fun j h => h.2⟩

/-- **First and last step of a moving request.** -/
theorem tick {i : ℕ} {r : MosaicRequest} (hr : (mosaicRequests h)[i]? = some r) (hv : P866.moves r = true) {b : S12.Address} (hb : TreeName (surfaceInput x ω) r.address b) :
    Tied x y h ω u ω' h' l' w₀ φ θ K b (fun j => (stages x h (ω,u) j).first i) (fun w j => (late y h' ω' l' w₀ K w j).first i) ∧
    Tied x y h ω u ω' h' l' w₀ φ θ K b (fun j => (stages x h (ω,u) j).last i) (fun w j => (late y h' ω' l' w₀ K w j).last i) := by
  obtain ⟨r',hr'⟩ := E.partner hr
  obtain ⟨b₁,hbm,h2,-,h4,-⟩ := E.owner hr hr'
  obtain rfl := name_unique E.fine _ hb h2
  have hs := (E.form.form i r r' hr hr').1
  have hin := E.bands' r' (List.mem_of_getElem? hr')
  obtain ⟨S,hS⟩ := E.cuts i r hr b hb (fun _ _ => default)
  have R := E.partners.route b hbm
  -- the piece of y is the piece of x
  have piece : P1823.isRing r = false → pieceAt y h' (ω',(w₀,l')) i = affineSphere z a ⁻¹' S := fun hk => by
    rw [E.pieces i, (E.seen.piece h u i r hr b hb).1 hk _ S hS]
  have jumping : r.isJump = true → Tied x y h ω u ω' h' l' w₀ φ θ K b (fun j => (stages x h (ω,u) j).first i) (fun w j => (late y h' ω' l' w₀ K w j).first i) ∧
      Tied x y h ω u ω' h' l' w₀ φ θ K b (fun j => (stages x h (ω,u) j).last i) (fun w j => (late y h' ω' l' w₀ K w j).last i) := fun hj => by
    obtain ⟨n,l,τ,hJ⟩ := shape_jump hS hj
    obtain ⟨n',I,I',J⟩ := E.jump hr hr' hb hJ
    obtain ⟨f,ε,q3⟩ := isJump_of hj
    obtain ⟨ε',q3'⟩ := jumpOf_same hs q3
    have e : ∀ᶠ j in atTop, (stages x h (ω,u) j).first i = I j + 0 ∧ (stages x h (ω,u) j).last i = I j + 1 := (J.step f ε q3).mono fun j ⟨e,he⟩ =>
      ⟨(jump_steps (S := stages x h (ω,u) j) hr q3 he).1,(jump_steps (S := stages x h (ω,u) j) hr q3 he).2.1⟩
    have e' : ∀ w, ∀ᶠ j in atTop, (late y h' ω' l' w₀ K w j).first i = I' j + 0 ∧ (late y h' ω' l' w₀ K w j).last i = I' j + 1 := fun w => (J.step' f ε' q3').mono fun j ⟨e,he⟩ =>
      ⟨(jump_steps (S := late y h' ω' l' w₀ K w j) hr' q3' he).1,(jump_steps (S := late y h' ω' l' w₀ K w j) hr' q3' he).2.1⟩
    exact ⟨⟨τ,_,(E.jump_tied K hr hr' J hj 0).congr (e.mono fun j h => h.1) fun w => (e' w).mono fun j h => h.1⟩,
      τ,_,(E.jump_tied K hr hr' J hj 1).congr (e.mono fun j h => h.2) fun w => (e' w).mono fun j h => h.2⟩
  cases r with
  | fresh A => cases hv
  | central t t' => cases hv
  | bridge A ε => exact jumping rfl
  | face A ε => exact jumping rfl
  | chunk A ε t t' => exact jumping rfl
  | sweep A t t' =>
    cases r' with
    | sweep A' t₁ t₁' =>
      obtain ⟨s,s',c1,c2,c3,c4,rfl⟩ := hS
      have hal := alive_same R (s := s') c4
      obtain ⟨p,p1,p2⟩ := id hal
      have hp : pieceAt y h' (ω',(w₀,l')) i = P1996.span (surfaceInput y ω') (φ b) (θ b s) (θ b s') := by
        rw [piece rfl, span_same R, span_reframe E.ha E.inj]
      have hm := E.clock'.sweep h' (w₀,l') i A' t₁ t₁' (φ b,θ b s,θ b s') hr' (hin _ (by simp [MosaicRequest.times])) (hin _ (by simp [MosaicRequest.times]))
        ⟨p,p1,(θ b).strictMono c3,p2⟩ hp
      have k1 := E.cut K hr hr' hb (by simp [MosaicRequest.times]) (by simp [MosaicRequest.times]) hs.1 c1 fun lo hi k e => (hm lo hi k).1 e
      have k2 := E.cut K hr hr' hb (by simp [MosaicRequest.times]) (by simp [MosaicRequest.times]) hs.2 c2 fun lo hi k e => (hm lo hi k).2 e
      obtain ⟨s₁,κ₁,T1⟩ := k1
      obtain ⟨s₂,κ₂,T2⟩ := k2
      exact ⟨⟨s₁,κ₁,T1.congr (.of_forall fun j => (sweep_steps (S := stages x h (ω,u) j) hr).1) fun w => .of_forall fun j => (sweep_steps (S := late y h' ω' l' w₀ K w j) hr').1⟩,
        s₂,κ₂,T2.congr (.of_forall fun j => (sweep_steps (S := stages x h (ω,u) j) hr).2) fun w => .of_forall fun j => (sweep_steps (S := late y h' ω' l' w₀ K w j) hr').2⟩
    | _ => exact hs.elim
  | terminal A t =>
    cases r' with
    | terminal A' t₁ =>
      obtain ⟨s,c1,c4,rfl⟩ := hS
      have hal := alive_same R (s := s) c4
      have hp : pieceAt y h' (ω',(w₀,l')) i = rest .marks (surfaceInput y ω') (φ b) (θ b s) := by
        rw [piece rfl, rest_same R c4, P1991.rest_reframe E.ha E.inj]
      have hm := E.clock'.terminal h' (w₀,l') i A' t₁ (φ b,θ b s,0) hr' (hin _ (by simp [MosaicRequest.times])) hal hp
      obtain ⟨s₁,κ₁,T1⟩ := E.cut K hr hr' hb (by simp [MosaicRequest.times]) (by simp [MosaicRequest.times]) hs c1 fun lo hi k e => hm lo hi k e
      exact ⟨⟨s₁,κ₁,T1.congr (.of_forall fun j => (terminal_steps (S := stages x h (ω,u) j) hr).1) fun w => .of_forall fun j => (terminal_steps (S := late y h' ω' l' w₀ K w j) hr').1⟩,
        s₁,κ₁,T1.congr (.of_forall fun j => (terminal_steps (S := stages x h (ω,u) j) hr).2) fun w => .of_forall fun j => (terminal_steps (S := late y h' ω' l' w₀ K w j) hr').2⟩
    | _ => exact hs.elim
end Env
end
end CriticalFK.P2110
