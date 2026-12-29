import CriticalFK.P2004Rim
import CriticalFK.P2004Walk
import CriticalFK.P665

/-! P2004: `P1948.Gap6`. A drawing which fits a covering code is nearer to the true drawing than the slack of the buffer; so what the disk accepts
at buffer r is accepted in the whole map at a buffer with twice the slack. -/
noncomputable section
open Set MeasureTheory Filter Topology IGBlueprint
open scoped ENNReal NNReal Classical
namespace CriticalFK.P2004
open I01 P1948

section Finite
variable {k : ℕ} {x : FiniteSample k}

/-- Separation of two points of the map is separation of their places. -/
theorem encloses_of {f : ST1.Sphere ≃ₜ ST1.Sphere} {p : ℝ → ST1.FlagSphere (ST1.representative x.1.1).1.val} {B B' : Set ST1.Sphere}
    (h01 : p 0 = p 1) {a b : ST1.FlagSphere (ST1.representative x.1.1).1.val} (ha : draws x f a ∈ B) (hb : draws x f b ∈ B')
    (h : ∀ c : C(unitInterval,ST1.FlagSphere (ST1.representative x.1.1).1.val), c 0 = a → c 1 = b → ∃ s, c s ∈ p '' Icc 0 1) :
    S12.Encloses (fun s => draws x f (p s)) B B' := by
  obtain ⟨u,hu⟩ := P502.uniformization_homeomorph (ST1.representative x.1.1).1 x.1.2
  have hd z : draws x f z = f (u z) := congrArg f (hu z)
  refine ⟨congrArg (draws x f) h01,_,ha,_,hb,fun c h0 h1 => ?_⟩
  obtain ⟨s,t,ht,hs⟩ := h ⟨fun s => u.symm (f.symm (c s)),by fun_prop⟩ (by simp [h0, hd]) (by simp [h1, hd])
  refine ⟨s,t,ht,?_⟩
  change draws x f (p t) = c s
  rw [hd, hs]
  simp

/-- A point near A outside of the disk is the place of a point outside. -/
theorem beyond_point {d : FanCaller (ST1.representative x.1.1)} {f : ST1.Sphere ≃ₜ ST1.Sphere} {A : Set ST1.Sphere} {δ : ℝ}
    (h : Beyond x d (draws x f) A δ) : ∃ b ∉ inner x d.disk, ∃ y ∈ A, dist (draws x f b) y < δ := by
  obtain ⟨u,hu⟩ := P502.uniformization_homeomorph (ST1.representative x.1.1).1 x.1.2
  obtain ⟨y,hy,y',hy',h⟩ := h
  have e : draws x f (u.symm (f.symm y)) = y := by simp [draws, hu]
  exact ⟨u.symm (f.symm y),fun hi => hy ⟨_,hi,e⟩,y',hy',by rwa [e]⟩

/-- **A loop clause of the disk gives the loop clause of the map.** -/
theorem encloses {d : FanCaller (ST1.representative x.1.1)} {f : ST1.Sphere ≃ₜ ST1.Sphere} {C : Code} {r m : ℕ}
    (hP : Placed x d C (draws x f)) (hC : Covers x d C) (hS : Sound C r) {A A' B B' : Set ST1.Sphere}
    (hB : ∀ y ∈ A, ∀ z, dist z y < P705.slack r → z ∈ B) (hB' : ∀ y ∈ A', ∀ z, dist z y < P705.slack r → z ∈ B')
    (h1 : 2*m ∈ C.2 → Beyond x d (draws x f) A (P705.slack r)) (h2 : 2*m+1 ∈ C.2 → Beyond x d (draws x f) A' (P705.slack r))
    {p : ℝ → ST1.FlagSphere (ST1.representative x.1.1).1.val} (h : Separates x d C p m A A') :
    S12.Encloses (fun s => draws x f (p s)) B B' := by
  obtain ⟨h01,h⟩ := h
  rcases h with ⟨a,b,⟨ha,y,hy,hya⟩,⟨hb,y',hy',hyb⟩,h3,h4⟩ | ⟨a,⟨ha,y,hy,hya⟩,hm,h3⟩ | ⟨b,⟨hb,y,hy,hyb⟩,hm,h3⟩
  · refine encloses_of h01 (hB y hy _ (near x hP hC hS ha hya)) (hB' y' hy' _ (near x hP hC hS hb hyb)) fun c c0 c1 => ?_
    by_contra hn
    push Not at hn
    subst c0 c1
    exact (split x d.disk c ha hb hn).elim h3 h4
  · obtain ⟨b,hb,y',hy',hyb⟩ := beyond_point (h2 hm)
    refine encloses_of h01 (hB y hy _ (near x hP hC hS ha hya)) (hB' y' hy' _ hyb) fun c c0 c1 => ?_
    by_contra hn
    push Not at hn
    subst c0 c1
    exact h3 (toRim_of x d.disk c ha hb hn)
  · obtain ⟨a,ha,y',hy',hya⟩ := beyond_point (h1 hm)
    refine encloses_of h01 (hB y' hy' _ hya) (hB' y hy _ (near x hP hC hS hb hyb)) fun c c0 c1 => ?_
    by_contra hn
    push Not at hn
    subst c0 c1
    let c' : C(unitInterval,ST1.FlagSphere (ST1.representative x.1.1).1.val) := ⟨fun s => c (unitInterval.symm s),by fun_prop⟩
    have e : c' 0 = c 1 := by simp [c']
    have h4 := toRim_of x d.disk c' (e ▸ hb) (s₀ := 1) (by simpa [c'] using ha) fun s => hn _
    exact h3 (e ▸ h4)

end Finite

/-- **`P1948.Gap6`.** -/
theorem Gap6_of : CriticalFK.P1948.Gap6 := by
  intro X a d f C q r r' T e _ hP hC hS hr hB
  have acc : ∀ p, Shows X.2.1 d C q r p → (tests q r').Accepts fun s => draws X.2.1 f (p s) := by
    rintro p ⟨h1,y,h2,h3⟩
    exact accepts_near hr (fun s hs => near X.2.1 hP hC hS (h1 s hs).1 (h2 s hs)) h3
  cases e
  · change (⨅ w : {w : WalkCode | w.Valid X.2.1 ∧ (tests q r').Reads fun t => f (walkPoint X.2.1 w t)},
      ENNReal.ofReal ((w.val.steps.length : ℝ) / T)) ≤ walkCost X.2.1 d C q r true T
    refine le_iInf₂ fun w hw => ?_
    obtain ⟨hg,hs,hl⟩ := hw
    have hpath : (fun t => f (walkPoint X.2.1 (codeOf w) t)) = fun s => draws X.2.1 f (w.path X.2.1 true s) := by
      funext s
      rw [P502.walkPoint_eq, code_path hg]
      rfl
    refine iInf_le_of_le ⟨codeOf w,code_valid hg,?_⟩ (by simp only [code_length]; exact le_rfl)
    rw [hpath]
    refine ⟨acc _ hs,fun B hBm => ?_⟩
    obtain ⟨m,A,hA,k1,k2⟩ := loops_near hr hBm
    exact encloses hP hC hS k1 k2 (hB m A hA).1 (hB m A hA).2 (hl m A hA)
  · refine P665.extremalLength_anti _ ?_
    rintro γ ⟨p,hs,hp⟩
    obtain ⟨v,h1,h2,h3,h4⟩ := acc p hs
    have key : ∀ s ∈ Icc (0:ℝ) 1, S12.curveRead ((⟨f,f.continuous⟩ : C(ST1.Sphere,ST1.Sphere)).comp γ) s = draws X.2.1 f (p s) := by
      intro s hsI
      have h5 := congrArg f (hp s hsI)
      refine Eq.trans ?_ h5.symm
      simp only [S12.curveRead, dite_eq_left hsI]
      rfl
    refine ⟨v,h1,fun i => ⟨(h2 i).1,?_⟩,?_,fun t ht => ⟨(h4 t ht).1,?_⟩⟩
    · exact (key _ (h2 i).1).symm ▸ (h2 i).2
    · rintro _ ⟨s,hsI,rfl⟩
      exact (key s hsI).symm ▸ h3 (mem_image_of_mem _ hsI)
    · rintro _ ⟨s,hsI,rfl⟩
      rw [key s ⟨(h2 _).1.1.trans hsI.1,hsI.2.trans (h2 _).1.2⟩]
      exact (h4 t ht).2 (mem_image_of_mem _ hsI)

end CriticalFK.P2004
#print axioms CriticalFK.P2004.Gap6_of
