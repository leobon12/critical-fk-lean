import CriticalFK.P2000Twin
import CriticalFK.P1315Value

/-! P2000: matching disks with matching pieces and members have the same answers. -/
noncomputable section
open Set Topology MeasureTheory
open scoped Classical ENNReal
namespace CriticalFK.P2000
open I01 P1948 ST1

variable {k l : ℕ}

/-- Two callers whose disks, pieces and members match. -/
structure Cast (x : FiniteSample k) (y : FiniteSample l) (tw : Bool) (c : FanCaller (representative x.1.1))
    (d : FanCaller (representative y.1.1)) where
  T : Twin x y tw c.disk d.disk
  blue : d.disk.blue = (tw ^^ c.disk.blue)
  cell : ∀ w, pieceCell x c w ⊆ c.disk.cell
  img : ∀ w, T.φ '' pieceCell x c w = pieceCell y d w
  mem : ∀ w n, Member x c w n ↔ Member y d w n

variable {x : FiniteSample k} {y : FiniteSample l} {tw : Bool} {c : FanCaller (representative x.1.1)} {d : FanCaller (representative y.1.1)}

namespace Cast

def symm (H : Cast x y tw c d) : Cast y x tw d c where
  T := H.T.symm
  blue := by rw [H.blue]; cases tw <;> simp
  cell w := by rw [← H.img w]; exact H.T.cell_image (H.cell w)
  img w := by rw [← H.img w]; exact H.T.back_image (H.cell w)
  mem w n := (H.mem w n).symm

variable (H : Cast x y tw c d)
include H

theorem fits (C : Code) {p} (hp : p ∈ c.disk.cell) (q : ST1.Sphere) : Fits y d C (H.T.φ p) q ↔ Fits x c C p q := by
  refine forall₂_congr fun w _ => ?_
  rw [← H.img w.1,H.T.star_iff (H.cell w.1) hp]

theorem covers {C : Code} (h : Covers x c C) : Covers y d C := by
  intro t ht
  obtain ⟨w,hw,a,⟨p,rfl⟩,ha⟩ := h _ (H.T.flag' t ht).1
  refine ⟨w,hw,H.T.φ (flagInclusion _ (H.T.R t) p),?_,?_⟩
  · rw [H.T.map _ (H.T.flag' t ht).1,(H.T.flag' t ht).2]; exact mem_range_self _
  · rw [← H.img w.1]; exact H.T.to_touch ha

theorem shows' {C : Code} {q r : ℕ} {p : ℝ → _} (h : Shows x c C q r p) : Shows y d C q r fun s => H.T.φ (p s) := by
  obtain ⟨h1,z,h2,h3⟩ := h
  exact ⟨fun s hs => H.T.to_room (h1 s hs),z,fun s hs => (H.fits C (H.T.sub (h1 s hs).1) _).2 (h2 s hs),h3⟩

theorem endAt {C : Code} {A : Set _} {a} (h : EndAt x c C A a) : EndAt y d C A (H.T.φ a) := by
  obtain ⟨h1,z,hz,h2⟩ := h
  exact ⟨H.T.to_inner h1,z,hz,(H.fits C (H.T.sub h1) _).2 h2⟩

theorem separates {C : Code} {p : ℝ → _} {m : ℕ} {A B : Set _} (hp : p '' Icc 0 1 ⊆ c.disk.cell) (h : Separates x c C p m A B) :
    Separates y d C (fun s => H.T.φ (p s)) m A B := by
  have e : (fun s => H.T.φ (p s)) '' Icc 0 1 = H.T.φ '' (p '' Icc 0 1) := (image_image _ _ _).symm
  unfold Separates
  rw [e]
  refine ⟨congrArg H.T.φ h.1,?_⟩
  rcases h.2 with ⟨a,b,h1,h2,h3,h4⟩ | ⟨a,h1,h2,h3⟩ | ⟨a,h1,h2,h3⟩
  · have ha := H.T.sub h1.1
    have hb := H.T.sub h2.1
    refine .inl ⟨_,_,H.endAt h1,H.endAt h2,?_,?_⟩
    · rwa [H.T.joined_iff hp ha hb]
    · rwa [H.T.toRim_iff hp ha,H.T.toRim_iff hp hb]
  · exact .inr (.inl ⟨_,H.endAt h1,h2,by rwa [H.T.toRim_iff hp (H.T.sub h1.1)]⟩)
  · exact .inr (.inr ⟨_,H.endAt h1,h2,by rwa [H.T.toRim_iff hp (H.T.sub h1.1)]⟩)

theorem walk_le (C : Code) (q r : ℕ) (u : Bool) (T : ℝ) : walkCost y d C q r (tw ^^ u) T ≤ walkCost x c C q r u T := by
  refine le_iInf₂ fun w hw => ?_
  obtain ⟨h1,h2,h3⟩ := hw
  have e : (H.T.walk w).path y (tw ^^ u) = fun s => H.T.φ (w.path x u s) := funext (H.T.walk_path h1)
  have hw : (H.T.walk w).Good y d.disk (tw ^^ u) ∧ Shows y d C q r ((H.T.walk w).path y (tw ^^ u)) ∧
      ∀ m A, (tests q r).loops[m]? = some A → Separates y d C ((H.T.walk w).path y (tw ^^ u)) m A.1 A.2 := by
    refine ⟨H.T.walk_good h1,?_,?_⟩
    · rw [e]; exact H.shows' h2
    · intro m A hA
      rw [e]
      refine H.separates ?_ (h3 m A hA)
      rintro _ ⟨s,hs,rfl⟩; exact H.T.sub (h2.1 s hs).1
  refine (iInf₂_le (H.T.walk w) hw).trans ?_
  change ENNReal.ofReal (((w.2.map H.T.Q).length : ℝ) / T) ≤ _
  rw [List.length_map]

theorem walk_eq (C : Code) (q r : ℕ) (u : Bool) (T : ℝ) : walkCost y d C q r (tw ^^ u) T = walkCost x c C q r u T := by
  refine le_antisymm (H.walk_le C q r u T) ?_
  have := H.symm.walk_le C q r (tw ^^ u) T
  rwa [← Bool.xor_assoc,Bool.xor_self,Bool.false_xor] at this

/-! ### The extremal length -/

omit H in
/-- The open disk is the complement of the closed flags outside. -/
theorem room_eq (x : FiniteSample k) (D : EmbeddedDisk (representative x.1.1)) : inner x D \ rim x D = (P2004.outer x D)ᶜ := by
  ext p; constructor
  · exact fun h h1 => h.2 (P2004.rim_of x D h.1 h1)
  · intro h
    refine ⟨(P2004.inner_or x D p).resolve_right h,?_⟩
    rintro ⟨t,-,i,hi,q,hq,rfl⟩
    exact h (mem_biUnion hi ⟨q,P368.side (representative x.1.1).1.val i t q hq⟩)

/-- The match read in a map of the same orientation: the reflection of a conformal picture is conformal. -/
theorem picture (u' : FlagSphere (representative y.1.1).1.val ≃ₜ ST1.Sphere) (hu' : IsConformalUniformization (representative y.1.1).1.val u') :
    ∃ (N : Decorated (ST4.size l)) (τ : ST1.Flag (ST4.size k) → ST1.Flag (ST4.size l)) (v : FlagSphere N.1.val ≃ₜ ST1.Sphere),
      IsConformalUniformization N.1.val v ∧ ∀ t ∈ c.disk.flags, ∀ p, v (flagInclusion N.1.val (τ t) p) = u' (H.T.φ (flagInclusion _ t p)) := by
  cases tw with
  | false => exact ⟨representative y.1.1,H.T.Q,u',hu',fun t ht p => by rw [H.T.map t ht]; rfl⟩
  | true =>
    obtain ⟨m⟩ := P1817.mirror_dual (representative y.1.1)
    refine ⟨_,fun t => m.Q (H.T.Q t),m.back.conf.trans u',m.back.uniformization hu',fun t ht p => ?_⟩
    change u' (m.back.conf _) = _
    rw [m.back.conf_apply,H.T.map t ht]
    change u' (flagInclusion _ (m.Q.symm (m.Q (H.T.Q t))) _) = _
    rw [Equiv.symm_apply_apply]; rfl

theorem curve_eq (C : Code) (q r : ℕ) (T : ℝ) : curveCost y d C q r T = curveCost x c C q r T := by
  unfold curveCost
  by_cases hT : 0 < T
  swap
  · have h0 : ∀ ρ : ST1.Sphere → ℝ≥0∞, ¬ S15.AdmissibleDensity (ENNReal.ofReal T • S15.roundArea) ρ := by
      rintro ρ ⟨-,h,-⟩
      rw [ENNReal.ofReal_of_nonpos (not_lt.1 hT),zero_smul] at h
      simp [S15.energy] at h
    rw [P30.extremalLength_eq_zero_of_no_density _ fun ⟨ρ,h⟩ => h0 ρ h,P30.extremalLength_eq_zero_of_no_density _ fun ⟨ρ,h⟩ => h0 ρ h]
  rw [P543.extremalLength_smul (ENNReal.ofReal_pos.2 hT).ne' ENNReal.ofReal_ne_top,P543.extremalLength_smul (ENNReal.ofReal_pos.2 hT).ne' ENNReal.ofReal_ne_top]
  congr 1
  obtain ⟨⟨u,hu0⟩,hu⟩ := (P418.uniformization_spec (representative x.1.1).1 x.1.2).1
  obtain ⟨⟨u',hu0'⟩,hu'⟩ := (P418.uniformization_spec (representative y.1.1).1 y.1.2).1
  have hu : IsConformalUniformization _ u := ⟨⟨u,rfl⟩,by rw [hu0]; exact hu⟩
  have hu' : IsConformalUniformization _ u' := ⟨⟨u',rfl⟩,by rw [hu0']; exact hu'⟩
  rw [← hu0,← hu0']
  obtain ⟨N,τ,v,hv,hτ⟩ := H.picture u' hu'
  let σ : c.disk.flags → ST1.Flag (ST4.size k) := Subtype.val
  let σ' : c.disk.flags → ST1.Flag (ST4.size l) := fun t => τ t.1
  have hk : P1315.Keeps (representative x.1.1).1.val N.1.val σ σ' := fun t t' p h => v.injective (by
    rw [hτ _ t.2,hτ _ t'.2]; exact congrArg (fun a => u' (H.T.φ a)) h)
  have hk' : P1315.Keeps N.1.val (representative x.1.1).1.val σ' σ := fun t t' p h => by
    have h1 := congrArg v h
    rw [hτ _ t.2,hτ _ t'.2] at h1
    exact H.T.inj (H.T.sub (mem_inner t.2 p)) (H.T.sub (mem_inner t'.2 p)) (u'.injective h1)
  set O := inner x c.disk \ rim x c.disk with hO
  have hOo : IsOpen O := by rw [hO,room_eq]; exact (P2004.outer_closed x c.disk).isOpen_compl
  have hmove : ∀ a ∈ O, v (P1315.move N.1.val σ σ' a) = u' (H.T.φ a) := by
    intro a ha
    obtain ⟨t,ht,p,rfl⟩ := mem_iUnion₂.1 ha.1
    rw [P1315.move_apply hk ⟨t,ht⟩ p]; exact hτ t ht p
  obtain ⟨g,hg⟩ := P1315.move_chart hk hk' u hu v hv hOo fun t ⟨a,⟨p,hp⟩,ha⟩ => by
    by_contra h
    rw [hO,room_eq] at ha
    exact ha (mem_biUnion (show t ∈ c.disk.flagsᶜ from fun h1 => h ⟨⟨t,h1⟩,rfl⟩) ⟨p,hp⟩)
  refine g.extremalLength_eq P30.exists_density_round P30.exists_density_round ?_ ?_
  · rintro γ ⟨p,hp,hγ⟩
    have hin : ∀ s, u.symm (γ s) = p s := fun s => by
      rw [← P1315.curveRead_of_mem γ s.2,← hγ s s.2]; exact u.symm_apply_apply _
    have hc : Continuous fun s => u' (H.T.φ (u.symm (γ s))) := u'.continuous.comp
      (H.T.cont.comp_continuous (u.symm.continuous.comp γ.continuous) fun s => by
        rw [hin]; exact (hp.1 s s.2).1)
    refine ⟨⟨_,hc⟩,⟨fun s => H.T.φ (p s),H.shows' hp,fun s hs => ?_⟩,fun s _ _ => ?_⟩
    · rw [P1315.curveRead_of_mem _ hs]
      change _ = u' (H.T.φ (u.symm (γ ⟨s,hs⟩)))
      rw [hin]
    · have h1 : u.symm (γ s) ∈ O := by rw [hin]; exact hp.1 s s.2
      exact ⟨h1,((hg _ h1).trans (hmove _ h1)).symm⟩
  · rintro η ⟨p,hp,hη⟩
    have hin : ∀ s, u'.symm (η s) = p s := fun s => by
      rw [← P1315.curveRead_of_mem η s.2,← hη s s.2]; exact u'.symm_apply_apply _
    have hc : Continuous fun s => u (H.T.ψ (u'.symm (η s))) := u.continuous.comp
      (H.T.symm.cont.comp_continuous (u'.symm.continuous.comp η.continuous) fun s => by
        rw [hin]; exact (hp.1 s s.2).1)
    refine ⟨⟨_,hc⟩,⟨fun s => H.T.ψ (p s),H.symm.shows' hp,fun s hs => ?_⟩,fun s _ _ => ?_⟩
    · rw [P1315.curveRead_of_mem _ hs]
      change _ = u (H.T.ψ (u'.symm (η ⟨s,hs⟩)))
      rw [hin]
    · have e : u.symm (u (H.T.ψ (u'.symm (η s)))) = H.T.ψ (p s) := by rw [u.symm_apply_apply,hin]
      have h1 : u.symm (u (H.T.ψ (u'.symm (η s)))) ∈ O := by rw [e]; exact H.T.symm.to_room (hp.1 s s.2)
      refine ⟨h1,?_⟩
      change η s = g.g (u (H.T.ψ (u'.symm (η s))))
      rw [hg _ h1,hmove _ h1,e,(H.T.back' _ (H.T.sub' (hp.1 s s.2).1)).2,← hin,u'.apply_symm_apply]

/-- **Matching callers have the same reading.** -/
theorem reading_eq (T : (ℕ → ℝ) × (ℕ → ℝ)) : reading y d T = reading x c T := by
  have key : ∀ q, answer y d T q = answer x c T q := by
    rintro (⟨w,n⟩ | C | ⟨⟨C,q,r⟩,u,n,_ | _⟩)
    · simp only [answer,H.mem w n]
    · have : Covers y d C ↔ Covers x c C := ⟨H.symm.covers,H.covers⟩
      simp only [answer,this]
    · change walkCost y d C q r _ _ = walkCost x c C q r _ _
      rw [← H.walk_eq,H.blue]
      congr 1
      cases tw <;> cases u <;> cases c.disk.blue <;> rfl
    · exact H.curve_eq C q r _
  funext n
  unfold reading
  rw [show answer y d T = answer x c T from funext key]

end Cast
end CriticalFK.P2000
