import CriticalFK.P1047Flat
import CriticalFK.P1047Along

/-! P1047, part 6: two banks along one line give a welded arc. -/

set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory IGBlueprint MoT
open scoped ENNReal Classical

namespace CriticalFK.P1047
open S49 ST3 P721

variable {x : S44.Duo} {v v' : S44.Node} {w : ℂ} {hw : w ∈ H}

/-- A point of the line of a node with chart `B`, read in the marked disk. -/
def lineAt (w : ℂ) (hw : w ∈ H) (B : SphereMap) (y : Anc.Weld) (θ : ℝ) : ℂ :=
  value (P612.diskChart w hw (B (y.c.run θ)))

theorem Along.at {y : Anc.Weld} {B F : SphereMap} {t : Side} {τ : ℝ → ℝ} {k : HField}
    (H0 : Along y F k t τ) {r : ℝ} (hr : 0 < r) :
    gl w hw (B ∘ F) ((t.sign * r : ℝ) : ℂ) = lineAt w hw B y (τ r) :=
  congrArg (fun q => value (P612.diskChart w hw (B q))) (H0.run r hr)

theorem weld_pair (hv : NodeData x v) (hv' : NodeData x v') {L : Loop}
    (hD : ∀ z ∈ points (winOf w v), gl w hw v.chart z ∈ inside L)
    (hD' : ∀ z ∈ points (winOf w v'), gl w hw v'.chart z ∈ outside pWin L)
    (hin : ∀ a ∈ inside L, a ∉ flat L.trace) (hout : ∀ a ∈ outside pWin L, a ∉ flat L.trace)
    {y : Anc.Weld} {B F F' : SphereMap} {t t' : Side} {τ τ' : ℝ → ℝ}
    (hF : v.chart = B ∘ F) (hF' : v'.chart = B ∘ F')
    (H0 : Along y F v.duo.1 t τ) (H1 : Along y F' v'.duo.1 t' τ')
    (hrim : ∀ r > 0, gl w hw v.chart ((t.sign * r : ℝ) : ℂ) ∈ flat L.trace)
    (hinj : InjOn (fun r : ℝ => gl w hw v.chart ((t.sign * r : ℝ) : ℂ)) (Ioi 0)) :
    WeldArc (chg 2 pWin (rootH w) x.1) L
      (lineAt w hw B y '' (τ '' Ioi 0 ∩ τ' '' Ioi 0)) := by
  set J := τ '' Ioi 0 ∩ τ' '' Ioi 0 with hJ
  have hJo : IsOpen J := H0.image_open.inter H1.image_open
  have e0 : ∀ r > 0, gl w hw v.chart ((t.sign * r : ℝ) : ℂ) = lineAt w hw B y (τ r) :=
    fun r hr => by rw [hF]; exact H0.at hr
  have e1 : ∀ r > 0, gl w hw v'.chart ((t'.sign * r : ℝ) : ℂ) = lineAt w hw B y (τ' r) :=
    fun r hr => by rw [hF']; exact H1.at hr
  have hrimJ : ∀ θ ∈ J, lineAt w hw B y θ ∈ flat L.trace := by
    rintro _ ⟨⟨r, hr, rfl⟩, -⟩
    rw [← e0 r hr]; exact hrim r hr
  have hinjJ : InjOn (lineAt w hw B y) J := by
    rintro _ ⟨⟨r, hr, rfl⟩, -⟩ _ ⟨⟨r', hr', rfl⟩, -⟩ he
    rw [← e0 r hr, ← e0 r' hr'] at he
    rw [hinj hr hr' he]
  have set_eq : ∀ {G : SphereMap} {k : HField} {a : Side} {ρ : ℝ → ℝ} (_ : Along y G k a ρ)
      (_ : J ⊆ ρ '' Ioi 0), lineAt w hw B y '' J =
        (fun r => lineAt w hw B y (ρ r)) '' {r | 0 < r ∧ ρ r ∈ J} := by
    intro G k a ρ _ hs
    ext z
    constructor
    · rintro ⟨θ, hθ, rfl⟩
      obtain ⟨r, hr, rfl⟩ := hs hθ
      exact ⟨r, ⟨hr, hθ⟩, rfl⟩
    · rintro ⟨r, hr, rfl⟩
      exact ⟨_, hr.2, rfl⟩
  have bank_seam : ∀ {G : SphereMap} {k : HField} {a : Side} {ρ : ℝ → ℝ} (_ : Along y G k a ρ)
      (_ : J ⊆ ρ '' Ioi 0) (T : Set ℂ),
      MeasurableSet {r | r ∈ {r | 0 < r ∧ ρ r ∈ J} ∧ lineAt w hw B y (ρ r) ∈ T} →
      S41.bank 2 k a {r | r ∈ {r | 0 < r ∧ ρ r ∈ J} ∧ lineAt w hw B y (ρ r) ∈ T} =
        y.seam {z | ∃ θ ∈ J, lineAt w hw B y θ ∈ T ∧ pt z = y.c.run θ} := by
    intro G k a ρ h hs T hm
    rw [h.len _ (fun r hr => hr.1.1) hm]
    congr 1
    ext z
    constructor
    · rintro ⟨r, ⟨hr, hT⟩, he⟩; exact ⟨_, hr.2, hT, he⟩
    · rintro ⟨θ, hθ, hT, he⟩
      obtain ⟨r, hr, rfl⟩ := hs hθ
      exact ⟨r, ⟨⟨hr, hθ⟩, hT⟩, he⟩
  have op : ∀ {G : SphereMap} {k : HField} {a : Side} {ρ : ℝ → ℝ} (_ : Along y G k a ρ),
      IsOpen {r | 0 < r ∧ ρ r ∈ J} := fun h => h.cont.isOpen_inter_preimage isOpen_Ioi hJo
  obtain ⟨u, hu⟩ := exists_bank (hw := hw) hv t (op H0) (fun r hr => hr.1) hD
    (fun z hz r hr he => hin _ (hD z hz) (he ▸ hrim r hr.1))
    (hinj.mono fun r hr => hr.1)
  obtain ⟨u', hu'⟩ := exists_bank (hw := hw) hv' t' (op H1) (fun r hr => hr.1) hD'
    (fun z hz r hr he => hout _ (hD' z hz) (by
      rw [he, e1 r hr.1]; exact hrimJ _ hr.2))
    (fun r hr r' hr' he => H1.mono.injOn hr.1 hr'.1 (hinjJ hr.2 hr'.2 (by
      rw [← e1 r hr.1, ← e1 r' hr'.1]; exact he)))
  have a0 : (fun r : ℝ => gl w hw v.chart ((t.sign * r : ℝ) : ℂ)) '' {r | 0 < r ∧ τ r ∈ J} =
      lineAt w hw B y '' J := by
    rw [set_eq H0 inter_subset_left]
    exact image_congr fun r hr => e0 r hr.1
  have a1 : (fun r : ℝ => gl w hw v'.chart ((t'.sign * r : ℝ) : ℂ)) '' {r | 0 < r ∧ τ' r ∈ J} =
      lineAt w hw B y '' J := by
    rw [set_eq H1 inter_subset_right]
    exact image_congr fun r hr => e1 r hr.1
  have hlen : u.length = u'.length := by
    refine Measure.ext fun T hT => ?_
    have m0 := bank_meas (hw := hw) hv t (op H0) hT
    have m1 := bank_meas (hw := hw) hv' t' (op H1) hT
    have s0 : {r | r ∈ {r | 0 < r ∧ τ r ∈ J} ∧ gl w hw v.chart ((t.sign * r : ℝ) : ℂ) ∈ T} =
        {r | r ∈ {r | 0 < r ∧ τ r ∈ J} ∧ lineAt w hw B y (τ r) ∈ T} :=
      Set.ext fun r => and_congr_right fun hr => by rw [e0 r hr.1]
    have s1 : {r | r ∈ {r | 0 < r ∧ τ' r ∈ J} ∧ gl w hw v'.chart ((t'.sign * r : ℝ) : ℂ) ∈ T} =
        {r | r ∈ {r | 0 < r ∧ τ' r ∈ J} ∧ lineAt w hw B y (τ' r) ∈ T} :=
      Set.ext fun r => and_congr_right fun hr => by rw [e1 r hr.1]
    rw [s0] at m0
    rw [s1] at m1
    rw [hu T hT, hu' T hT, s0, s1, bank_seam H0 inter_subset_left T m0,
      bank_seam H1 inter_subset_right T m1]
  refine Or.inr ⟨?_, ?_⟩
  · rintro _ ⟨θ, hθ, rfl⟩; exact hrimJ θ hθ
  · clear hu hu'
    revert u u'
    rw [a0, a1]
    exact fun u u' h => ⟨u, u', h⟩

end CriticalFK.P1047
