import CriticalFK.P607MatchBase
import CriticalFK.P607RawLines

/-! The canonical alternating beads have the same domains as the raw tree. -/
set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint MoT
open scoped ENNReal Classical
namespace CriticalFK.P607
open S44 P468 P467 P25 MoT.S13C0 MoT.S16RB

theorem raw_root_match {x : Duo} {ω : Om} (ht : TreeOK x) (hr : RawLines x ω)
    {i : P25.Ix} (hi : ω ∈ cuttingTree.ex [i]) :
    ∃ σ v, ∃ a : ℝ, σ ≠ [] ∧ false = decide (Even σ.length) ∧
      bead i.1 x σ = some v ∧ 0 < a ∧
      ∀ z ∈ H, v.chart (pt z) = cuttingTree.ch [i] ω (pt (a*z)) := by
  have hc : ω [] ∈ oks (-1) (-1) i := by
    simpa [cuttingTree,PrefixState.split,cutState,std,P25.wl,wr] using hi.2
  obtain ⟨p,hp,hF⟩ := pocket_piece hc
  let v : Node := ⟨0,x,id⟩
  have hv : bead i.1 x [] = some v := rfl
  have hl : nodeLine i.1 0 v.duo.2 = (ω []).map (mul (1 : ℂ)⁻¹) := by
    rw [P467.node_zero,hr.1]
    simp only [inv_one, show mul 1 = id from funext mul_one', Lib.N33_1Fin.map_id_curve]
  obtain ⟨k,w,a,hw,ha,he⟩ := matching_step ht hv hp (a := 1) zero_lt_one
    (f := id) (by intro z _; simp [v]) hl
  refine ⟨[k],w,a,by simp,by simp,?_,ha,?_⟩
  · simpa [bead,hv] using hw
  · intro z hz
    have hkid : (cuttingTree.S []).kid i (ω []) = kd (-1) (-1) i (ω []) := by
      simp [cuttingTree,PrefixState.split,cutState,std,P25.wl,wr]
    simpa only [Tr.ch,hkid,hF,Function.id_comp] using he z hz

theorem raw_bead_match {x : Duo} {ω : Om} (ht : TreeOK x) (hr : RawLines x ω)
    (ν : Nd) (s : Side) (e : Bool) (hs : cutState ν = .bead s e)
    (hν : ω ∈ cuttingTree.ex ν) :
    ∃ σ v, ∃ a : ℝ, σ ≠ [] ∧ e = decide (Even σ.length) ∧ bead s x σ = some v ∧
      0 < a ∧ ∀ z ∈ H, v.chart (pt z) = cuttingTree.ch ν ω (pt (a*z)) := by
  induction ν generalizing s e with
  | nil => cases hs
  | cons i ν ih =>
    cases hc : cutState ν with
    | root =>
      have he := cutState_root hc
      subst ν
      change PrefixState.bead i.1 false = .bead s e at hs
      cases hs
      exact raw_root_match ht hr hν
    | standard t =>
      simp only [cutState,hc,PrefixState.next] at hs
      cases hs
    | bead t b =>
      have hne : i.1 ≠ t := by
        intro he
        simp [cutState,hc,PrefixState.next,he] at hs
      have hst : t = s ∧ (!b) = e := by
        exact PrefixState.bead.inj (by
          simpa only [cutState,hc,PrefixState.next,ite_true,ite_eq_right hne] using hs)
      rcases hst with ⟨rfl,rfl⟩
      have hi : i.1 = t.opp := by
        cases t <;> cases he : i.1 <;> simp_all [Side.opp]
      obtain ⟨σ,v,a,hn,hb,hv,ha,he⟩ := ih t b hc hν.1
      have hl := normalized_line hn hv (bead_ok ht hv).g0 ha he
        (by rw [← hb]; exact hr.2 ν t b hc hν.1)
      have hsplit : cuttingTree.S ν = beadSplit t b := by
        simp [cuttingTree,hc,PrefixState.split]
      have hoks : ω ν ∈ oks (wl (beadValues t b) (t.sign*lm4) (beadOrientation b))
          (wr (beadValues t b) (t.sign*lm4) (beadOrientation b)) i := by
        simpa only [hsplit,beadSplit,std] using hν.2
      obtain ⟨p,hp,hF⟩ := pocket_piece hoks
      rw [hi] at hp
      obtain ⟨k,w,a',hw,ha',he'⟩ := matching_step ht hv hp ha he hl
      refine ⟨k::σ,w,a',by simp,?_,?_,ha',?_⟩
      · rw [hb]
        simp only [List.length_cons, Nat.even_add_one, decide_not, Bool.not_eq_true]
      · simpa only [bead,hv,Option.bind_some,ite_eq_right hn] using hw
      · intro z hz
        simpa only [Tr.ch,hsplit,beadSplit,std,hF] using he' z hz

end CriticalFK.P607
#print axioms CriticalFK.P607.raw_bead_match
