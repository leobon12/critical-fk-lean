import CriticalFK.P1039Row
import CriticalFK.P990Plan
import CriticalFK.P467First

/-! P1039, part 3: the recursion of the disks below one bead with their charts, and `P990.Gap1`. -/

set_option autoImplicit false
noncomputable section
open MeasureTheory Set Filter Topology IGBlueprint MoT
open scoped Classical
namespace CriticalFK.P1039
open S44 P467
open P990 (K Chart DiskCode DiskFamily chartMap chartMap_coe chartMap_cont chartMap_maps Matches Models)

/-- One step: the piece `k` on the side `a` of the line in a bead of level `m` of the side `s`, the charts composed. -/
def adv (s a : Side) (m k : ℕ) (p : DiskCode) : Option DiskCode :=
  (rowC a s.opp (p.2, nodeLine s m p.2.2) k).map fun q => (p.1.comp q.2.1, q.2.2)

theorem measurable_adv (s a : Side) (m k : ℕ) : Measurable (adv s a m k) := by
  have h0 : Measurable fun p : DiskCode => rowC a s.opp (p.2, nodeLine s m p.2.2) k :=
    (measurable_pi_apply k).comp ((measurable_rowC a s.opp).comp (measurable_snd.prodMk ((measurable_node s m).comp measurable_snd.snd)))
  have h := meas_elim (c := fun _ => (none : Option DiskCode)) (f := fun r : (ℝ × DiskCode) × DiskCode => some (r.2.1.comp r.1.2.1, r.1.2.2)) h0
    measurable_const (measurable_some.comp ((measurable_comp.comp (measurable_snd.fst.prodMk measurable_fst.snd.fst)).prodMk measurable_fst.snd.snd))
  refine (congrArg Measurable (funext fun p => ?_)).mp h
  show _ = (rowC a s.opp (p.2, nodeLine s m p.2.2) k).map _
  cases rowC a s.opp (p.2, nodeLine s m p.2.2) k <;> rfl

/-- The beads below a bead of level `n`. -/
def bdC (s : Side) (n : ℕ) : List ℕ → Duo → Option DiskCode
  | [], y => some (ContinuousMap.id K, y)
  | k :: τ, y => (bdC s n τ y).bind (adv s s.opp (τ.length + n) k)

/-- The disks below a bead of level `n`. -/
def dC (s : Side) (n : ℕ) (y : Duo) : DiskFamily := fun τ => (bdC s n τ y).bind (adv s s (τ.length + n) 0)

theorem measurable_bdC (s : Side) (n : ℕ) : ∀ τ, Measurable (bdC s n τ)
  | [] => measurable_some.comp (measurable_const.prodMk measurable_id)
  | k :: τ => measurable_bind (measurable_bdC s n τ) (measurable_adv s s.opp (τ.length + n) k)

theorem measurable_dC (s : Side) (n : ℕ) : Measurable (dC s n) :=
  measurable_pi_iff.2 fun τ => measurable_bind (measurable_bdC s n τ) (measurable_adv s s (τ.length + n) 0)

/-- **One step keeps the agreement.** -/
theorem step {f : SphereMap} {s : Side} {m : ℕ} {v : Node} {F : Chart} (h : NodeOK s m v.duo)
    (he : EqOn v.chart (f ∘ chartMap F) K) (hi : InjOn (chartMap F) K) (a : Side) (k : ℕ) :
    Matches f (v.piece a s.opp (nodeLine s m v.duo.2) k) (adv s a m k (F, v.duo)) := by
  have e := congrFun (cutList_rowC (x := v.duo) h.gc (h.side a)) k
  have hL := (cutList_row (x := v.duo) h.gc (h.side a)).1
  unfold adv
  show Matches f _ ((rowC a s.opp (v.duo, nodeLine s m v.duo.2) k).map _)
  rw [← e]
  unfold Node.piece chd
  cases hk : (cutList a s.opp v.duo (nodeLine s m v.duo.2)).out k with
  | none => simp only [hk, Option.map_none]; exact trivial
  | some p =>
    have hp := (hL.entry hk).2.1
    have ok := piece_ok hp
    have hF := chartMap_ch ok
    simp only [hk, Option.map_some]
    refine ⟨rfl, fun z hz => ?_, fun z hz w hw hzw => ?_⟩
    · show v.chart (_) = f (chartMap (F.comp _) z)
      rw [chartMap_comp F _ hz, he (ok.2 hz)]
      show _ = f (chartMap F (chartMap (ch _) z))
      rw [hF hz]; rfl
    · rw [chartMap_comp F _ hz, chartMap_comp F _ hw] at hzw
      have h1 := hi (chartMap_maps _ hz) (chartMap_maps _ hw) hzw
      rw [hF hz, hF hw] at h1
      exact P432.piece_inj (good_Gc h.gc) hp hz hw h1

theorem bd_match {x : Duo} (ok : ∀ s σ v, mb s σ x = some v → NodeOK s σ.length v.2) {s : Side} {σ : List ℕ} {v : Node} (hσ : σ ≠ [])
    (hv : bead s x σ = some v) : ∀ τ, Matches v.chart (bead s x (τ ++ σ)) (bdC s σ.length τ v.duo)
  | [] => by
    show Matches v.chart (bead s x σ) (some (ContinuousMap.id K, v.duo))
    rw [hv]
    exact ⟨rfl, fun z hz => by show _ = v.chart (chartMap _ z); rw [chartMap_id hz]; rfl, (injOn_id K).congr chartMap_id.symm⟩
  | k :: τ => by
    have ih := bd_match ok hσ hv τ
    show Matches v.chart ((bead s x (τ ++ σ)).bind _) ((bdC s σ.length τ v.duo).bind _)
    cases hb : bead s x (τ ++ σ) with
    | none =>
      rw [hb] at ih
      cases hd : bdC s σ.length τ v.duo with
      | none => exact trivial
      | some q => rw [hd] at ih; exact ih.elim
    | some w =>
      rw [hb] at ih
      obtain ⟨F, hF, h1, h2⟩ := ih.backward rfl
      have hw : NodeOK s (τ ++ σ).length w.duo := ok s _ (nd w) (by rw [← bead_mb ok s, hb]; rfl)
      have hne : τ ++ σ ≠ [] := fun h => hσ (List.append_eq_nil_iff.1 h).2
      rw [hF, ← List.length_append]
      show Matches v.chart (w.piece (if τ ++ σ = [] then s else s.opp) s.opp (nodeLine s (τ ++ σ).length w.duo.2) k) _
      rw [ite_eq_right hne]
      exact step hw h1 h2 s.opp k

theorem models_dC (c2 : S41.C2) : Models dC := by
  filter_upwards [tree_ok c1_holds c2] with x ok s σ v hσ hv τ
  have ih := bd_match ok hσ hv τ
  have hne : τ ++ σ ≠ [] := fun h => hσ (List.append_eq_nil_iff.1 h).2
  unfold cell dC
  rw [ite_eq_right hne]
  cases hb : bead s x (τ ++ σ) with
  | none =>
    rw [hb] at ih
    cases hd : bdC s σ.length τ v.duo with
    | none => exact trivial
    | some q => rw [hd] at ih; exact ih.elim
  | some w =>
    rw [hb] at ih
    obtain ⟨F, hF, h1, h2⟩ := ih.backward rfl
    have hw : NodeOK s (τ ++ σ).length w.duo := ok s _ (nd w) (by rw [← bead_mb ok s, hb]; rfl)
    have hn : (τ ++ σ).length ≠ 0 := fun e => hne (List.length_eq_zero_iff.1 e)
    have h0 : (w.piece s s.opp (nodeLine s (τ ++ σ).length w.duo.2) 0).isSome := (hw.isSome s 0).2 ((hw.one hn 0).2 rfl)
    have H : ∃ k, (w.piece s s.opp (nodeLine s (τ ++ σ).length w.duo.2) k).isSome := ⟨0, h0⟩
    rw [hF, ← List.length_append]
    show Matches v.chart (if H : ∃ k, (w.piece s s.opp (nodeLine s (τ ++ σ).length w.duo.2) k).isSome then
      w.piece s s.opp (nodeLine s (τ ++ σ).length w.duo.2) (Nat.find H) else none) _
    rw [dite_eq_left H, (Nat.find_eq_zero H).2 h0]
    exact step hw h1 h2 s 0

end CriticalFK.P1039

/-- **Measurable charts of descendant disks.** -/
theorem CriticalFK.P1039.Gap1_of : CriticalFK.P990.Gap1 := fun c2 =>
  ⟨CriticalFK.P1039.dC, CriticalFK.P1039.measurable_dC, CriticalFK.P1039.models_dC c2⟩
