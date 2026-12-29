import CriticalFK.P1662Chain
import CriticalFK.P959
import CriticalFK.P480Core
import CriticalFK.P480Halt
import CriticalFK.P651

/-! P1662: word and one piece of a route with fixed ends, on a critical disk. -/
noncomputable section
open Set MeasureTheory
open scoped Classical ENNReal
namespace CriticalFK.P1662
open I01 S03 S08 S48 P490 P656 P659 F14 P959 P480

/-- The word determines the pieces. -/
theorem frun_pieces {w : List Step} : ∀ {E : Filling} {b : SideLengths} {l l' : List Filling},
    FRun E b w l → FRun E b w l' → l = l' := by
  induction w with
  | nil => intro E b l l' h h'; cases h; cases h'; rfl
  | cons a w ih =>
    intro E b l l' h h'
    cases h with
    | step _ _ c _ _ l C F hD hc hA hr =>
      cases h' with
      | step _ _ c' _ _ l' C' F' hD' hc' hA' hr' =>
        have hf : Fits (match a with | .bridge s _ => s | .face s _ => s) a := by
          cases a with
          | bridge => trivial
          | face => rfl
        obtain ⟨-,rfl,rfl⟩ := hA.unique hD hA' hf hf (by simp [hc]) (by simp [hc'])
        obtain rfl := Option.some.inj (hc.symm.trans hc')
        rw [ih hr hr']

def pieceOf (E : Filling) (b : SideLengths) (w : List Step) (i : ℕ) : Filling :=
  if h : ∃ l, FRun E b w l then seqOf h.choose i else ptF

theorem pieceOf_eq {E b w l} (h : FRun E b w l) (i : ℕ) : pieceOf E b w i = seqOf l i := by
  have hx : ∃ l, FRun E b w l := ⟨l,h⟩
  rw [pieceOf,dite_eq_left hx,frun_pieces hx.choose_spec h]

/-- A chain of physical events is a run of the rooted filling. -/
theorem chain_frun {k : ℕ} {y : ST1.Sample (ST4.size k)} {u : Seeds} {l : List (PeelEvent (ST1.representative y.1))} :
    ∀ {z z'}, Chain y u z l z' → Located z.disk → z.Valid → ∀ {E r}, Rooted z E r →
      ∃ F r', Rooted z' F r' ∧ FRun E z.frame.lengths (l.map (·.step)) (l.map (·.child.filling) ++ [F]) := by
  induction l with
  | nil =>
    rintro z z' rfl hz hv E r hr
    exact ⟨E,r,hr,.stop _ _ (hr.per.trans (valid_perimeter hv))⟩
  | cons a l ih =>
    rintro z z' ⟨ha,h⟩ hz hv E r hr
    have he := nextPeel_some ha
    obtain ⟨d,hd⟩ := active_dart hr
    obtain ⟨F,rF,hrF,hA,hl,-⟩ := event_step hz hr hd he
    obtain ⟨F',r',h1,h2⟩ := ih h (event_located hz he).2 he.2.1 hrF
    exact ⟨F',r',h1,.step _ _ _ _ _ _ _ F (hr.per.trans (valid_perimeter hv)) hl hA h2⟩

/-- The filling whose rerooting at `i` is `F`. -/
def unroot (i : ℕ) (F : Filling) : Filling := (rer_source i F).choose

theorem unroot_eq {i : ℕ} {F G : Filling} (h : Rer i F G) : unroot i F = G :=
  (rer_source i F).choose_spec.right_unique h

theorem crit_reroot (k s : ℕ) : (crit k).map (fun D => P800.rerootF D s) = crit k := by
  have h := P651.RootsFree_of.1 k s
  have h2 : (S03.criticalDisk k).map (fun D => (reroot D s).getD D) = S03.criticalDisk k := h
  conv_rhs => rw [crit,← h2,Measure.map_map (measurable_of_countable _) (measurable_of_countable _)]
  rw [crit,Measure.map_map (measurable_of_countable _) (measurable_of_countable _)]
  rfl

theorem crit_unroot (k s : ℕ) : (crit k).map (unroot s) = crit k := by
  conv_lhs => rw [← crit_reroot k s,Measure.map_map (measurable_of_countable _) (measurable_of_countable _)]
  have h : unroot s ∘ (fun D => P800.rerootF D s) = id := by
    funext D
    exact unroot_eq (P651.reroot_spec D.2 s)
  rw [h,Measure.map_id]

theorem halt_le_crit (c : SideLengths) (h : Filling → ℝ≥0∞) :
    ∫⁻ F, h F ∂haltLaw c ≤ (oneLaw c (haltSet c))⁻¹ * ∫⁻ F, h F ∂crit c.perimeter := by
  have hh : Measurable h := measurable_of_countable _
  rw [haltLaw_eq,lintegral_map hh measurable_fst,ProbabilityTheory.cond,lintegral_smul_measure,smul_eq_mul]
  gcongr
  refine (lintegral_mono' Measure.restrict_le_self le_rfl).trans (le_of_eq ?_)
  rw [oneLaw,← lintegral_map (μ := (crit c.perimeter).prod volume) hh measurable_fst,Measure.map_fst_prod]
  simp

theorem run_integral (b : SideLengths) (w : List Step) (i : ℕ) (h : Filling → ℝ≥0∞) :
    ∫⁻ q, (if q.1 = w then h (q.2 i) else 0) ∂runLaw b = stopLaw b {w} * ∫⁻ F, h F ∂fillLaw b w i := by
  have hh : Measurable h := measurable_of_countable _
  have hm : Measurable fun q : List Step × (ℕ → Filling) => if q.1 = w then h (q.2 i) else 0 :=
    Measurable.ite (measurable_fst (measurableSet_singleton w)) (hh.comp ((measurable_pi_apply i).comp measurable_snd))
      measurable_const
  rw [runLaw,Measure.lintegral_bind (measurable_of_countable _).aemeasurable hm.aemeasurable]
  have h1 (w' : List Step) : ∫⁻ q, (if q.1 = w then h (q.2 i) else 0) ∂(Measure.infinitePi (fillLaw b w')).map (Prod.mk w') =
      ({w} : Set (List Step)).indicator (fun _ => ∫⁻ F, h F ∂fillLaw b w i) w' := by
    rw [lintegral_map hm measurable_prodMk_left]
    by_cases hw : w' = w
    · subst hw
      simp only [ite_true,mem_singleton_iff,indicator_of_mem]
      rw [← lintegral_map (f := h) (g := fun q : ℕ → Filling => q i) hh (measurable_pi_apply i),
        Measure.infinitePi_map_eval]
    · simp [hw]
  simp only [h1]
  rw [lintegral_indicator_const (measurableSet_singleton w),mul_comm]

/-- **Word and one piece.** -/
theorem pieces_law {k s t : ℕ} (hk : 2 ≤ k) (hs : s < k) (ht : t < k) (hst : s ≠ t) (w : List Step) (i : ℕ)
    (h : Filling → ℝ≥0∞) :
    ∫⁻ D, seedsLaw {u | (P800.routeReadout D s t u).1 = w} *
        h (pieceOf (P800.rerootF D s) (P800.canonicalSplit k s t) w i) ∂crit k =
      stopLaw (P800.canonicalSplit k s t) {w} * ∫⁻ F, h F ∂fillLaw (P800.canonicalSplit k s t) w i := by
  set b := P800.canonicalSplit k s t with hb
  have hbk : b.perimeter = k := by
    have h1 := frameAt_valid (List.range k) List.nodup_range (s := s) (t := t) (by simpa) (by simpa) hst
    rw [hb,P800.canonicalSplit]
    simp only [frameAt,SlotFrame.lengths,SideLengths.perimeter,List.length_reverse,List.length_drop,
      List.length_take,List.length_rotate,List.length_range,Nat.mod_eq_of_lt ht]
    rcases lt_or_gt_of_ne hst with h | h
    · rw [Nat.mod_eq_of_lt (show s + k - t < k by omega)]; omega
    · rw [show s + k - t = (s - t) + k by omega,Nat.add_mod_right,Nat.mod_eq_of_lt (show s - t < k by omega)]; omega
  let G : Filling → ℝ≥0∞ := fun E => seqLaw {u | (ex b (E,u)).1 = w} * h (pieceOf E b w i)
  have h1 : ∀ᵐ D ∂crit k, seedsLaw {u | (P800.routeReadout D s t u).1 = w} *
      h (pieceOf (P800.rerootF D s) b w i) = G (P800.rerootF D s) := by
    filter_upwards [crit_per k] with D hD
    obtain ⟨p,D⟩ := D
    obtain rfl : p = k := hD
    have h2 := PhysicalRouteLaw_of p hk D s t hs ht hst
    have hS : MeasurableSet {q : List Step × P800.Fillings | q.1 = w} := measurable_fst (measurableSet_singleton w)
    have h3 := congrArg (fun μ => μ {q | q.1 = w}) h2
    have hd : Measurable fun u => P800.detachedEx (P800.canonicalSplit p s t) (P800.rerootF ⟨p,D⟩ s,u) :=
      (P800.detachedEx_measurable b).comp measurable_prodMk_left
    rw [Measure.map_apply (P800.routeReadout_measurable _ s t) hS,Measure.map_apply hd hS] at h3
    change seedsLaw {u | (P800.routeReadout ⟨p,D⟩ s t u).1 = w} * _ = seqLaw _ * _
    exact congrArg (· * _) h3
  rw [lintegral_congr_ae h1,← lintegral_map (f := G) (measurable_of_countable _) (measurable_of_countable _),
    crit_reroot,← run_integral b w i h,← core b,hbk]
  have hh : Measurable h := measurable_of_countable _
  have hm : Measurable fun q : List Step × (ℕ → Filling) => if q.1 = w then h (q.2 i) else 0 :=
    Measurable.ite (measurable_fst (measurableSet_singleton w)) (hh.comp ((measurable_pi_apply i).comp measurable_snd))
      measurable_const
  have hm2 : Measurable asSeq := measurable_of_countable _
  rw [lintegral_map hm hm2,lintegral_map (f := fun a => if (asSeq a).1 = w then h ((asSeq a).2 i) else 0) (hm.comp hm2) (ex_measurable b),sampleLaw,
    lintegral_prod (fun a : Sample => if (asSeq (ex b a)).1 = w then h ((asSeq (ex b a)).2 i) else 0) ((hm.comp hm2).comp (ex_measurable b)).aemeasurable]
  refine lintegral_congr_ae ?_
  filter_upwards [crit_per k] with E hE
  have hset : MeasurableSet {u | (ex b (E,u)).1 = w} :=
    ((measurable_of_countable Prod.fst).comp ((ex_measurable b).comp measurable_prodMk_left)) (measurableSet_singleton w)
  have h4 (u : ℕ → unitInterval) : (if (asSeq (ex b (E,u))).1 = w then h ((asSeq (ex b (E,u))).2 i) else 0) =
      {u | (ex b (E,u)).1 = w}.indicator (fun _ => h (pieceOf E b w i)) u := by
    by_cases hw : (ex b (E,u)).1 = w
    · have hF := (ex_full (b := b) (x := (E,u)) (hE.trans hbk.symm)).run.1
      rw [hw] at hF
      rw [ite_eq_left (show (asSeq (ex b (E,u))).1 = w from hw),indicator_of_mem (show u ∈ {u | (ex b (E,u)).1 = w} from hw),pieceOf_eq hF]
      rfl
    · rw [ite_eq_right (show ¬ (asSeq (ex b (E,u))).1 = w from hw),indicator_of_notMem (show u ∉ {u | (ex b (E,u)).1 = w} from hw)]
  change G E = ∫⁻ u, (if (asSeq (ex b (E,u))).1 = w then h ((asSeq (ex b (E,u))).2 i) else 0) ∂seqLaw
  simp only [h4]
  rw [lintegral_indicator_const hset,mul_comm]

end CriticalFK.P1662
