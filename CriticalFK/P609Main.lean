import CriticalFK.P609Core
import CriticalFK.P609Node
import CriticalFK.P467First
import CriticalFK.P469LineDil

/-! P609: `S49.E2_loops` from the facts of `P609Core`. -/
set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint MoT
open scoped ENNReal NNReal Classical
namespace CriticalFK.P609
open ST3 (LoopCollection Loop Occurrence occurrenceLoop mapCollection)
open CriticalFK.P25 (Gd)
open CriticalFK.S44 (Duo Node bead cell cellValue duoLaw)
open CriticalFK.S49
open CriticalFK.P460 (zeroLaw)
open P467 (dl dp dd md G0 md_pos)
open P611 (IsNext isNext_map node_next cell_next)

/-! ## Images of closed regions -/

theorem cl_compact : IsCompact (closure half : Set Sph) := isClosed_closure.isCompact

theorem image_cl {f : SphereMap} (hf : ContinuousOn f (closure half)) {A : Set Sph} (hA : A ⊆ closure half) :
    closure (f '' A) = f '' closure A := by
  have h1 : closure A ⊆ closure half := closure_minimal hA isClosed_closure
  have hc : IsCompact (closure A) := cl_compact.of_isClosed_subset isClosed_closure h1
  refine Subset.antisymm (closure_minimal (image_mono subset_closure) (hc.image_of_continuousOn (hf.mono h1)).isClosed) ?_
  exact (hf.mono h1).image_closure

/-- The inner chart of two readings. -/
theorem seen_inner {f F : SphereMap} {U : Set Sph} {Γ Γ₁ Δ : LoopCollection} (hf : Gd f) (hF : ContinuousOn F (closure half))
    (hU : F '' half = U) (hs : U ⊆ half) (h1 : Seen f Γ Γ₁) (h2 : Seen (f ∘ F) Γ Δ) : LoopsBy F (closure half) (closure U) Γ₁ Δ := by
  obtain ⟨b, hb⟩ := h1
  obtain ⟨d, hd⟩ := h2
  have hU' : U ⊆ closure half := hs.trans subset_closure
  have e1 : closure (f '' half) = f '' closure half := image_cl hf.cont subset_closure
  have e2 : closure ((f ∘ F) '' half) = f '' closure U := by rw [image_comp, hU, image_cl hf.cont hU']
  have hc : closure U ⊆ closure half := closure_minimal hU' isClosed_closure
  have key : ∀ i, (occurrenceLoop (b i).1).trace ⊆ closure ((f ∘ F) '' half) ↔ (occurrenceLoop i).trace ⊆ closure U := fun i => by
    rw [(hb i).2.2, e2, hf.inj.image_subset_image_iff (hb i).2.1 hc]
  have hsub : ∀ i : {i : Occurrence Γ // (occurrenceLoop i).trace ⊆ closure ((f ∘ F) '' half)}, (occurrenceLoop i.1).trace ⊆ closure (f '' half) :=
    fun i => i.2.trans (by rw [e1, e2]; exact image_mono hc)
  let g : {i : Occurrence Γ // (occurrenceLoop i).trace ⊆ closure ((f ∘ F) '' half)} ≃ {i : Occurrence Γ₁ // (occurrenceLoop i).trace ⊆ closure U} :=
    { toFun := fun i => ⟨b.symm ⟨i.1, hsub i⟩, (key _).1 (by rw [b.apply_symm_apply]; exact i.2)⟩
      invFun := fun i => ⟨(b i.1).1, (key _).2 i.2⟩
      left_inv := fun i => Subtype.ext (by show (b (b.symm _)).1 = _; rw [b.apply_symm_apply])
      right_inv := fun i => Subtype.ext (b.symm_apply_apply _) }
  refine ⟨d.trans g, fun j => ⟨(hd j).1, (hd j).2.1, ?_⟩⟩
  set k : Occurrence Γ₁ := b.symm ⟨(d j).1, hsub (d j)⟩ with hk
  show (occurrenceLoop k).trace = _
  have h3 := (hb k).2.2
  rw [hk, b.apply_symm_apply, (hd j).2.2, image_comp] at h3
  have hm : F '' (occurrenceLoop j).trace ⊆ closure half := by
    refine (image_mono (hd j).2.1).trans ?_
    rw [← image_cl hF subset_closure, hU]; exact hc
  exact (hf.inj.image_eq_image_iff hm (hb k).2.1).1 h3 |>.symm

theorem seen_sd {f : SphereMap} (hf : Gd f) {Γ Δ : LoopCollection} (hs : Γ.IsSimpleDisjoint) (h : Seen f Γ Δ) : Δ.IsSimpleDisjoint := by
  obtain ⟨b, hb⟩ := h
  refine ⟨fun i => (hb i).1, fun i j hij => ?_⟩
  have h1 := hs.2 (b i).1 (b j).1 fun e => hij (b.injective (Subtype.ext e))
  rw [(hb i).2.2, (hb j).2.2] at h1
  exact disjoint_left.2 fun x hx hy => disjoint_left.1 h1 (mem_image_of_mem _ hx) (mem_image_of_mem _ hy)

/-! ## The reader -/

/-- The reader made of `L` and the functions `B` for the beads. -/
def Rd (B : Side → ℕ → Duo → LoopCollection) : Reader := ⟨rd fun y => L y.2, fun s n => rd (B s n)⟩

theorem ae_duo {p : HField → Prop} (h : ∀ᵐ ψ ∂zeroLaw, p ψ) : ∀ᵐ x ∂duoLaw, p x.2 :=
  Measure.quasiMeasurePreserving_snd.ae h

theorem zero_prob : IsProbabilityMeasure zeroLaw := P469.zeroLaw_probability

/-- On the whole surface the reader is `L`. -/
theorem root_eq (h : S43.U6_1a) (B : Side → ℕ → Duo → LoopCollection) : ∀ᵐ x ∂duoLaw, (Rd B).disk x = L x.2 := by
  have := zero_prob
  have := ST3.collection_secondCountable
  have hm : MeasurableSet {x : Duo | (Rd B).disk x = L x.2} :=
    measurableSet_eq_fun (rd_meas ((L_meas h).comp measurable_snd)) ((L_meas h).comp measurable_snd)
  refine (Measure.ae_prod_iff_ae_ae hm).2 ?_
  filter_upwards [P467.ae_G2] with g hg
  filter_upwards [L_dil h (md_pos hg)] with ψ hψ
  show rd (fun y => L y.2) (g, ψ) = L ψ
  rw [hψ]
  exact ite_eq_left hg

/-- **The assembly.** -/
theorem loops_of (h : S43.U6_1a) (c2 : S41.C2) (hC : Charts) (hD : Cells) (hP : Place) (hB : Beads) : E2_loops := by
  have := zero_prob
  obtain ⟨B, mB, sB, aB⟩ := hB
  refine ⟨Rd B, ⟨⟨rd_meas ((L_meas h).comp measurable_snd), fun s n => rd_meas (mB s n)⟩,
    fun x a ha => ⟨rd_dil (fun y => L_sm y.2) x ha, fun s n => rd_dil (sB s n) x ha⟩, ?_, ?_, ?_⟩⟩
  · intro w hw F G hF hG
    have h1 := L_pull h hw
    have m1 := L_pull_meas h hw
    calc ∫⁻ x, F x.1 * G (pull w ((Rd B).disk x)) ∂duoLaw = ∫⁻ x, F x.1 * G (pull w (L x.2)) ∂duoLaw := by
          refine lintegral_congr_ae ?_
          filter_upwards [root_eq h B] with x hx; rw [hx]
      _ = (∫⁻ g, F g ∂S41.D2) * ∫⁻ ψ, G (pull w (L ψ)) ∂zeroLaw :=
          lintegral_prod_mul hF.aemeasurable (hG.comp_aemeasurable m1)
      _ = (∫⁻ x, F x.1 ∂duoLaw) * ∫⁻ Γ, G Γ ∂nest := by
          rw [← h1, lintegral_map' hG.aemeasurable m1]
          congr 1
          have h2 := lintegral_prod_mul (μ := S41.D2) (ν := zeroLaw) hF.aemeasurable (aemeasurable_const (b := (1 : ℝ≥0∞)))
          simp only [mul_one, lintegral_one, measure_univ] at h2
          exact h2.symm
  · filter_upwards [P467.tree_ok P467.c1_holds c2, root_eq h B, hC, hD, hP, aB, ae_duo (L_sd h), ae_duo (L_in h)]
      with x hT hr hC hD hP hB hsd hin
    have hG : ∀ t τ u, bead t x τ = some u → P467.NodeOK t τ.length u.duo := fun t τ u hu => by
      have h1 := P467.bead_mb hT t τ
      rw [hu] at h1
      exact hT t τ (P467.nd u) h1.symm
    -- the loops of a bead
    have bd : ∀ t τ u, bead t x τ = some u → Seen u.chart (L x.2) ((Rd B).node t τ.length u.duo) := fun t τ u hu => by
      by_cases hτ : τ = []
      · subst hτ
        obtain rfl : (⟨0, x, id⟩ : Node) = u := Option.some.inj hu
        show LoopsBy id _ _ (L x.2) ((Rd B).disk x)
        rw [hr]
        have hi : ∀ i : Occurrence (L x.2), (occurrenceLoop i).trace ⊆ closure (id '' half) := fun i => by
          rw [image_id]; exact (hin i).trans subset_closure
        exact ⟨⟨fun i => ⟨i, hi i⟩, Subtype.val, fun _ => rfl, fun _ => rfl⟩,
          fun i => ⟨hsd.1 i, (hin i).trans subset_closure, (image_id _).symm⟩⟩
      · have h1 : (Rd B).node t τ.length u.duo = B t τ.length u.duo := by
          unfold Reader.node
          rw [ite_eq_right fun e => hτ (List.length_eq_zero_iff.1 e)]
          exact rd_one (hG t τ u hu).g0 (bead_one hτ hu)
        rw [h1]; exact hB t τ u hτ hu
    intro s σ v hv
    have hgv := hC.1 s σ v hv
    have hv1 := bd s σ v hv
    refine ⟨seen_sd hgv hsd hv1, ?_, ?_⟩
    · intro t k hk
      obtain ⟨hU, hF, hs⟩ := piece_facts hk
      refine seen_inner hgv hF hU hs hv1 ?_
      by_cases h0 : σ = []
      · subst h0
        have hk0 : ((nodeLists s 0 v t).out k).isSome := hk
        show Seen (v.chart ∘ ((nodeLists s 0 v t).piece k).F) (L x.2) ((Rd B).piece s 0 v t k)
        rw [lists_zero s t v] at hk0 ⊢
        obtain ⟨w, hw, hn⟩ := next_in (s := t) (σ := []) hv (by rw [ite_eq_left rfl]; exact hk0)
        rw [ite_eq_left rfl] at hn
        have h1 := bd t [k] w hw
        rw [hn.2.2] at h1
        have h2 := node_next (R := Rd B) (s := t) (n := 0) (by rw [ite_eq_left rfl]; exact hn)
        rw [ite_eq_left rfl] at h2
        rw [piece_zero, h2]; exact h1
      · have hl : σ.length ≠ 0 := fun e => h0 (List.length_eq_zero_iff.1 e)
        by_cases ht : t = s
        · subst ht
          obtain ⟨w, hw, hn⟩ := cell_of (hG t σ v hv) h0 hv hk
          have h1 := hD t σ w hw
          rw [hn.2.2] at h1
          rw [cell_next hl hn]
          have e : (Rd B).cell t σ.length w.duo = Lc t (decide (Even σ.length)) w.duo.2 := by
            have e1 : (Rd B).disk (Reader.level t σ.length w.duo) = L (shift w.duo.2 (-cellValue t σ.length)) :=
              rd_one (f := fun y => L y.2) (x := Reader.level t σ.length w.duo) (cell_G0 hv (hG t σ v hv) hw) (cell_one hw)
            have e2 : cellValue t σ.length = cv t (decide (Even σ.length)) := by
              unfold cellValue cv; by_cases he : Even σ.length <;> simp [he, P25.gap_eq]
            unfold Reader.cell Lc
            rw [e1, e2]
            by_cases he : Even σ.length <;> simp [he]
          rw [e]; exact h1
        · have ht' : t = s.opp := by rcases t <;> rcases s <;> simp_all [Side.opp]
          subst ht'
          obtain ⟨w, hw, hn⟩ := next_in hv (by rwa [ite_eq_right h0])
          rw [ite_eq_right h0] at hn
          have h1 := bd s (k :: σ) w hw
          rw [hn.2.2] at h1
          have hn' : IsNext s σ.length v (if σ.length = 0 then s else s.opp) k w := by rwa [ite_eq_right hl]
          have h2 := node_next (R := Rd B) hn'
          rw [ite_eq_right hl] at h2
          rw [h2]; exact h1
    · intro i
      obtain ⟨b, hb⟩ := hv1
      obtain ⟨q, ⟨hq, hq'⟩, hu⟩ := hP s σ v hv (b i).1 (b i).2
      have key : ∀ q : Side × ℕ, ((nodeLists s σ.length v q.1).out q.2).isSome →
          ((occurrenceLoop (b i).1).trace ⊆ closure ((v.chart ∘ ((nodeLists s σ.length v q.1).piece q.2).F) '' half) ↔
            (occurrenceLoop i).trace ⊆ closure ((nodeLists s σ.length v q.1).piece q.2).U) := fun q hq => by
        obtain ⟨hU, hF, hs⟩ := piece_facts hq
        have hs' := hs.trans subset_closure
        rw [(hb i).2.2, image_comp, hU, image_cl hgv.cont hs',
          hgv.inj.image_subset_image_iff (hb i).2.1 (closure_minimal hs' isClosed_closure)]
      exact ⟨q, ⟨hq, (key q hq).1 hq'⟩, fun q' hq1 => hu q' ⟨hq1.1, (key q' hq1.1).2 hq1.2⟩⟩
  · filter_upwards [root_eq h B, ae_duo (L_in h)] with x hx hin
    rw [hx]; exact hin

end CriticalFK.P609
