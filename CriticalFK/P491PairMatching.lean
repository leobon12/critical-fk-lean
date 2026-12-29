import CriticalFK.P491Matching

/-! Partial matchings specified by a relation, and separation of finitely many limiting loops. -/
noncomputable section
open Set Filter Topology Metric
open scoped Classical
namespace CriticalFK.P491
open S48 ST3

lemma simple_disjoint_injective {Γ : LoopCollection} (h : Γ.IsSimpleDisjoint) :
    Function.Injective (occurrenceLoop (Γ := Γ)) := by
  intro i j he
  by_contra hn
  have hd := h.2 i j hn
  rw [he,disjoint_self] at hd
  obtain ⟨η,hη,_⟩ := h.1 j
  rw [← hη,trace_loopOf] at hd
  exact (Set.range_nonempty η).ne_empty hd

lemma finite_loop_gap {Γ : LoopCollection} (h : Γ.IsSimpleDisjoint)
    {C : Set (Occurrence Γ)} (hC : C.Finite) :
    ∃ δ > 0, ∀ i ∈ C, ∀ j ∈ C, i ≠ j → 2*δ < dLoop (occurrenceLoop i) (occurrenceLoop j) := by
  have he : ∀ᶠ δ : ℝ in 𝓝 0, ∀ i ∈ C, ∀ j ∈ C,
      i ≠ j → 2*δ < dLoop (occurrenceLoop i) (occurrenceLoop j) := by
    apply hC.eventually_all.mpr
    intro i hi
    apply hC.eventually_all.mpr
    intro j hj
    by_cases hij : i = j
    · exact .of_forall (fun _ hn => (hn hij).elim)
    · have hp : 0 < dLoop (occurrenceLoop i) (occurrenceLoop j) :=
        dist_pos.mpr (fun he => hij (simple_disjoint_injective h he))
      have ht : Tendsto (fun δ : ℝ => 2*δ) (𝓝 0) (𝓝 0) := by
        simpa only [mul_zero,id_eq] using (tendsto_const_nhds.mul (tendsto_id : Tendsto (id : ℝ → ℝ) (𝓝 0) (𝓝 0)))
      exact (ht.eventually (gt_mem_nhds hp)).mono (fun _ hh _ => hh)
  obtain ⟨r,hr,hrs⟩ := Metric.mem_nhds_iff.mp he
  refine ⟨r/2,by positivity,hrs ?_⟩
  simpa only [mem_ball,Real.dist_eq,sub_zero,abs_of_pos (half_pos hr)] using (half_lt_self hr)

lemma loopsNear_of_pairs {D : S08.Filling} {H : Frame D} {y : LoopDisk} {ε : ℝ}
    {𝒦 : Set (Set ℂ)} (R : S09.SourceLoop (capSample H.cap) → Occurrence y.2 → Prop)
    (hl : ∀ a b c, R a b → R a c → b = c)
    (hr : ∀ a b c, R a c → R b c → a = b)
    (hseam : ∀ a b, R a b → a ≠ capLoop H.cap)
    (hnear : ∀ a b, R a b →
      dLoop (loopOf (H.tour a)) (occurrenceLoop b) < ε ∧
      |(S03.bluePerimeter (ST1.representative H.cap.sample.1) a : ℝ) / D.1 - cutLength y.1.1 (occurrenceLoop b)| < ε ∧
      |(S03.redPerimeter (ST1.representative H.cap.sample.1) a : ℝ) / D.1 - cutLength y.1.1 (occurrenceLoop b)| < ε)
    (hsource : ∀ a, (¬ ∃ b, R a b) → a ≠ capLoop H.cap →
      (loopOf (H.tour a)).diameter < ε ∨ InsideOne ε 𝒦 (range (H.tour a)))
    (htarget : ∀ b, (¬ ∃ a, R a b) →
      (occurrenceLoop b).diameter < ε ∨ InsideOne ε 𝒦 (occurrenceLoop b).trace) :
    LoopsNear ε 𝒦 H y := by
  let A := {a | ∃ b, R a b}
  let B := {b | ∃ a, R a b}
  let e : A ≃ B := {
    toFun a := ⟨a.property.choose,⟨a.val,a.property.choose_spec⟩⟩
    invFun b := ⟨b.property.choose,⟨b.val,b.property.choose_spec⟩⟩
    left_inv a := Subtype.ext (hr _ _ _ (Exists.choose_spec (show ∃ x, R x a.property.choose from
      ⟨a.val,a.property.choose_spec⟩)) a.property.choose_spec)
    right_inv b := Subtype.ext (hl _ _ _ (Exists.choose_spec (show ∃ x, R b.property.choose x from
      ⟨b.val,b.property.choose_spec⟩)) b.property.choose_spec) }
  exact ⟨A,B,e,(fun ha => hseam _ _ ha.choose_spec rfl),
    (fun a => hnear _ _ a.property.choose_spec),hsource,htarget⟩

end CriticalFK.P491
