import CriticalFK.P1788Near

/-! P1788: `P1695.Gap2`. The pieces of a named caller and of the callers below it consume its boundary up to o(P) slots. Induction over the
names, along one ultrafilter; the statement for all large sizes follows with subsequences. -/
noncomputable section
open Set Filter Topology
open scoped ENNReal NNReal Classical
namespace CriticalFK.P1788
open I01 S08 P1153 P1159 P1163 P560 P1695 P1694
open P1696 (V along holds_ev)

/-- The slots of the boundary L which no piece at or below g consumes. -/
def bad (c : FiniteChartCode) (x : PalmSample) (P : ℝ) (m : MosaicMarks) (g : S12.Address) (L : List ℕ) : Finset ℕ :=
  L.toFinset.filter fun u => ¬ Eaten c x P m g u

variable {c : FiniteChartCode} {P : ℕ → ℝ} {x : ℕ → PalmSample} {m : ℕ → MosaicMarks} {t : S12.PrimaryInput} {C : ChartCut c}

/-- One step outside of the sweeps loses few slots. -/
theorem loose_count {x : PalmSample} {P : ℝ} {m : MosaicMarks} {g : S12.Address} {d} (hd : mosaicCaller x g = some d) {k : ℕ} {ev}
    (hev : (mosaicTrace x g)[k]? = some ev) {r : ℝ}
    (h : (ev.child.filling.1 : ℝ) ≤ r ∨ ∃ f, P594.Above g f ∧ mosaicCaller x f = some (detachedCaller x.2.1 d ev) ∧
      ((bad c x P m f (detachedCaller x.2.1 d ev).disk.boundary).card : ℝ) ≤ r) :
    ((d.disk.boundary.toFinset.filter fun u => Leaves x g k u ∧ ¬ Eaten c x P m g u).card : ℝ) ≤ r + 2 := by
  obtain ⟨p, q, hpq⟩ := step_leaves hd hev
  obtain ⟨S, hS, hsub⟩ : ∃ S : Finset ℕ, (S.card : ℝ) ≤ r ∧ ∀ u ∈ ev.child.boundary, ¬ Eaten c x P m g u → u ∈ S := by
    rcases h with h | ⟨f, h1, -, h3⟩
    · refine ⟨ev.child.boundary.toFinset, le_trans (Nat.cast_le.2 ?_) h, fun u hu _ => List.mem_toFinset.2 hu⟩
      rw [← P656.boundary_length]; exact List.toFinset_card_le _
    · refine ⟨_, h3, fun u hu hn => Finset.mem_filter.2 ⟨List.mem_toFinset.2 ?_, fun h => hn (h.up h1)⟩⟩
      rw [P505.detachedCaller_disk]; exact hu
  have h1 : (d.disk.boundary.toFinset.filter fun u => Leaves x g k u ∧ ¬ Eaten c x P m g u) ⊆ insert p (insert q S) := by
    intro u hu
    obtain ⟨-, h2, h3⟩ := Finset.mem_filter.1 hu
    rcases hpq u h2 with h | h | ⟨h, -⟩
    · exact Finset.mem_insert.2 (.inl h)
    · exact Finset.mem_insert_of_mem (Finset.mem_insert.2 (.inl h))
    · exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (hsub u h h3))
  have h2 := (Finset.card_le_card h1).trans ((Finset.card_insert_le _ _).trans (Nat.add_le_add_right (Finset.card_insert_le _ _) 1))
  have h3 : ((d.disk.boundary.toFinset.filter fun u => Leaves x g k u ∧ ¬ Eaten c x P m g u).card : ℝ) ≤ S.card + 1 + 1 := by exact_mod_cast h2
  linarith

/-- **One caller**, when the callers below it are done. -/
theorem caller_step (h1 : P560.Gap1) (G : P1695.Gap1) {g a : S12.Address} {v} (S : Spot c P x m t C g a v)
    (ih : ∀ f ∈ names c, P594.Above g f → ∀ ε : ℝ, 0 < ε → ∀ᶠ j in (V : Filter ℕ), ∀ d, mosaicCaller (x j) f = some d →
      ((bad c (x j) (P j) (m j) f d.disk.boundary).card : ℝ) ≤ ε * P j) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ j in (V : Filter ℕ), ∀ d, mosaicCaller (x j) g = some d → ((bad c (x j) (P j) (m j) g d.disk.boundary).card : ℝ) ≤ ε * P j := by
  obtain ⟨s, b, ι, hs⟩ := G h1 c g ⟨_, _, _, _, _, _, _, S⟩
  obtain ⟨val, T, K, -⟩ := hs _ _ _ _ _ _ _ S
  obtain ⟨H, gb, -⟩ := S.run.run.base
  obtain ⟨-, i, hi⟩ := K.stop
  set F := (allTimes c).image val with hF
  set η := ε / (3 * (F.card + 1)) with hη
  have hη0 : 0 < η := by positivity
  choose ρ hρ hnear using fun θ : ℝ≥0 => near_count gb S.node θ hη0
  have e1 : ∀ᶠ j in atTop, ∀ θ ∈ F, ∀ n d, mosaicCaller (x j) n = some d → finiteCaller (x j) a = some d → ∃ k₀ : ℕ,
      ((d.disk.boundary.toFinset.filter fun u => ∃ k, k < (mosaicTrace (x j) n).length ∧ |(k : ℝ) / F05.peelingTime (P j) - θ| < ρ θ ∧ k ≠ k₀ ∧
        Leaves (x j) n k u).card : ℝ) ≤ η * P j := (Finset.eventually_all _).2 fun θ _ => hnear θ
  obtain ⟨ρ₀, hρ₀, hρ₁⟩ : ∃ ρ₀ : ℝ, 0 < ρ₀ ∧ ∀ θ ∈ F, ρ₀ ≤ ρ θ := by
    by_cases hne : F.Nonempty
    · obtain ⟨θ, -, h2⟩ := F.exists_min_image ρ hne
      exact ⟨ρ θ, hρ θ, h2⟩
    · exact ⟨1, one_pos, fun θ hθ => absurd ⟨θ, hθ⟩ hne⟩
  have e2 := loose_near S.run.run T K hρ₀
  have e3 := tiny_child gb S.run.run.fine S.node (8 * (reqs c).length) hη0
  have e4 : ∀ᶠ j in (V : Filter ℕ), ∀ f ∈ names c, P594.Above g f → ∀ d, mosaicCaller (x j) f = some d →
      ((bad c (x j) (P j) (m j) f d.disk.boundary).card : ℝ) ≤ η * P j := (Finset.eventually_all _).2 fun f hf => by
    by_cases ha : P594.Above g f
    · exact (ih f hf ha η hη0).mono fun j hj _ => hj
    · exact .of_forall fun j h => absurd h ha
  have hS : Tendsto P atTop atTop := gb.scale
  filter_upwards [along e1, along e2, along e3, e4, along (trace_pos S.run.run S.node), along S.spot, holds_ev S.run.run S.mem,
    along (hS.eventually_gt_atTop (2 / η))] with j f1 f2 f3 f4 f5 f6 f7 f8 d hd
  have hda : finiteCaller (x j) a = some d := f6 ▸ hd
  have hP0 : 0 < P j := (by positivity : 0 < 2 / η).trans f8
  have hP2 : 2 ≤ η * P j := by rw [div_lt_iff₀ hη0, mul_comm] at f8; exact f8.le
  have htr : mosaicTrace (x j) g = callerTrace (x j).2.1 d := P874.requestTrace_eq hd
  have h0 : 0 < (mosaicTrace (x j) g).length := by rw [htr]; exact f5 d hda
  have hR := S.run.run.real j
  choose! k₀ hk₀ using fun θ hθ => f1 θ hθ g d hd hda
  obtain ⟨w, hw⟩ := Option.isSome_iff_exists.1 (valid_at S.run.run.real hi j).2.2.1
  have hw : mosaicState (x j) g (requestStep (x j) (P j) (reqs c) (m j) g s) = some w := hw
  have hlen := P1374.state_length (by rw [hw]; rfl)
  let A : ℝ≥0 → Finset ℕ := fun θ => d.disk.boundary.toFinset.filter fun u => ∃ k, k < (mosaicTrace (x j) g).length ∧
    |(k : ℝ) / F05.peelingTime (P j) - θ| < ρ θ ∧ k ≠ k₀ θ ∧ Leaves (x j) g k u
  let B : ℝ≥0 → Finset ℕ := fun θ => if k₀ θ < requestStep (x j) (P j) (reqs c) (m j) g s ∧ ¬ Swept c (x j) (P j) (m j) g (k₀ θ) then
    d.disk.boundary.toFinset.filter fun u => Leaves (x j) g (k₀ θ) u ∧ ¬ Eaten c (x j) (P j) (m j) g u else ∅
  have hB : ∀ θ, ((B θ).card : ℝ) ≤ 2 * (η * P j) := fun θ => by
    by_cases hc : k₀ θ < requestStep (x j) (P j) (reqs c) (m j) g s ∧ ¬ Swept c (x j) (P j) (m j) g (k₀ θ)
    swap
    · simp only [B, ite_eq_right hc, Finset.card_empty, Nat.cast_zero]; positivity
    simp only [B, ite_eq_left hc]
    obtain ⟨ev, hev⟩ : ∃ ev, (mosaicTrace (x j) g)[k₀ θ]? = some ev := ⟨_, List.getElem?_eq_getElem (hc.1.trans_le hlen)⟩
    refine (loose_count hd hev (r := η * P j) ?_).trans (by linarith)
    rcases loose_child h1.1 (S.run.run.big j) (S.run.run.weight j) hR S.mem f7 hi hd hev hc.1 hc.2 with h | ⟨f, q1, q2, q3⟩
    · exact .inl (f3 d hda ev (htr ▸ List.mem_of_getElem? hev) h)
    · exact .inr ⟨f, q2, q3, f4 f q1 q2 _ q3⟩
  have hsub : bad c (x j) (P j) (m j) g d.disk.boundary ⊆ F.biUnion fun θ => A θ ∪ B θ := by
    intro u hu
    obtain ⟨u1, u2⟩ := Finset.mem_filter.1 hu
    rcases stays_or_leaves hd hw (List.mem_toFinset.1 u1) with h | ⟨k, k1, k2⟩
    · exact absurd (terminal_eats hd h0 hi hw h) u2
    by_cases hsw : Swept c (x j) (P j) (m j) g k
    · obtain ⟨i', y, z, q1, q2, q3⟩ := hsw
      exact absurd (sweep_eats hR hd q1 q2 q3 (List.mem_toFinset.1 u1) k2) u2
    obtain ⟨θ, q1, q2⟩ := (f2 k k1).resolve_left hsw
    refine Finset.mem_biUnion.2 ⟨θ, q1, ?_⟩
    by_cases hk : k = k₀ θ
    · subst hk
      refine Finset.mem_union_right _ ?_
      simp only [B, ite_eq_left (show _ ∧ _ from ⟨k1, hsw⟩)]
      exact Finset.mem_filter.2 ⟨u1, k2, u2⟩
    · exact Finset.mem_union_left _ (Finset.mem_filter.2 ⟨u1, k, k1.trans_le hlen, q2.trans_le (hρ₁ θ q1), hk, k2⟩)
  have h2 : ((bad c (x j) (P j) (m j) g d.disk.boundary).card : ℝ) ≤ ∑ θ ∈ F, (((A θ).card : ℝ) + (B θ).card) := by
    have := (Finset.card_le_card hsub).trans (Finset.card_biUnion_le.trans (Finset.sum_le_sum fun θ _ => Finset.card_union_le (A θ) (B θ)))
    exact_mod_cast this
  refine h2.trans ((Finset.sum_le_sum fun θ hθ => add_le_add (hk₀ θ hθ) (hB θ)).trans ?_)
  rw [Finset.sum_const, nsmul_eq_mul]
  have h3 : ε = 3 * (F.card + 1) * η := by rw [hη]; field_simp
  rw [h3]
  nlinarith [mul_pos hη0 hP0]

/-- The statement along the ultrafilter. -/
theorem along_V (h1 : P560.Gap1) (G : P1695.Gap1) (h : Run' c P x m t C) (N : ℕ) : ∀ g ∈ names c, (names c).sup List.length - g.length ≤ N →
    ∀ ε : ℝ, 0 < ε → ∀ᶠ j in (V : Filter ℕ), ∀ d, mosaicCaller (x j) g = some d → ((bad c (x j) (P j) (m j) g d.disk.boundary).card : ℝ) ≤ ε * P j := by
  obtain ⟨p, -, -, hp⟩ := h.run.places
  induction N using Nat.strong_induction_on with
  | _ N ih =>
    intro g hg hN ε hε
    obtain ⟨v, hv, -⟩ := h.run.fine.good.node (p g)
    refine caller_step h1 G ⟨h, hg, hp g hg, hv⟩ (fun f hf hab => ?_) hε
    have l1 := P1163.above_length hab
    have l2 : f.length ≤ (names c).sup List.length := Finset.le_sup (f := List.length) hf
    exact ih ((names c).sup List.length - f.length) (by omega) f hf le_rfl

/-- A subsequence of a run is a run. -/
theorem Run'.sub (h : Run' c P x m t C) {φ : ℕ → ℕ} (hφ : Tendsto φ atTop atTop) : Run' c (P ∘ φ) (x ∘ φ) (m ∘ φ) t C where
  run :=
    { fine := h.run.fine
      seq := ⟨h.run.seq.scale.comp hφ, fun a => (h.run.seq.node a).comp hφ, fun a ε hε => hφ.eventually (h.run.seq.ring a ε hε)⟩
      big := fun n => h.run.big _
      place := fun n => h.run.place _
      weight := fun n => h.run.weight _
      real := fun n => h.run.real _
      long := by obtain ⟨δ, h1, h2⟩ := h.run.long; exact ⟨δ, h1, hφ.eventually h2⟩
      seeds := fun a => by obtain ⟨δ, h1, h2⟩ := h.run.seeds a; exact ⟨δ, h1, hφ.eventually h2⟩
      cut := h.run.cut.comp hφ }
  low := h.low
  marks := by obtain ⟨u, h1, h2, h3⟩ := h.marks; exact ⟨u, hφ.eventually h1, h2.comp hφ, h3⟩

theorem Gap2_of : CriticalFK.P1695.Gap2 := by
  intro h1 G c g P x m t C a v S ε hε
  change ∀ᶠ n in atTop, ∀ d, mosaicCaller (x n) g = some d → ((bad c (x n) (P n) (m n) g d.disk.boundary).card : ℝ) ≤ ε * P n
  by_contra hf
  obtain ⟨φ, hφ, h2⟩ := extraction_of_frequently_atTop (not_eventually.1 hf)
  obtain ⟨n, hn⟩ := (along_V h1 G (Run'.sub S.run hφ.tendsto_atTop) _ g S.mem le_rfl ε hε).exists
  exact h2 n hn

end CriticalFK.P1788
#print axioms CriticalFK.P1788.Gap2_of
