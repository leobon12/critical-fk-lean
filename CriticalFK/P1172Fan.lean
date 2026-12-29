import CriticalFK.P1172Glue

/-! P1172, gluing 3: induction on the remaining depth, and the estimates in the chosen cap. -/
noncomputable section
open Set Filter Topology Metric MeasureTheory
open scoped Classical
namespace CriticalFK.P1172
open S48 I01 S03 P658 P911 P660

variable {Ω Z : Type} [MeasurableSpace Ω] [MeasurableSpace Z] {T : TreeSpace Ω} {Φ : FanSpace T Z} {X : ℕ → FanInput} {w : ℕ → Window} {z : Z}

theorem goodH_leaf (hcap : S48.CapSphere) (hR : Regular Φ z) {d : ℕ} (h : LeafConvergence Φ X w z d) {a : List ℕ} (ha : a.length = d) :
    GoodH Φ X w z a 0 := fun ε hε => (good_leaf hcap hR h ha ε hε).mono fun _ ⟨J, hJ, c, hc, F, hF⟩ =>
  ⟨J, hJ, c, hc, F, hF, fun _ hb => absurd hb (Nat.not_lt_zero _)⟩

section
variable (hcap : S48.CapSphere) (hmap : S48.LevelMap) (hlifts : S48.LevelLifts) (hhome : S48.NearHomeomorphism)
  (hnear : S48.LevelNear) (hS : LevelSweeps) (hRi : LevelRings) (hD : CallerDarts) (hM : ModGood Φ z) {d : ℕ} (hX : Refined Φ X w z d)
include hcap hmap hlifts hhome hnear hS hRi hD hM hX

theorem all_good' : ∀ (e : ℕ) (a : List ℕ), a.length + e = d → GoodH Φ X w z a e := by
  have hR := hX.2.1
  have hN := hX.1.2.1
  intro e
  induction e with
  | zero => exact fun a ha => goodH_leaf hcap hR hX.1.2.2.1 ha
  | succ e ih =>
    intro a ha ε hε
    obtain ⟨A, hL, -, hK, hcons⟩ := hX.2.2.2 a (by omega)
    have h := node_step' hcap hmap hlifts hhome hnear hS hRi hD hR hM hN
      (fun a ha => (hX.2.2.2 a ha).imp fun A h => ⟨h.1, h.2.2.1⟩) (by omega) A hL hK hcons
      (fun i => ih (a ++ [i]) (by simp; omega)) ε hε
    rw [← map_add_atTop_eq_nat A.offset, eventually_map]
    filter_upwards [h] with n hn
    obtain ⟨J, hJ⟩ := (hcap (A.caller n).disk.filling ((A.isReroot n).1 ▸ P491.size_pos hL n)).1
    obtain ⟨F, -, hF⟩ := hn J hJ
    exact ⟨A.cap n, A.chosen n, A.caller n, A.reads n, F, hF⟩

theorem root_good' (hd : 0 < d) : ∀ ε > 0, ∀ᶠ n in atTop, ∃ F : Frame (X n).1, joinedDisk (X n).1.2 = some F.cap ∧
    FineH Φ z [] d ε (seeded F.cap (X n).2) (startCaller F.cap (X n).2 (w n)) F.cap.interior.dart F (Φ.rooted z []) := by
  obtain ⟨e, rfl⟩ : ∃ e, d = e + 1 := ⟨d - 1, by omega⟩
  intro ε hε
  obtain ⟨A, hL, -, hK, hcons⟩ := hX.2.2.2 [] (by simp)
  have h := node_step' hcap hmap hlifts hhome hnear hS hRi hD hX.2.1 hM hX.1.2.1
    (fun a ha => (hX.2.2.2 a ha).imp fun A h => ⟨h.1, h.2.2.1⟩) (by simp) A hL hK hcons
    (fun i => all_good' hcap hmap hlifts hhome hnear hS hRi hD hM hX e ([] ++ [i]) (by simp; omega)) ε hε
  rw [← map_add_atTop_eq_nat A.offset, eventually_map]
  filter_upwards [h] with n hn
  have hc : startCaller (A.cap n) (X (n + A.offset)).2 (w (n + A.offset)) = A.caller n := Option.some.inj (A.reads n)
  rw [← hc] at hn
  have key : ∃ F : Frame (X (n + A.offset)).1, F.cap = A.cap n ∧
      FineH Φ z [] (e + 1) ε (seeded (A.cap n) (X (n + A.offset)).2)
        (startCaller (A.cap n) (X (n + A.offset)).2 (w (n + A.offset))) (A.cap n).interior.dart F (Φ.rooted z []) := by
    revert hn
    generalize w (n + A.offset) = v
    intro hn
    cases v with
    | none => exact hn (A.cap n) (A.exact n)
    | some v => exact hn (A.cap n) (A.exact n)
  obtain ⟨F, hF, hf⟩ := key
  have h1 := A.chosen n
  rw [← hF] at h1 hf
  exact ⟨F, h1, hf⟩
end

/-- The cell of a side of the disk is the cell of its dart. -/
theorem sideCell_dart {D : S08.Filling} (J : JoinedDisk D.1 D.2) (β : DiskDart D.2) :
    sideCell (ST1.representative J.sample.1) (J.interior.dart β) = dartCell J β := by
  change sideCell _ (J.darts.symm (.inl (.inl β))) = _
  unfold dartCell
  cases J.darts.symm (.inl (.inl β)) <;> rfl

/-- **The gluing with the estimates.** -/
theorem near_with (hcap : S48.CapSphere) (hmap : S48.LevelMap) (hlifts : S48.LevelLifts) (hhome : S48.NearHomeomorphism)
    (hnear : S48.LevelNear) (hS : LevelSweeps) (hRi : LevelRings) (hD : CallerDarts) (hM : ModGood Φ z) {d : ℕ}
    (hX : Refined Φ X (fun _ => none) z d) (hd : 0 < d) :
    ∀ ε > 0, ∀ᶠ n in atTop, NearWith Φ (FineAt DartFine Φ (modulus Φ)) d ε (X n) z := by
  intro ε hε
  have hR := hX.2.1
  have hN := hX.1.2.1
  have hε3 : 0 < ε / 3 := by positivity
  have hle : 1 / ε ≤ 1 / (ε / 3) := one_div_le_one_div_of_le hε3 (by linarith)
  have hall : ∀ᶠ n in atTop, ∀ a ∈ {a : List ℕ | a.length ≤ d ∧ ∀ i ∈ a, (i:ℝ) < 1 / ε}, ∀ J c,
      joinedDisk (X n).1.2 = some J → fanFrom J (X n).2 none a = some c → 0 < c.disk.filling.1 ∧
        Numbers Φ ε (X n).1.1 (seeded J (X n).2) c z a (a.length < d) ∧
        |areaUnit (X n).1.1 * diskVolume c.disk.filling.2 - Φ.size z a ^ 2 * (T.disk (Φ.node z a)).totalArea| < ε := by
    refine (finite_addresses d (1 / ε)).eventually_all.2 fun a ha => ?_
    filter_upwards [perimeter_pos hR hN ha.1, hN a ha.1 ε hε, hX.2.2.1 a ha.1 ε hε]
      with n h1 ⟨J, hJ, c, hc, h2⟩ ⟨J', hJ', c', hc', h3⟩ J₀ c₀ hJ₀ hc₀
    obtain rfl := Option.some.inj (hJ₀.symm.trans hJ)
    obtain rfl := Option.some.inj (hJ₀.symm.trans hJ')
    obtain rfl := Option.some.inj (hc₀.symm.trans hc)
    obtain rfl := Option.some.inj (hc₀.symm.trans hc')
    exact ⟨h1 _ _ hJ₀ hc₀, h2, h3⟩
  filter_upwards [root_good' hcap hmap hlifts hhome hnear hS hRi hD hM hX hd _ hε3, hall] with n ⟨F, hF, hf⟩ h1
  refine ⟨F, hF, ?_, fun a ha hl => ?_, fun a ha hl m hm => ?_⟩
  · have := P492.spatialNear_mono (show ε / 3 ≤ ε by linarith) hf.fine.space
    rwa [below_nil] at this
  · obtain ⟨c, hc, g, hg, S⟩ := hf.fine.sits a ha fun i hi => (hl i hi).trans_le hle
    obtain ⟨hp, h2, h3⟩ := h1 a ⟨ha, hl⟩ F.cap c hF hc
    refine ⟨c, hc, callerNear_of_numbers h2 h3 fun u hu => ?_⟩
    by_cases h0 : a = []
    · subst h0
      obtain ⟨v, hv, h4⟩ := cell_closed hcap c.disk hp S.emb hg hu
      exact ⟨v, hv, by rw [← h4]; exact (dist_self _).trans_lt hε⟩
    · obtain ⟨v, hv, h4⟩ := whole_cell hcap c.disk hp hg hε3 S h0 hu
      exact ⟨v, hv, h4.trans_eq (by ring)⟩
  · obtain ⟨c, hc, g, hg, -⟩ := hf.fine.sits a ha.le fun i hi => (hl i hi).trans_le hle
    obtain ⟨c', hc', h2⟩ := hf.held a ha (fun i hi => (hl i hi).trans_le hle) m (hm.trans_le hle)
    obtain rfl := Option.some.inj (hc.symm.trans hc')
    refine ⟨c, hc, fun B hB => ?_⟩
    obtain ⟨h3, h4⟩ := h2 B hB
    have hp : ∀ p ∈ ⋃ d ∈ B, sideCell (ST1.representative F.cap.sample.1) d, ∃ β, F.cap.interior.dart β ∈ B ∧ p ∈ dartCell F.cap β := by
      intro p hp
      obtain ⟨d, hd, hp⟩ := mem_iUnion₂.1 hp
      obtain ⟨γ, rfl⟩ := h3 hd
      rw [← hg γ] at hd hp
      exact ⟨g γ, hd, (Set.ext_iff.1 (sideCell_dart F.cap (g γ)) p).1 hp⟩
    rintro _ ⟨p, hp1, rfl⟩ _ ⟨p', hp2, rfl⟩
    obtain ⟨β, b1, b2⟩ := hp p hp1
    obtain ⟨β', b3, b4⟩ := hp p' hp2
    exact h4 β β' b1 b3 _ (mem_image_of_mem _ b2) _ (mem_image_of_mem _ b4)

#print axioms near_with
end CriticalFK.P1172
