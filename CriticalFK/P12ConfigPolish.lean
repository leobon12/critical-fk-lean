import CriticalFK.P12SequenceLift

noncomputable section
set_option autoImplicit false
open Set Filter Topology

namespace CriticalFK.P12
variable {α : Type*} [MetricSpace α] {W : Weight α}

def seqPick (f : Seq W) (m : Config W) (r : ℝ) : Seq W :=
  if h : 0 < r ∧ dist (decode f) m < r then (decode_close f m r h.1 h.2).choose
  else (decode_surjective m).choose

lemma seqPick_spec (f : Seq W) (m : Config W) (r : ℝ) :
    decode (seqPick f m r) = m := by
  unfold seqPick
  split_ifs with h
  · exact (decode_close f m r h.1 h.2).choose_spec.1
  · exact (decode_surjective m).choose_spec

lemma seqPick_close (f : Seq W) (m : Config W) (r : ℝ) (hr : 0 < r)
    (h : dist (decode f) m < r) : dist f (seqPick f m r) ≤ 4 * r := by
  rw [seqPick, dif_pos ⟨hr, h⟩]
  exact (decode_close f m r hr h).choose_spec.2

lemma config_complete [CompleteSpace α] (a₀ : α) (ha₀ : W.w a₀ = 0) :
    CompleteSpace (Config W) := by
  letI := Pointed.complete W a₀ ha₀
  refine Metric.complete_of_convergent_controlled_sequences (fun n => (1 / 2 : ℝ) ^ n)
    (fun n => by positivity) fun c hc => ?_
  let f : ℕ → Seq W := fun n => Nat.rec ((decode_surjective (c 0)).choose)
    (fun n fn => seqPick fn (c (n + 1)) ((1 / 2 : ℝ) ^ n)) n
  have hf (n : ℕ) : decode (f n) = c n := by
    cases n with
    | zero => exact (decode_surjective (c 0)).choose_spec
    | succ n => exact seqPick_spec _ _ _
  have hstep (n : ℕ) : dist (f n) (f (n + 1)) ≤ 4 * (1 / 2 : ℝ) ^ n := by
    apply seqPick_close (f n) _ _ (by positivity)
    rw [hf n]
    exact hc n n (n + 1) le_rfl (Nat.le_succ n)
  have hcs := cauchySeq_of_le_geometric (1 / 2) 4 (by norm_num) hstep
  obtain ⟨F, hF⟩ := cauchySeq_tendsto_of_complete hcs
  exact ⟨decode F, (decode_lipschitz.continuous.tendsto F |>.comp hF).congr hf⟩

lemma config_polish [CompleteSpace α] [SecondCountableTopology α]
    (a₀ : α) (ha₀ : W.w a₀ = 0) : PolishSpace (Config W) := by
  letI := config_complete a₀ ha₀
  letI := config_secondCountable a₀ ha₀
  infer_instance

end CriticalFK.P12
