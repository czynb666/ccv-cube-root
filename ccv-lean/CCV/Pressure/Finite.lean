import CCV.Pressure.Program

namespace CCV.Pressure

open Model

abbrev Wire (d : Nat) := Fin (width d)

private def index (d i : Nat) : Wire d := ⟨i % width d, Nat.mod_lt _ (by unfold width; omega)⟩

private theorem index_val {d i : Nat} (h : i < width d) : (index d i).val = i := Nat.mod_eq_of_lt h

private def reindex (d : Nat) (p : Nat × Nat) : Wire d × Wire d := (index d p.1, index d p.2)

/-- The complete network and its one fixed output contain no numerical parameters. -/
def network (d : Nat) := (program d).map (reindex d)
def target (d : Nat) : Wire d := ⟨output d, by
  have := output_lt d
  unfold width
  unfold treeStart at this
  omega⟩

def gates (d : Nat) := Named.compile Fin.val (network d)
def port (d : Nat) := Named.port (network d) (target d)

def exactValue {K : Type} (d : Nat) (g : Ops K) (r : K) :=
  run g (fun _ => r) (network d) (target d)

private theorem reindex_run {K : Type} (g : Ops K) (d : Nat) (v : Nat → K)
    (ps : Pairs) (h : Legal (width d) ps) :
    run g (fun i : Wire d => v i.val) (ps.map (reindex d)) =
      fun i => run g v ps i.val := by
  induction ps generalizing v with
  | nil => rfl
  | cons p ps ih =>
    obtain ⟨hp,hq,_⟩ := h p (by simp)
    have one : step g (fun i : Wire d => v i.val) (reindex d p) =
        fun i => step g v p i.val := by
      funext i
      simp only [step, reindex, Fin.ext_iff, index_val hp, index_val hq]
    change run g (step g (fun i : Wire d => v i.val) (reindex d p)) (ps.map _) = _
    rw [one]
    exact ih _ (fun q hq => h _ (List.mem_cons_of_mem _ hq))

theorem exactValue_eq {K : Type} (d : Nat) (g : Ops K) (r : K) : exactValue d g r =
    run g (fun _ => r) (program d) (output d) :=
  congrFun (reindex_run g d (fun _ => r) _ (program_legal d)) (target d)

theorem distinct (d : Nat) : ∀ p ∈ network d, p.1 ≠ p.2 := by
  intro p hp
  obtain ⟨q,hq,rfl⟩ := List.mem_map.mp hp
  obtain ⟨ha,hb,hne⟩ := program_legal d q hq
  simpa only [reindex, ne_eq, Fin.ext_iff, index_val ha, index_val hb] using hne

theorem network_length (d : Nat) : (network d).length = size d := by
  rw [network, List.length_map, program_length]

theorem network_count (d : Nat) : Named.count (network d) = size d := by
  rw [← network_length, Named.count]
  apply List.countP_eq_length.mpr
  intro p hp
  exact bne_iff_ne.mpr (distinct d _ hp)

theorem gates_count (d : Nat) : (gates d).countP BGate.isCmp = size d := by
  rw [gates, Named.compile_count, network_count]

theorem gates_length (d : Nat) : (gates d).length = width d + size d := by
  rw [gates, Named.compile_length, network_count]

theorem target_is_last_meet (d : Nat) : port d + 2 = 2 * (gates d).length := by
  let ps := (phases d ++ tree (treeStart d) 4).map (reindex d)
  let q := index d (treeStart d)
  have he : index d (output d) = target d := Fin.ext (index_val (target d).isLt)
  have hne : target d ≠ q := by
    have h := output_lt d
    have e := index_val (d := d) (i := treeStart d) (by unfold width treeStart; omega)
    exact fun eq => Nat.ne_of_lt h ((congrArg Fin.val eq).trans e)
  have hnet : network d = ps ++ [(target d, q)] := by
    rw [network, program, List.map_append, List.map_singleton]
    change ps ++ [(index d (output d), q)] = _
    rw [he]
  rw [port, gates, Named.compile_length, hnet, Named.port_snoc, Named.count_snoc]
  simp only [ite_eq_right hne, ite_true]
  omega

theorem all_true {w : Nat} (ps : List (Fin w × Fin w)) :
    Named.run (fun _ => true) ps = fun _ => true := by
  induction ps using Named.snocInduction with
  | nil => rfl
  | snoc ps p ih => rw [Named.run_snoc, ih]; funext i; simp [Named.step]

theorem boolean_execution (d : Nat) :
    ∃ s : Store Bool, bRun (fun _ => true) (gates d) = some s ∧
      s.time = width d + size d ∧ s.used.Nodup ∧ port d ∉ s.used ∧ s.out (port d) = some true := by
  obtain ⟨s,hr,hm⟩ := Named.simulate (fun _ => true) Fin.val (network d)
  exact ⟨s,hr,by rw [hm.time, network_count],hm.nodup,hm.live _,by
    rw [port, hm.value, all_true]⟩

#print axioms exactValue_eq
#print axioms gates_count
#print axioms target_is_last_meet
#print axioms boolean_execution

end CCV.Pressure
