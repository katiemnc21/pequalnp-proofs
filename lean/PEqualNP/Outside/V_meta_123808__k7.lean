import Mathlib
import PEqualNP.Defs
import PEqualNP.Defs.MetaComplexity
import PEqualNP.Defs.NestedCoverCircuit
import PEqualNP.Defs.Represents

namespace PEqualNP.Outside.V_meta_123808__k7

section Live

variable {α : Type} [DecidableEq α]

def build (ops : α → α → Finset α) (goal : α) : ℕ → Finset α → Prop
  | 0, available => goal ∈ available
  | k + 1, available => build ops goal k available ∨
    ∃ a ∈ available, ∃ b ∈ available, a ≠ b ∧
      ∃ z ∈ ops a b, build ops goal k (insert z available)

def live (ops : α → α → Finset α) (goal : α) : ℕ → Finset α → Prop
  | 0, s => s = {goal}
  | k + 1, s => live ops goal k s ∨
    ∃ a ∈ s, ∃ b ∈ s, a ≠ b ∧ ∃ z ∈ ops a b, z ∉ s ∧
      ∃ rest : Finset α, s = insert a (insert b rest) ∧ live ops goal k (insert z rest)

theorem compress {ops : α → α → Finset α} {goal : α} {k : ℕ} {available : Finset α}
    (h : build ops goal k available) : ∃ s ⊆ available, live ops goal k s := by
  induction k generalizing available with
  | zero =>
    exact ⟨{goal}, Finset.singleton_subset_iff.mpr h, rfl⟩
  | succ k ih =>
    rcases h with skip | ⟨a, ha, b, hb, hab, z, hz, tail⟩
    · obtain ⟨s, hs, hrun⟩ := ih skip
      exact ⟨s, hs, Or.inl hrun⟩
    · obtain ⟨t, ht, hrun⟩ := ih tail
      by_cases sub : t ⊆ available
      · exact ⟨t, sub, Or.inl hrun⟩
      · have hzmem : z ∈ t := by
          by_contra hn
          apply sub
          intro u hu
          rcases Finset.mem_insert.mp (ht hu) with rfl | ok
          · exact False.elim (hn hu)
          · exact ok
        have hzout : z ∉ available := by
          intro hh
          exact sub ((Finset.insert_eq_of_mem hh) ▸ ht)
        let rest := t.erase z
        have hrest : rest ⊆ available := by
          intro u hu
          have hu' := Finset.mem_erase.mp hu
          exact (Finset.mem_insert.mp (ht hu'.2)).resolve_left hu'.1
        let s := insert a (insert b rest)
        have hs : s ⊆ available := Finset.insert_subset ha (Finset.insert_subset hb hrest)
        refine ⟨s, hs, Or.inr ⟨a, by simp [s], b, by simp [s], hab, z, hz,
          fun h => hzout (hs h), rest, rfl, ?_⟩⟩
        simpa [rest, Finset.insert_erase hzmem] using hrun

theorem live_card {ops : α → α → Finset α} {goal : α} {k : ℕ} {s : Finset α}
    (h : live ops goal k s) : s.card ≤ k + 1 := by
  induction k generalizing s with
  | zero => change s = {goal} at h; simp [h]
  | succ k ih =>
    rcases h with skip | ⟨a, ha, b, hb, hab, z, hz, hout, rest, rfl, tail⟩
    · exact (ih skip).trans (by omega)
    · have hzrest : z ∉ rest := fun hm => hout (by simp [hm])
      have htail := ih tail
      rw [Finset.card_insert_of_notMem hzrest] at htail
      have h₁ := Finset.card_insert_le a (insert b rest)
      have h₂ := Finset.card_insert_le b rest
      omega

theorem live_separates {ops : α → α → Finset α} {goal : α} (D : α → Prop)
    (hd : D goal) (hops : ∀ a b, ∀ z ∈ ops a b, D z → D a ∨ D b)
    {k : ℕ} {s : Finset α} (h : live ops goal k s) : ∃ w ∈ s, D w := by
  induction k generalizing s with
  | zero => change s = {goal} at h; exact ⟨goal, by simp [h], hd⟩
  | succ k ih =>
    rcases h with skip | ⟨a, ha, b, hb, hab, z, hz, hout, rest, rfl, tail⟩
    · exact ih skip
    · obtain ⟨w, hw, hD⟩ := ih tail
      rcases Finset.mem_insert.mp hw with rfl | hw
      · rcases hops a b w hz hD with h | h
        · exact ⟨a, ha, h⟩
        · exact ⟨b, hb, h⟩
      · exact ⟨w, by simp [hw], hD⟩

theorem first_live {ops : α → α → Finset α} {goal : α} {k : ℕ} {s : Finset α}
    (h : live ops goal (k + 1) s) :
    s = {goal} ∨
    ∃ a ∈ s, ∃ b ∈ s, a ≠ b ∧ ∃ z ∈ ops a b, z ∉ s ∧
      ∃ rest : Finset α, s = insert a (insert b rest) ∧ live ops goal k (insert z rest) := by
  induction k with
  | zero => exact h
  | succ k ih =>
    rcases h with skip | step
    · rcases ih skip with done | ⟨a, ha, b, hb, hab, z, hz, hn, r, hs, tail⟩
      · exact .inl done
      · exact .inr ⟨a, ha, b, hb, hab, z, hz, hn, r, hs, Or.inl tail⟩
    · exact .inr step

end Live

abbrev W := BitVec 256

def ops (x y : W) : List W := [x &&& y, x ||| y, ~~~x, ~~~y, 0, ~~~0]
def sep (x : W) : BitVec 128 := ((x >>> 128) ^^^ x).setWidth 128
def cuts (ws : List W) : BitVec 128 := ws.foldr (fun w v => sep w ||| v) 0
def goal : W := (-1 : BitVec 128) ++ (0 : BitVec 128)
def singles {α : Type} : List α → List (α × List α)
  | [] => []
  | a :: rest => (a, rest) :: (singles rest).map (fun (b, bs) => (b, a :: bs))

def pairs {α : Type} : List α → List (α × α × List α)
  | [] => []
  | a :: rest => (singles rest).map (fun (b, bs) => (a, b, bs)) ++
      (pairs rest).map (fun (b, c, bs) => (b, c, a :: bs))

theorem pick_one {α : Type} {a : α} {ws : List α} (h : a ∈ ws) :
    ∃ rest, (a, rest) ∈ singles ws ∧ ws.Perm (a :: rest) := by
  induction ws with
  | nil => simp at h
  | cons x xs ih =>
    rcases List.mem_cons.mp h with e | h
    · subst x; exact ⟨xs, by simp [singles], .refl _⟩
    · obtain ⟨rest, hm, hp⟩ := ih h
      refine ⟨x :: rest, List.mem_cons_of_mem _ (List.mem_map.mpr ⟨(a, rest), hm, rfl⟩), ?_⟩
      exact (hp.cons x).trans (.swap _ _ _)

theorem pick_two {α : Type} {a b : α} {ws : List α} (ha : a ∈ ws) (hb : b ∈ ws) (hne : a ≠ b) :
    ∃ rest, ((a, b, rest) ∈ pairs ws ∨ (b, a, rest) ∈ pairs ws) ∧
      ws.Perm (a :: b :: rest) := by
  induction ws with
  | nil => simp at ha
  | cons x xs ih =>
    rcases List.mem_cons.mp ha with h | ha
    · subst x
      obtain ⟨r, hm, hp⟩ := pick_one ((List.mem_cons.mp hb).resolve_left (Ne.symm hne))
      exact ⟨r, .inl (List.mem_append_left _ (List.mem_map.mpr ⟨(b, r), hm, rfl⟩)), hp.cons a⟩
    · rcases List.mem_cons.mp hb with h | hb
      · subst x
        obtain ⟨r, hm, hp⟩ := pick_one (ws := xs) (a := a) (by assumption)
        exact ⟨r, .inr (List.mem_append_left _ (List.mem_map.mpr ⟨(a, r), hm, rfl⟩)),
          (hp.cons b).trans (.swap _ _ _)⟩
      · obtain ⟨r, hm, hp⟩ := ih ha hb
        refine ⟨x :: r, ?_,
          (hp.cons x).trans ((List.Perm.swap _ _ _).trans ((List.Perm.swap _ _ _).cons a))⟩
        rcases hm with hm | hm
        · exact .inl (List.mem_append_right _ (List.mem_map.mpr ⟨(a, b, r), hm, rfl⟩))
        · exact .inr (List.mem_append_right _ (List.mem_map.mpr ⟨(b, a, r), hm, rfl⟩))

abbrev basicOps (a b : W) : Finset W := (ops a b).toFinset

def differs (i : Fin 128) (w : W) : Prop :=
  w.getLsbD (128+i.val) ≠ w.getLsbD i.val

theorem ops_differs (i : Fin 128) (a b : W) (z : W) (hz : z ∈ basicOps a b)
    (hd : differs i z) : differs i a ∨ differs i b := by
  simp only [basicOps, ops, List.mem_toFinset, List.mem_cons, List.not_mem_nil, or_false] at hz
  by_contra! fail
  obtain ⟨ha,hb⟩ := fail
  apply hd
  unfold differs at ha hb
  simp only [not_not] at ha hb
  have hi : 128+i.val < 256 := by omega
  have hi' : i.val < 256 := by omega
  rcases hz with rfl | rfl | rfl | rfl | rfl | rfl <;>
    (try simp only [BitVec.getLsbD_and, BitVec.getLsbD_or, BitVec.getLsbD_not, hi, hi', decide_true,
        Bool.true_and, ha, hb]) <;>
    simp

theorem cuts_spec (ws : List W) (i : Fin 128) :
    (cuts ws).getLsbD i.val = true ↔ ∃ w ∈ ws, differs i w := by
  induction ws with
  | nil => simp [cuts]
  | cons a rest ih =>
    change (sep a ||| cuts rest).getLsbD i.val = true ↔ _
    rw [BitVec.getLsbD_or, Bool.or_eq_true, ih]
    have bx (p q : Bool) : Bool.xor p q = true ↔ p ≠ q := by cases p <;> cases q <;> decide
    simp [sep, i.isLt, differs, Nat.add_comm, bx]

theorem cuts_full {g : W} (hg : g = goal ∨ g = ~~~goal) {k : ℕ} {ws : List W}
    (h : live basicOps g k ws.toFinset) : cuts ws = -1 := by
  have hd : ∀ i, differs i g := by rcases hg with rfl | rfl <;> unfold differs <;> decide +kernel
  apply BitVec.eq_of_getElem_eq
  intro j hj
  have hw := live_separates (differs ⟨j, hj⟩) (hd ⟨j,hj⟩) (ops_differs ⟨j, hj⟩) h
  have hbit := (cuts_spec ws ⟨j, hj⟩).mpr (by simpa using hw)
  change (cuts ws)[j] = (BitVec.allOnes 128)[j]
  rw [BitVec.getElem_allOnes]
  simpa only [BitVec.getLsbD_eq_getElem hj] using hbit

theorem ops_swap (a b : W) : basicOps a b = basicOps b a := by
  ext z
  simp only [basicOps, ops, List.mem_toFinset, List.mem_cons, List.not_mem_nil, or_false]
  rw [BitVec.and_comm a b, BitVec.or_comm a b]
  tauto

def keepChoices (a b : W) (r : List W) : List (List W) := [r, a :: r, b :: r, a :: b :: r]

theorem recover_kept {ws r : List W} {a b : W} {needed : Finset W}
    (hp : ws.Perm (a :: b :: r)) (hn : ws.Nodup)
    (hs : ws.toFinset = insert a (insert b needed)) :
    ∃ kept ∈ keepChoices a b r, kept.Nodup ∧ kept.toFinset = needed := by
  have habr := hp.nodup_iff.mp hn
  have hbase : ws.toFinset = insert a (insert b r.toFinset) := by
    ext v
    simp [hp.mem_iff]
  have henne : ∀ v, v ∈ r ↔ v ∈ needed ∧ v ≠ a ∧ v ≠ b := by
    intro v
    have he : (v ∈ insert a (insert b r.toFinset)) ↔ v ∈ insert a (insert b needed) := by
      rw [← hbase, ← hs]
    simp only [Finset.mem_insert, List.mem_toFinset] at he
    simp only [List.nodup_cons, List.mem_cons, not_or] at habr
    grind
  by_cases ha : a ∈ needed <;> by_cases hb : b ∈ needed
  · refine ⟨a :: b :: r, by simp [keepChoices], habr, ?_⟩
    ext v; simp [henne]; grind
  · refine ⟨a :: r, by simp [keepChoices], ?_, ?_⟩
    · simp_all [List.nodup_cons]
    · ext v; simp [henne]; grind
  · refine ⟨b :: r, by simp [keepChoices], (List.nodup_cons.mp habr).2, ?_⟩
    ext v; simp [henne]; grind
  · refine ⟨r, by simp [keepChoices], (List.nodup_cons.mp (List.nodup_cons.mp habr).2).2, ?_⟩
    ext v; simp [henne]; grind

theorem singleton_list {goal : W} {ws : List W} (hn : ws.Nodup) (hs : ws.toFinset = {goal}) : ws = [goal] := by
  have hc := List.toFinset_card_of_nodup hn
  rw [hs] at hc
  cases ws with
  | nil => simp at hc
  | cons w ws =>
    cases ws with
    | nil => simpa using hs
    | cons => simp at hc

def dispatch (extra : ℕ) (next : ℕ → List W → Bool) (a b : W) (r : List W) : Bool :=
  let base := cuts r
  (ops a b).any fun w =>
    let v := sep w ||| base
    ((v == -1) && next extra (w :: r)) ||
    ((extra != 0) && (((v ||| sep a == -1) && next (extra - 1) (w :: a :: r)) ||
                       ((v ||| sep b == -1) && next (extra - 1) (w :: b :: r)))) ||
    ((extra ≥ 2) && (v ||| sep a ||| sep b == -1) && next (extra - 2) (w :: a :: b :: r))

def optimized : ℕ → ℕ → List W → Bool
  | 0, _, ws => (ws == [goal] || ws == [~~~goal])
  | k + 1, extra, ws => (ws == [goal] || ws == [~~~goal]) ||
    (pairs ws).any (fun (a, b, r) => dispatch extra (optimized k) a b r)

theorem dispatch_complete {k extra : ℕ} {a b z : W} {r kept : List W}
    (next : ℕ → List W → Bool)
    (hz : z ∈ basicOps a b) (hk : kept ∈ keepChoices a b r)
    (he : extra + r.length = k) (hn : kept.length ≤ k)
    (hc : cuts (z :: kept) = -1) (ht : next (k - kept.length) (z :: kept) = true) :
    dispatch extra next a b r = true := by
  apply List.any_eq_true.mpr
  refine ⟨z, List.mem_toFinset.mp hz, ?_⟩
  simp [keepChoices] at hk
  rcases hk with rfl | rfl | rfl | rfl <;>
    simp only [cuts, List.foldr_cons] at hc ⊢ <;>
    (try simp only [List.length_cons] at *) <;>
    simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq, bne_iff_ne]
  · left; left; exact ⟨hc, by convert ht using 2; omega⟩
  · left; right; exact ⟨by omega, .inl ⟨by convert hc using 1; ac_rfl, by convert ht using 2; omega⟩⟩
  · left; right; exact ⟨by omega, .inr ⟨by convert hc using 1; ac_rfl, by convert ht using 2; omega⟩⟩
  · right; exact ⟨⟨by omega, by convert hc using 1; ac_rfl⟩, by convert ht using 2; omega⟩

theorem optimized_complete {g : W} (hg : g = goal ∨ g = ~~~goal) (n : ℕ) (ws : List W) (extra : ℕ) (hn : ws.Nodup)
    (room : extra + ws.length = n + 1) (h : live basicOps g n ws.toFinset) :
    optimized n extra ws = true := by
  induction n generalizing ws extra with
  | zero => rcases hg with rfl | rfl <;> simp [optimized, singleton_list hn h]
  | succ k ih =>
    rcases first_live h with done | ⟨a, ha, b, hb, hab, z, hz, hout, needed, hs, tail⟩
    · rcases hg with rfl | rfl <;> simp [optimized, singleton_list hn done]
    · obtain ⟨r, hm, hp⟩ := pick_two (List.mem_toFinset.mp ha) (List.mem_toFinset.mp hb) hab
      have go {a b : W} (perm : ws.Perm (a :: b :: r))
          (hset : ws.toFinset = insert a (insert b needed)) (hop : z ∈ basicOps a b) :
          dispatch extra (optimized k) a b r = true := by
        obtain ⟨kept, hk, hnk, hfin⟩ := recover_kept perm hn hset
        have hznew : z ∉ kept := by
          intro hu
          apply hout
          rw [hset]
          exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (hfin ▸ (List.mem_toFinset.mpr hu)))
        have hnd : (z :: kept).Nodup := List.nodup_cons.mpr ⟨hznew, hnk⟩
        have hl : live basicOps g k (z :: kept).toFinset := by
          simpa [hfin] using tail
        have hc := live_card hl
        rw [List.toFinset_card_of_nodup hnd, List.length_cons] at hc
        have len := perm.length_eq
        simp only [List.length_cons] at len
        apply dispatch_complete (k := k) (extra := extra) (optimized k) hop hk (by omega) (by omega) (cuts_full hg hl)
        apply ih _ _ hnd _ hl
        simp; omega
      simp only [optimized, Bool.or_eq_true, List.any_eq_true]
      right
      rcases hm with direct | swap
      · exact ⟨(a, b, r), direct, go hp hs hz⟩
      · exact ⟨(b, a, r), swap, go (hp.trans (.swap _ _ _)) (by rw [hs, Finset.insert_comm]) (ops_swap a b ▸ hz)⟩

def search (n : ℕ) (inputs : List W) : Bool :=
  inputs.sublists.any fun ws =>
    decide (ws.length ≤ n+1) && (cuts ws == -1) && optimized n (n+1-ws.length) ws

theorem search_complete {g : W} (hg : g = goal ∨ g = ~~~goal) (n : ℕ) (inputs : List W)
    (hn : inputs.Nodup) (h : build basicOps g n inputs.toFinset) : search n inputs = true := by
  classical
  obtain ⟨s,hs,hl⟩ := compress h
  let ws := inputs.filter (· ∈ s)
  have eq : ws.toFinset = s := by
    ext w
    simp only [ws, List.mem_toFinset, List.mem_filter, decide_eq_true_eq, and_iff_right_iff_imp]
    exact fun hw => List.mem_toFinset.mp (hs hw)
  have hnd : ws.Nodup := hn.filter _
  have hl' : live basicOps g n ws.toFinset := eq.symm ▸ hl
  have sz := live_card hl'
  rw [List.toFinset_card_of_nodup hnd] at sz
  exact List.any_eq_true.mpr ⟨ws,List.mem_sublists.mpr (List.filter_sublist ..),
    by simp [sz, cuts_full hg hl', optimized_complete hg n ws _ hnd (by omega : n+1-ws.length+ws.length=n+1) hl']⟩


open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

private def bit (k : Fin 256) (z : W) : Bool := z[k.val]
private def step (w : List Bool) (g : Gate) : List Bool :=
  w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)]

private theorem read_bit (w : List W) (i : ℕ) (k : Fin 256) :
    (w.map (bit k)).getD i false = bit k (w.getD i 0) := by
  by_cases h : i < w.length
  · simp [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_eq_getElem h]
  · simp [List.getD_eq_getElem?_getD, List.getElem?_map,
      List.getElem?_eq_none (Nat.le_of_not_gt h), bit]

def legal (g : Gate) : Prop := (g.op = .and ∨ g.op = .or ∨ g.op = .not) ∧ g.inputs.length ≤ 2

def action (w : List W) (g : Gate) : W := match g.op with
  | .not => ~~~(g.inputs.head?.map (fun i => w.getD i 0)).getD 0
  | .and => (g.inputs.map fun i => w.getD i 0).foldr (· &&& ·) (~~~0)
  | .or => (g.inputs.map fun i => w.getD i 0).foldr (· ||| ·) 0
  | _ => 0

set_option maxRecDepth 5000 in
theorem action_spec (w : List W) (g : Gate) (hg : legal g) (k : Fin 256) :
    step (w.map (bit k)) g = (w ++ [action w g]).map (bit k) := by
  obtain ⟨op,args⟩ := g
  obtain ⟨hop,cap⟩ := hg
  change op = .and ∨ op = .or ∨ op = .not at hop
  change args.length ≤ 2 at cap
  rcases args with _|⟨i,_|⟨j,_|⟨u,tail⟩⟩⟩ <;> simp at cap
  all_goals have bit0 : (0 : W)[k.val] = false := by change (0#256)[k.val] = false; simp
  all_goals rcases hop with rfl|rfl|rfl <;>
    simp only [step, List.map_cons,List.map_nil,read_bit,List.map_append] <;>
    simp only [action, GateOp.eval, List.foldr_cons,List.foldr_nil,List.head?_cons,List.head?_nil,
      List.headD_cons,List.headD_nil,Option.map_some,Option.map_none,Option.getD_some,Option.getD_none,
      List.all_cons,List.all_nil,List.any_cons,List.any_nil,List.map_cons,List.map_nil,id_eq,
      Bool.and_true,Bool.or_false, bit,BitVec.getElem_and,BitVec.getElem_or,BitVec.getElem_not,
      bit0,Bool.not_false]


theorem read_mem {av : Finset W} {w : List W} (hw : ∀ u ∈ w, u ∈ av) {i : ℕ} (h : i < w.length) :
    w.getD i 0 ∈ av :=
  hw _ (by simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h])

theorem other {av : Finset W} {p q : W} (hp : p ∈ av) (hq : q ∈ av) (hpq : p ≠ q) (a : W) :
    ∃ b ∈ av, a ≠ b := by
  by_cases h : a = p
  · exact ⟨q, hq, h ▸ hpq⟩
  · exact ⟨p, hp, h⟩

theorem gate_step (w : List W) (av : Finset W) (hw : ∀ u ∈ w, u ∈ av)
    (p q : W) (hp : p ∈ av) (hq : q ∈ av) (hpq : p ≠ q) (g : Gate) (hg : legal g)
    (hr : ∀ i ∈ g.inputs, i < w.length) :
    action w g ∈ av ∨ ∃ a ∈ av, ∃ b ∈ av, a ≠ b ∧ action w g ∈ basicOps a b := by
  obtain ⟨op,args⟩ := g
  obtain ⟨hop,cap⟩ := hg
  change op = .and ∨ op = .or ∨ op = .not at hop
  change args.length ≤ 2 at cap
  have ones : ∃ a ∈ av, ∃ b ∈ av, a ≠ b ∧ ~~~(0 : W) ∈ basicOps a b :=
    ⟨p, hp, q, hq, hpq, by simp [basicOps, ops]⟩
  have zero : ∃ a ∈ av, ∃ b ∈ av, a ≠ b ∧ (0 : W) ∈ basicOps a b :=
    ⟨p, hp, q, hq, hpq, by simp [basicOps, ops]⟩
  have neg : ∀ a ∈ av, ∃ a' ∈ av, ∃ b ∈ av, a' ≠ b ∧ ~~~a ∈ basicOps a' b := by
    intro a ha
    obtain ⟨b, hb, ne⟩ := other hp hq hpq a
    exact ⟨a, ha, b, hb, ne, by simp [basicOps, ops]⟩
  have conj : ∀ a ∈ av, ∀ b ∈ av,
      a &&& b ∈ av ∨ ∃ a' ∈ av, ∃ b' ∈ av, a' ≠ b' ∧ a &&& b ∈ basicOps a' b' := by
    intro a ha b hb
    by_cases h : a = b
    · subst h; left; rw [BitVec.and_self]; exact ha
    · right; exact ⟨a, ha, b, hb, h, by simp [basicOps, ops]⟩
  have disj : ∀ a ∈ av, ∀ b ∈ av,
      a ||| b ∈ av ∨ ∃ a' ∈ av, ∃ b' ∈ av, a' ≠ b' ∧ a ||| b ∈ basicOps a' b' := by
    intro a ha b hb
    by_cases h : a = b
    · subst h; left; rw [BitVec.or_self]; exact ha
    · right; exact ⟨a, ha, b, hb, h, by simp [basicOps, ops]⟩
  rcases args with _|⟨i,_|⟨j,_|⟨u,tail⟩⟩⟩
  · rcases hop with rfl|rfl|rfl
    · exact .inr ones
    · exact .inr zero
    · exact .inr ones
  · have hi := read_mem hw (hr i (by simp))
    rcases hop with rfl|rfl|rfl
    · have e : action w ⟨.and, [i]⟩ = w.getD i 0 := BitVec.and_allOnes
      rw [e]; exact .inl hi
    · have e : action w ⟨.or, [i]⟩ = w.getD i 0 := BitVec.or_zero
      rw [e]; exact .inl hi
    · exact .inr (neg _ hi)
  · have hi := read_mem hw (hr i (by simp))
    have hj := read_mem hw (hr j (by simp))
    rcases hop with rfl|rfl|rfl
    · have e : action w ⟨.and, [i, j]⟩ = w.getD i 0 &&& w.getD j 0 :=
        congrArg (w.getD i 0 &&& ·) BitVec.and_allOnes
      rw [e]; exact conj _ hi _ hj
    · have e : action w ⟨.or, [i, j]⟩ = w.getD i 0 ||| w.getD j 0 :=
        congrArg (w.getD i 0 ||| ·) BitVec.or_zero
      rw [e]; exact disj _ hi _ hj
    · exact .inr (neg _ hi)
  · exfalso
    simp only [List.length_cons] at cap
    omega

set_option maxRecDepth 4000 in
theorem compile (gs : List Gate) (out : ℕ) (hg : ∀ g ∈ gs, legal g)
    (w : List W) (av : Finset W) (hw : ∀ u ∈ w, u ∈ av)
    (p q : W) (hp : p ∈ av) (hq : q ∈ av) (hpq : p ≠ q)
    (hr : ∀ j < gs.length, ∀ i ∈ (gs.getD j ⟨GateOp.or, []⟩).inputs, i < w.length + j)
    (he : ∀ k, (gs.foldl step (w.map (bit k))).getD out false = bit k (~~~goal)) :
    build basicOps (~~~goal) gs.length av := by
  induction gs generalizing w av with
  | nil =>
    have hv : w.getD out 0 = ~~~goal := by
      apply BitVec.eq_of_getElem_eq
      intro i hi
      simpa only [List.foldl_nil, read_bit, bit] using he ⟨i,hi⟩
    by_cases h : out < w.length
    · exact hv ▸ read_mem hw h
    · rw [List.getD_eq_default _ _ (Nat.le_of_not_gt h)] at hv
      exact False.elim ((by decide : ~~~goal ≠ (0 : W)) hv.symm)
  | cons g gs ih =>
    let z := action w g
    have stepOK := action_spec w g (hg g (by simp))
    have nextEval : ∀ k, (gs.foldl step ((w ++ [z]).map (bit k))).getD out false = bit k (~~~goal) := by
      intro k; simpa only [List.foldl_cons, stepOK] using he k
    have hr0 : ∀ i ∈ g.inputs, i < w.length := by
      intro i hi
      have := hr 0 (by simp) i (by simpa using hi)
      simpa using this
    have hr' : ∀ j < gs.length, ∀ i ∈ (gs.getD j ⟨GateOp.or, []⟩).inputs, i < (w ++ [z]).length + j := by
      intro j hj i hi
      have := hr (j + 1) (by simp; omega) i (by simpa using hi)
      simp only [List.length_append, List.length_singleton]
      omega
    have cont (A : Finset W) (hold : ∀ u ∈ w, u ∈ A) (new : z ∈ A) (hpA : p ∈ A) (hqA : q ∈ A) :=
      ih (fun t ht => hg t (by simp [ht])) (w ++ [z]) A (by
        intro u hu
        rcases List.mem_append.mp hu with hu|hu
        · exact hold u hu
        · exact (List.mem_singleton.mp hu) ▸ new) hpA hqA hr' nextEval
    rcases gate_step w av hw p q hp hq hpq g (hg g (by simp)) hr0 with old | ⟨a, ha, b, hb, ne, hz⟩
    · exact Or.inl (cont av hw old hp hq)
    · exact Or.inr ⟨a, ha, b, hb, ne, z, hz,
        cont (insert z av) (fun u hu => Finset.mem_insert_of_mem (hw u hu)) (Finset.mem_insert_self _ _)
          (Finset.mem_insert_of_mem hp) (Finset.mem_insert_of_mem hq)⟩

def table (i : Fin 5) (j : Fin 5) : Bool := Nat.testBit 15829025 (5 * i.val + j.val)

theorem bound_from_search (d : ℕ) (inputs : List W) (width : inputs.length = 10)
    (nd : inputs.Nodup) (p q : W) (hp : p ∈ inputs) (hq : q ∈ inputs) (hpq : p ≠ q)
    (reject : search d inputs = false)
    (sample : ∀ k : Fin 256, ∃ u v : Fin 5,
      inputs.map (bit k) = PEqualNP.Represents.oneEach u v ∧ table u v = (~~~goal)[k.val])
    (C : Circuit) (hg : ∀ g ∈ C.gates, legal g)
    (hrb : PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C)
    (he : PEqualNP.Represents.Represents table C) :
    d < C.gates.length := by
  by_contra! low
  have evaluate (k : Fin 256) :
      (C.gates.foldl step (inputs.map (bit k))).getD C.output false = bit k (~~~goal) := by
    obtain ⟨u, v, hin, hval⟩ := sample k
    change Circuit.eval C (inputs.map (bit k)) = bit k (~~~goal)
    rw [hin, he u v]
    exact hval
  have run := compile C.gates C.output hg inputs inputs.toFinset
    (fun u hu => List.mem_toFinset.mpr hu) p q (List.mem_toFinset.mpr hp) (List.mem_toFinset.mpr hq) hpq
    (by intro j hj i hi; rw [width]; exact hrb j hj i hi) evaluate
  have lift {a b : ℕ} (h : a ≤ b) (hr : build basicOps (~~~goal) a inputs.toFinset) :
      build basicOps (~~~goal) b inputs.toFinset := by
    induction h with
    | refl => exact hr
    | step _ ih => exact Or.inl ih
  exact Bool.noConfusion (reject.symm.trans (search_complete (.inr rfl) d inputs nd (lift low run)))

def rows : List W :=
  [(0x1c00e00780700f01#64 ++ 0xc07800084810040f#64 ++ 0x0000000000000000#64 ++ 0x0007ff000000001f#64 : BitVec 256),
   (0xe00700780380f00e#64 ++ 0x00000f10902009e0#64 ++ 0x0000000000000000#64 ++ 0x3ff80000000003e0#64 : BitVec 256),
   (0x007803803c070000#64 ++ 0x038070210201f210#64 ++ 0x00000000000000ff#64 ++ 0xc00000000000fc00#64 : BitVec 256),
   (0x03801c0000000070#64 ++ 0x1c03804201ce0000#64 ++ 0x000000007fffff00#64 ++ 0x0000000001ff0000#64 : BitVec 256),
   (0x0000000040080080#64 ++ 0x2004008424000000#64 ++ 0xffffffff80000000#64 ++ 0x000000fffe000000#64 : BitVec 256),
   (0x0008000004000000#64 ++ 0x0000000002011210#64 ++ 0x00001fff800fff00#64 ++ 0x3fffff00060f03ff#64 : BitVec 256),
   (0x2400000880001100#64 ++ 0x0008010018300c21#64 ++ 0x03ffe0007ff000ff#64 ++ 0xc000000039f0fc00#64 : BitVec 256),
   (0x0091249108912212#64 ++ 0x44909203c0422042#64 ++ 0xfc00000000000000#64 ++ 0x00000007c0000000#64 : BitVec 256),
   (0x4922492211224424#64 ++ 0x8921247800844084#64 ++ 0x0000000000000000#64 ++ 0x000000f800000000#64 : BitVec 256),
   (0x92449244624c88c9#64 ++ 0x3246488425088108#64 ++ 0x0000000000000000#64 ++ 0x0000000000000000#64 : BitVec 256)]

def witness : Circuit :=
  ⟨[⟨.or, [2, 3]⟩, ⟨.and, [10, 6]⟩, ⟨.or, [2, 9]⟩, ⟨.not, [12]⟩, ⟨.or, [4, 5]⟩, ⟨.and, [14, 13]⟩, ⟨.or, [15, 11]⟩], 16⟩

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem reject : search 6 rows = false := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem witness_ok : PEqualNP.Represents.Represents table witness := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem sample_ok : ∀ k : Fin 256, ∃ u v : Fin 5,
    rows.map (bit k) = PEqualNP.Represents.oneEach u v ∧ table u v = (~~~goal)[k.val] := by
  decide +kernel

theorem witness_back : PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 witness := by
  decide

theorem lowerV (C : Circuit) (h1 : PEqualNP.MetaComplexity.FanInTwo C)
    (h2 : PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C)
    (h3 : PEqualNP.Represents.Represents table C) : 7 ≤ C.size :=
  bound_from_search 6 rows rfl (by decide) (0x1c00e00780700f01#64 ++ 0xc07800084810040f#64 ++ 0x0000000000000000#64 ++ 0x0007ff000000001f#64 : BitVec 256) (0xe00700780380f00e#64 ++ 0x00000f10902009e0#64 ++ 0x0000000000000000#64 ++ 0x3ff80000000003e0#64 : BitVec 256)
    (by decide) (by decide) (by decide) reject sample_ok C h1 h2 h3

theorem upperV : ∃ C : Circuit, PEqualNP.MetaComplexity.FanInTwo C ∧
    PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧ C.size ≤ 7 ∧
    PEqualNP.Represents.Represents table C :=
  ⟨witness, by simp [PEqualNP.MetaComplexity.FanInTwo, witness], witness_back, by decide, witness_ok⟩

end PEqualNP.Outside.V_meta_123808__k7

theorem PEqualNP.Outside.V_meta_123808__k7 : ((∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 7 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 15829025 (5 * i.val + j.val)) C) ∧
(∀ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C →
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C →
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 15829025 (5 * i.val + j.val)) C →
  7 ≤ C.size)) := by
  exact ⟨PEqualNP.Outside.V_meta_123808__k7.upperV, PEqualNP.Outside.V_meta_123808__k7.lowerV⟩

