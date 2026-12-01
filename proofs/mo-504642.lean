import OMAStatements.S_mo_504642

namespace OMA.GliderCover
open OMA.S_mo_504642

structure Vertex where
  a : ℤ
  b : ℤ
  t : ℤ
  row : ZMod 9
  deriving DecidableEq

private theorem vertex_ext {u v : Vertex} (ha : u.a = v.a) (hb : u.b = v.b)
    (ht : u.t = v.t) (hr : u.row = v.row) : u = v := by
  cases u
  cases v
  simp_all

private def height (i : Fin 8) := (directions i).2
private def nextRow (r : ZMod 9) (i : Fin 8) : ZMod 9 :=
  r + ((directions i).1 : ℤ) - ((directions i).2 : ℤ)
private def jump (r : ZMod 9) (i : Fin 8) : ℤ :=
  if r = 8 ∧ i = 6 then 1 else if r = 0 ∧ i = 1 then -1 else 0

private def move (v : Vertex) (i : Fin 8) : Vertex :=
  let j := jump v.row i
  ⟨v.a+j, v.b+v.t*j, v.t+height i, nextRow v.row i⟩

private def N (v : Vertex) := Finset.univ.image (move v)
private theorem adjacent (v : Vertex) (i : Fin 8) : move v i ∈ N v :=
  Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩

private def opposite : Fin 8 → Fin 8 := ![7,6,5,4,3,2,1,0]

private theorem reverse_table : ∀ (r : ZMod 9) (i : Fin 8),
    jump (nextRow r i) (opposite i) = -jump r i ∧
    nextRow (nextRow r i) (opposite i) = r ∧
    height (opposite i) = -height i ∧ height i * jump r i = 0 := by decide

private theorem reverse_move (v : Vertex) (i : Fin 8) : move (move v i) (opposite i) = v := by
  obtain ⟨hj,hr,hh,hz⟩ := reverse_table v.row i
  apply vertex_ext <;> simp only [move, hj, hr, hh] <;> linarith only [hz]

private theorem direction_table : ∀ (r : ZMod 9) (i j : Fin 8),
    height i = height j → nextRow r i = nextRow r j → i = j := by decide

private theorem regular (v : Vertex) : (N v).card = 8 ∧ v ∉ N v := by
  constructor
  · have hinj : Function.Injective (move v) := by
      intro i j h
      apply direction_table v.row i j
      · have ht := congrArg Vertex.t h
        simpa only [move, add_right_inj] using ht
      · exact congrArg Vertex.row h
    rw [N, Finset.card_image_of_injective _ hinj]
    decide
  · intro h
    obtain ⟨i,_,hi⟩ := Finset.mem_image.mp h
    have ht := congrArg Vertex.t hi
    have hr := congrArg Vertex.row hi
    have table : ∀ (r : ZMod 9) (i : Fin 8), height i ≠ 0 ∨ nextRow r i ≠ r := by decide
    rcases table v.row i with hn | hn
    · apply hn
      change v.t + height i = v.t at ht
      omega
    · exact hn hr

private theorem symmetric (u v : Vertex) (h : v ∈ N u) : u ∈ N v := by
  obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp h
  simpa only [reverse_move] using adjacent (move u i) (opposite i)

private abbrev Reach := Relation.EqvGen (fun x y : Vertex => y ∈ N x)
private theorem walk (v : Vertex) (i : Fin 8) : Reach v (move v i) := .rel _ _ (adjacent v i)

private theorem intWalk (f : ℤ → Vertex) (h : ∀ n, Reach (f n) (f (n+1)))
    (n : ℤ) : Reach (f 0) (f n) := by
  apply Int.inductionOn' (motive := fun m => Reach (f 0) (f m)) n 0 (.refl _)
  · intro k _ ih
    exact .trans _ _ _ ih (h k)
  · intro k _ ih
    have hp : Reach (f (k-1)) (f k) := by simpa using h (k-1)
    exact .trans _ _ _ ih (.symm _ _ hp)

private def base (a b : ℤ) : Vertex := ⟨a,b,0,0⟩

private theorem within (a b t : ℤ) (r : ZMod 9) : Reach (base a b) ⟨a,b,t,r⟩ := by
  have vert (n : ℤ) : Reach (⟨a,b,n,0⟩ : Vertex) ⟨a,b,n+1,0⟩ := by
    simpa [move, jump, height, directions, nextRow] using walk (⟨a,b,n,0⟩ : Vertex) 7
  have start := intWalk (fun n => ⟨a,b,n,0⟩) vert t
  have tab : ∀ i : Fin 8, jump (i.val : ZMod 9) 6 = 0 ∧
      nextRow (i.val : ZMod 9) 6 = ((i.val+1 : ℕ) : ZMod 9) := by decide
  have climb (k : ℕ) (hk : k < 9) : Reach (⟨a,b,t,0⟩ : Vertex) ⟨a,b,t,(k : ZMod 9)⟩ := by
    induction k with
    | zero => exact .refl _
    | succ k ih =>
      obtain ⟨hj,hr⟩ := tab ⟨k,by omega⟩
      have step := walk (⟨a,b,t,(k : ZMod 9)⟩ : Vertex) 6
      change jump (k : ZMod 9) 6 = 0 at hj
      change nextRow (k : ZMod 9) 6 = ((k+1 : ℕ) : ZMod 9) at hr
      simpa [move,hj,hr,height,directions] using
        (Relation.EqvGen.trans _ _ _ (ih (by omega)) step)
  exact .trans _ _ _ start (by simpa using climb r.val (ZMod.val_lt r))

private theorem crossing (a b t : ℤ) : Reach (base a b) (base (a+1) (b+t)) := by
  have edge : Reach (⟨a,b,t,8⟩ : Vertex) ⟨a+1,b+t,t,0⟩ := by
    have hr : nextRow 8 6 = 0 := by decide
    simpa [move,jump,hr,height,directions] using walk (⟨a,b,t,8⟩ : Vertex) 6
  exact .trans _ _ _ (within a b t 8) (.trans _ _ _ edge (.symm _ _ (within _ _ t 0)))

private theorem fromOrigin (v : Vertex) : Reach (base 0 0) v := by
  have right (a b : ℤ) : Reach (base a b) (base (a+1) b) := by simpa using crossing a b 0
  have up (a b : ℤ) : Reach (base a b) (base a (b+1)) :=
    .trans _ _ _ (crossing a b 1) (.symm _ _ (right a (b+1)))
  exact .trans _ _ _ (intWalk (fun a => base a 0) (fun a => right a 0) v.a)
    (.trans _ _ _ (intWalk (base v.a) (up v.a) v.b) (within v.a v.b v.t v.row))

private def shift (k x y : ℤ) : Vertex ≃ Vertex where
  toFun v := ⟨v.a+x,v.b+k*v.a+y,v.t+k,v.row⟩
  invFun v := ⟨v.a-x,v.b-k*(v.a-x)-y,v.t-k,v.row⟩
  left_inv v := by
    apply vertex_ext <;> simp
    ring
  right_inv v := by
    apply vertex_ext <;> simp
    ring

private theorem commutes (v : Vertex) (i : Fin 8) (k x y : ℤ) :
    shift k x y (move v i) = move (shift k x y v) i := by
  apply vertex_ext <;> simp only [move,shift,Equiv.coe_fn_mk] <;> ring

private theorem symmetry (k x y : ℤ) : preserves N (shift k x y) := by
  intro v
  ext w
  simp only [N, Finset.mem_map, Finset.mem_image, Finset.mem_univ, true_and,
    Equiv.coe_toEmbedding]
  constructor
  · rintro ⟨_,⟨i,rfl⟩,rfl⟩
    exact ⟨i,(commutes _ _ _ _ _).symm⟩
  · rintro ⟨i,rfl⟩
    exact ⟨_,⟨i,rfl⟩,commutes _ _ _ _ _⟩

private theorem obstruction : obstructingEdge N ⟨0,0,0,8⟩ ⟨1,0,0,0⟩ := by
  unfold obstructingEdge
  decide

private def T := shift 1 0 0

/- The explicit phase tables bound every neighborhood calculation. -/

/-- Two transverse placements of the same square-grid glider cover all nine rows. -/
private def lift (other : Bool) (p : Plane) : Vertex :=
  ⟨0,0,p.2,(if other then 5 else 4) + (p.1 : ZMod 9) - (p.2 : ZMod 9)⟩

private def grid0 : Finset Plane := {(0,2), (1,0), (1,2), (2,1), (2,2)}
private def grid1 : Finset Plane := {(0,1), (1,2), (1,3), (2,1), (2,2)}
private def grid2 : Finset Plane := {(0,2), (1,3), (2,1), (2,2), (2,3)}
private def grid3 : Finset Plane := {(1,1), (1,3), (2,2), (2,3), (3,2)}
private def grid4 : Finset Plane := {(1,3), (2,1), (2,3), (3,2), (3,3)}

private def phase0 (other : Bool) := grid0.image (lift other)
private def phase1 (other : Bool) := grid1.image (lift other)
private def phase2 (other : Bool) := grid2.image (lift other)
private def phase3 (other : Bool) := grid3.image (lift other)
private def phase4 (other : Bool) := grid4.image (lift other)

private theorem gridStep0 : life squareNeighbors grid0 = grid1 := by decide
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem step0 : ∀ other : Bool, life N (phase0 other) = (phase1 other) := by decide
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem counts0 : ∀ other : Bool, signature N (phase0 other) = signature squareNeighbors grid0 := by decide
private theorem gridStep1 : life squareNeighbors grid1 = grid2 := by decide
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem step1 : ∀ other : Bool, life N (phase1 other) = (phase2 other) := by decide
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem counts1 : ∀ other : Bool, signature N (phase1 other) = signature squareNeighbors grid1 := by decide
private theorem gridStep2 : life squareNeighbors grid2 = grid3 := by decide
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem step2 : ∀ other : Bool, life N (phase2 other) = (phase3 other) := by decide
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem counts2 : ∀ other : Bool, signature N (phase2 other) = signature squareNeighbors grid2 := by decide
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem step3 : ∀ other : Bool, life N (phase3 other) = (phase4 other) := by decide
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem counts3 : ∀ other : Bool, signature N (phase3 other) = signature squareNeighbors grid3 := by decide
private theorem initial : glider = grid0 := by decide
private theorem translate : ∀ other : Bool, (phase4 other) = (phase0 other).map T.toEmbedding := by decide

private theorem raises (k : ℕ) (v : Vertex) : ((T ^ k) v).t = v.t + (k : ℤ) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ', Equiv.Perm.mul_apply]
    change ((T ^ k) v).t + 1 = _
    rw [ih]
    push_cast
    ring

private theorem glides (other : Bool) : supportsGlider N T (phase0 other) := by
  refine ⟨by cases other <;> decide, ?_, ?_, ?_⟩
  · change life N (life N (life N (life N (phase0 other)))) = _
    rw [step0,step1,step2,step3,translate]
  · intro p
    rw [initial]
    fin_cases p
    · exact counts0 other
    · change signature N (life N (phase0 other)) = signature squareNeighbors (life squareNeighbors grid0)
      rw [step0,gridStep0]
      exact counts1 other
    · change signature N (life N (life N (phase0 other))) = signature squareNeighbors (life squareNeighbors (life squareNeighbors grid0))
      rw [step0,step1,gridStep0,gridStep1]
      exact counts2 other
    · change signature N (life N (life N (life N (phase0 other)))) = signature squareNeighbors (life squareNeighbors (life squareNeighbors (life squareNeighbors grid0)))
      rw [step0,step1,step2,gridStep0,gridStep1,gridStep2]
      exact counts3 other
  · intro k hk he
    have hmem : (⟨0,0,0,if other then 6 else 5⟩ : Vertex) ∈ (phase0 other) := by cases other <;> decide
    rw [← he] at hmem
    obtain ⟨v,hv,h⟩ := Finset.mem_map.mp hmem
    have nonneg : ∀ u ∈ (phase0 other), 0 ≤ u.t := by cases other <;> decide
    have eq := congrArg Vertex.t h
    change ((T ^ k) v).t = 0 at eq
    rw [raises] at eq
    have := nonneg v hv
    omega

theorem result : type_of% @OMA.S_mo_504642.main := by
  refine ⟨Vertex,inferInstance,N,T,phase0 false,regular,symmetric,?_,
    ⟨_,_,obstruction⟩,symmetry 1 0 0,glides false,?_⟩
  · intro u v
    exact .trans _ _ _ (.symm _ _ (fromOrigin u)) (fromOrigin v)
  · intro v
    have coverage : ∀ r : ZMod 9, ∃ o : Bool, ∃ w ∈ vicinity N (phase0 o), w.row = r := by
      decide
    obtain ⟨o,w,hw,hr⟩ := coverage v.row
    let k := v.t-w.t
    let x := v.a-w.a
    let y := v.b-w.b-k*w.a
    refine ⟨phase0 o,shift k x y,glides o,symmetry _ _ _,Finset.mem_map.mpr ⟨w,hw,?_⟩⟩
    change shift k x y w = v
    apply vertex_ext <;> simp [shift,k,x,y,hr]

end OMA.GliderCover

theorem OMA.solution : type_of% @OMA.S_mo_504642.main := OMA.GliderCover.result
