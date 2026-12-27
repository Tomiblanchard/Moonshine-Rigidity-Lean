module
public import Std
@[expose] public section

/-!
Section 89. A rotation on an elementary regular module.
Use binary coordinates on two orbits of a plane H. The polar form and
its quadratic refinement are arbitrary, subject only to the indicated
module hypotheses. The identification of the resulting conjugacy class
uses the centralizer calculation in the text.
-/
set_option autoImplicit false
set_option maxRecDepth 4096
set_option maxHeartbeats 2000000
namespace Rigidity.Rotation

abbrev H := Bool × Bool
abbrev I := H × Bool
abbrev V := I → Bool
def origin : I := ((false,false),false)
def shift (i j : I) : I :=
  ((i.1.1 ^^ j.1.1, i.1.2 ^^ j.1.2), i.2 ^^ j.2)
def e (i : I) : V := fun j => decide (j=i)
def zero : V := fun _ => false
def top : V := fun _ => true
def plus (x y : V) : V := fun j => x j ^^ y j
def T (i : I) (x : V) : V := fun j => x (shift i j)

theorem swap (i j : I) : shift i j = shift j i := by
  simp [shift,Bool.xor_comm]

theorem twice (i j : I) : shift i (shift i j) = j := by
  simp [shift]

theorem interchange (i j k : I) :
    shift i (shift j k) = shift j (shift i k) := by
  rw [← show shift (shift i j) k = shift i (shift j k) by simp [shift],
      swap i j]
  simp [shift]

theorem T_e (i j : I) : T i (e j) = e (shift i j) := by
  funext k
  have : shift i k = j ↔ k = shift i j :=
    ⟨fun h => by rw [← h,twice],fun h => by rw [h,twice]⟩
  simp [T,e,this]

theorem shift0 (i : I) : shift i origin = i := by
  simp [shift,origin]

theorem span (P : V → Prop) (hz : P zero) (he : ∀ i, P (e i))
    (ha : ∀ u v, P u → P v → P (plus u v)) (x : V) : P x := by
  let f : I → V := fun i j => if j=i then x i else false
  have h (i : I) : P (f i) := by
    cases u : x i with
    | false => have t : f i = zero := by funext j; simp [f,u,zero]
               rw [t]; exact hz
    | true => have t : f i = e i := by funext j; simp [f,u,e]
              rw [t]; exact he i
  let a (i j : Bool) := plus (f ((i,j),false)) (f ((i,j),true))
  have ha' (i j : Bool) : P (a i j) := ha _ _ (h _) (h _)
  have decomp : x =
     plus (plus (a false false) (a false true)) (plus (a true false) (a true true)) := by
    funext ⟨⟨i,j⟩,k⟩
    cases i <;> cases j <;> cases k <;> simp [plus,f,a]
  rw [decomp]
  exact ha _ _ (ha _ _ (ha' _ _) (ha' _ _)) (ha _ _ (ha' _ _) (ha' _ _))

structure Form where
  q : V → Bool
  b : V → V → Bool
  symm : ∀ x y, b x y = b y x
  add : ∀ x y z, b (plus x y) z = (b x z ^^ b y z)
  polar : ∀ x y, q (plus x y) = (q x ^^ q y ^^ b x y)
  nonsing : ∀ x, (∀ y, b x y = false) → x = zero
  inv : ∀ i x, q (T i x) = q x
  orth : ∀ i : H, b (e origin) (e (i,false)) = false

variable (A : Form)

theorem bzero (x : V) : A.b zero x = false := by
  have h := A.add zero zero x
  rw [Bool.xor_self] at h
  exact h

theorem right (x y z : V) : A.b x (plus y z) = (A.b x y ^^ A.b x z) := by
  rw [A.symm, A.add, A.symm y, A.symm z]

theorem binv (k : I) (x y : V) : A.b (T k x) (T k y) = A.b x y := by
  have h := A.inv k (plus x y)
  change A.q (plus (T k x) (T k y)) = _ at h
  rw [A.polar,A.polar,A.inv,A.inv] at h
  exact Bool.xor_right_inj.mp h

theorem pair (i j : I) :
    A.b (e i) (e j) = A.b (e origin) (e (shift i j)) := by
  rw [← binv A i (e origin) (e (shift i j)),T_e,T_e,twice,shift0]

theorem zeroGram (i j : I) (h : i.2 = j.2) : A.b (e i) (e j) = false := by
  rw [pair]
  simp [shift,h,A.orth]

theorem qpoint (i : I) : A.q (e i) = A.q (e origin) := by
  have h := A.inv i (e origin)
  rwa [T_e,shift0] at h

theorem full_norm : A.b (e origin) top = true := by
  cases h : A.b (e origin) top with
  | true => rfl
  | false =>
    have y (i : I) : A.b (e i) top = false := by
      have s := binv A i (e origin) top
      rw [T_e,shift0] at s
      exact s.trans h
    have z : top = zero := A.nonsing top (fun x => by
      rw [A.symm]
      exact span (fun w => A.b w top = false) (bzero A top) y
        (fun u v a b => by rw [A.add,a,b]; rfl) x)
    exact Bool.noConfusion (congrFun z origin)

theorem choose_outside (target : Bool) :
    ∃ k : H, A.b (e origin) (e (k,true)) = target := by
  apply Classical.byContradiction
  intro h
  have v (i : H) : A.b (e origin) (e (i,true)) = !target := by
    have hn : A.b (e origin) (e (i,true)) ≠ target := fun w => h ⟨i,w⟩
    revert hn
    cases target <;> cases A.b (e origin) (e (i,true)) <;> decide
  let p (i j : Bool) := plus (e ((i,j),false)) (e ((i,j),true))
  have norm : top = plus (plus (p false false) (p false true))
                         (plus (p true false) (p true true)) := by
    funext ⟨⟨i,j⟩,k⟩
    cases i <;> cases j <;> cases k <;> rfl
  have bad := full_norm A
  rw [norm] at bad
  simp only [p,right,A.orth,v,Bool.false_xor,Bool.xor_self] at bad
  contradiction


/-- On each pair of coordinates the rule is (x,y) ↦ (y,x+y). -/
def turn (k : H) (x : V) : V := fun i =>
   x (shift (k,true) i) ^^ (i.2 && x i)

theorem turn_add (k : H) (x y : V) : turn k (plus x y) = plus (turn k x) (turn k y) := by
  funext i
  simp only [turn,plus]
  cases i.2 <;> simp [Bool.xor_comm,Bool.xor_left_comm]

theorem turn_sq (k : H) (x : V) : turn k (turn k x) = plus (turn k x) x := by
  funext i
  have h : (shift (k,true) i).2 = !i.2 := by simp [shift]
  simp only [turn,twice,plus,h]
  cases i.2 <;> cases x i <;> cases x (shift (k,true) i) <;> rfl

theorem cube (k : H) (x : V) : turn k (turn k (turn k x)) = x := by
  rw [turn_sq k x,turn_add,turn_sq]
  funext i
  simp only [plus]
  cases turn k x i <;> cases x i <;> rfl

theorem free (k : H) (x : V) (h : turn k x = x) : x = zero := by
  have v := turn_sq k x
  rw [h,h] at v
  funext i
  have w := congrFun v i
  simpa [plus,zero] using w

theorem turn_e (k : H) (i : I) :
    turn k (e i) = if i.2 then plus (e (shift (k,true) i)) (e i) else e (shift (k,true) i) := by
  funext j
  have h := congrFun (T_e (k,true) i) j
  change e i (shift (k,true) j) = _ at h
  by_cases u : j = i
  · subst j
    simp only [turn,h]
    cases i.2 <;> simp [e,plus]
  · have t : e i j = false := by simp [e,u]
    simp only [turn,h,t]
    split <;> simp [plus,t]

theorem normalizer (k : H) (s : I) (x : V) :
    T s (turn k x) =
      if s.2 then turn k (turn k (T s x)) else turn k (T s x) := by
  rw [turn_sq]
  funext i
  have h : (shift s i).2 = (s.2 ^^ i.2) := rfl
  cases a : s.2 <;> simp only [Bool.false_eq_true,ite_true,ite_false] <;>
    simp only [T,turn,h,a,plus,interchange (k,true) s i] <;>
    cases i.2 <;> cases x (shift s i) <;> cases x (shift s (shift (k,true) i)) <;> rfl

theorem shiftPair (s i j : I) :
    A.b (e (shift s i)) (e (shift s j)) = A.b (e i) (e j) := by
  rw [← T_e,← T_e,binv]

theorem cross (s i j : I) :
    A.b (e (shift s i)) (e j) = A.b (e i) (e (shift s j)) := by
  rw [← shiftPair A s i (shift s j),twice]

theorem turn_gram (k : H) (i j : I) :
    A.b (turn k (e i)) (turn k (e j)) = A.b (e i) (e j) := by
  rw [turn_e,turn_e]
  cases a : i.2 <;> cases b : j.2 <;> simp only [Bool.false_eq_true,ite_true,ite_false]
  · exact shiftPair A _ _ _
  · rw [right,shiftPair,zeroGram A (shift (k,true) i) j (by simp [shift,a,b]),Bool.xor_false]
  · rw [A.add,shiftPair,zeroGram A i (shift (k,true) j) (by simp [shift,a,b]),Bool.xor_false]
  · rw [A.add,right,right,shiftPair,zeroGram A i j (by rw [a,b]),cross]
    simp

theorem gram (k : H) (x y : V) :
    A.b (turn k x) (turn k y) = A.b x y := by
  refine span (fun u => A.b (turn k u) (turn k y) = A.b u y) ?_ ?_ ?_ x
  · have h : turn k zero = zero := by funext i; simp [turn,zero]
    rw [h,bzero,bzero]
  · intro i
    refine span (fun z => A.b (turn k (e i)) (turn k z) = A.b (e i) z) ?_
      (turn_gram A k i) ?_ y
    · have h : turn k zero = zero := by funext t; simp [turn,zero]
      rw [h,A.symm,bzero,A.symm,bzero]
    · intro u v a b
      rw [turn_add,right,right,a,b]
  · intro u v a b
    rw [turn_add,A.add,A.add,a,b]

theorem value (k : H) (chosen : A.b (e origin) (e (k,true)) = A.q (e origin))
    (x : V) : A.q (turn k x) = A.q x := by
  refine span (fun u => A.q (turn k u) = A.q u) ?_ ?_ ?_ x
  · have h : turn k zero = zero := by funext t; simp [turn,zero]
    rw [h]
  · intro i
    have p : shift i (shift (k,true) i) = (k,true) := by rw [swap (k,true) i,twice]
    rw [turn_e]
    split
    · rw [A.polar,A.symm,pair,p,chosen,qpoint A (shift _ _),qpoint A i]
      simp
    · rw [qpoint A (shift _ _),qpoint A i]
  · intro u v a b
    rw [turn_add,A.polar,A.polar,a,b,gram]

theorem rotation :
    ∃ k : H,
      A.b (e origin) (e (k,true)) = A.q (e origin) ∧
      (∀ x y, turn k (plus x y) = plus (turn k x) (turn k y)) ∧
      (∀ x, A.q (turn k x) = A.q x) ∧
      (∀ x, turn k (turn k (turn k x)) = x) ∧
      (∀ x, turn k x = x → x = zero) ∧
      (∀ s : I, ∀ x, T s (turn k x) =
        if s.2 then turn k (turn k (T s x)) else turn k (T s x)) := by
  obtain ⟨k,h⟩ := choose_outside A (A.q (e origin))
  exact ⟨k,h,turn_add k,value A k h,cube k,free k,normalizer k⟩

end Rigidity.Rotation
