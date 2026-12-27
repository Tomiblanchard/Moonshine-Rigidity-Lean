module
public import Rotation

/-!
# A rotation of the regular binary module
Coordinates are indexed by two copies of the binary plane. Translation by the
first two bits acts inside the halves, and the last bit exchanges them.
-/
public section
set_option autoImplicit false
namespace Moonshine

/-- On the regular module of the elementary abelian group of order eight,
suppose a translation-invariant quadratic form has nonsingular polar form,
and one coordinate half is totally isotropic for that polar form.
There is a matching of the halves by a translation k such that the pairwise
map (u,v) ↦ (v,u+v) preserves the quadratic form. It has cube one and no
nonzero fixed vector. Translations within halves commute with it, and
translations exchanging halves conjugate it to its inverse. -/
theorem binary_rotation
    (q : (((Bool × Bool) × Bool) → Bool) → Bool)
    (b : (((Bool × Bool) × Bool) → Bool) → (((Bool × Bool) × Bool) → Bool) → Bool) :
    let I := (Bool × Bool) × Bool
    let V := I → Bool
    let O : I := ((false,false),false)
    let z : V := fun _ => false
    let e : I → V := fun i j => decide (j = i)
    let add : V → V → V := fun x y i => x i ^^ y i
    let shift : I → I → I := fun i j =>
      ((i.1.1 ^^ j.1.1, i.1.2 ^^ j.1.2), i.2 ^^ j.2)
    let T : I → V → V := fun s x i => x (shift s i)
    let R : (Bool × Bool) → V → V := fun k x i =>
      x (shift (k,true) i) ^^ (i.2 && x i)
    (∀ x y, b x y = b y x) →
    (∀ x y w, b (add x y) w = (b x w ^^ b y w)) →
    (∀ x y, q (add x y) = (q x ^^ q y ^^ b x y)) →
    (∀ x, (∀ y, b x y = false) → x = z) →
    (∀ i x, q (T i x) = q x) →
    (∀ h, b (e O) (e (h,false)) = false) →
    ∃ k, b (e O) (e (k,true)) = q (e O) ∧
      (∀ x y, R k (add x y) = add (R k x) (R k y)) ∧
      (∀ x, q (R k x) = q x) ∧
      (∀ x, R k (R k (R k x)) = x) ∧
      (∀ x, R k x = x → x = z) ∧
      (∀ s x, T s (R k x) =
        if s.2 then R k (R k (T s x)) else R k (T s x)) := by
  intro I V O z e add shift T R sym lin polar nd inv orth
  exact Rigidity.Rotation.rotation ⟨q, b, sym, lin, polar, nd, inv, orth⟩

end Moonshine
