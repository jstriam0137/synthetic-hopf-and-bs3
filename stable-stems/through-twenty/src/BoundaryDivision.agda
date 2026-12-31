{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality #-}
module BoundaryDivision where

-- Exactness gives simultaneous division whenever the term on the
-- left is divisible and the boundary image has no m-torsion. The
-- rest of the boundary target may well have m-torsion.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Data.Nat.Base using (ℕ; _+_)
open import Cubical.Data.Int.Base using (pos)
import Cubical.HITs.PropositionalTruncation as T
open import Cubical.Homotopy.Group.Base using (π'Gr; π'-comm)
open import Cubical.Homotopy.Group.LES using (module π'LES)
open import Cubical.Algebra.Group.Base using (GroupStr; Group₀)
open import Cubical.Algebra.Group.Morphisms using (IsGroupHom; GroupHom; isInKer)
open import Cubical.Algebra.Group.MorphismProperties using (makeIsGroupHom)
open import Cubical.Algebra.Group.Subgroup using (kerGroup; kerGroup≡)
open import Cubical.Algebra.Group.ZAction using (_ℤ[_]·_; homPresℤ·)
open import MultipleLift using (Divides; module By)

Divisible : ℕ → Group₀ → Type
Divisible m D = (x : fst D) → T.∥ Σ[ t ∈ fst D ] pos m ℤ[ D ]· t ≡ x ∥₁

Period : ℕ → (D : Group₀) → fst D → Type
Period m D x = pos m ℤ[ D ]· x ≡ GroupStr.1g (snd D)

module At {X Y : Pointed₀} (f : X →∙ Y) (m n : ℕ) where
  module Q = π'LES f
  D = π'Gr (3 + n) Q.fib
  B = π'Gr (3 + n) Y
  E = π'Gr (2 + n) Q.fib
  i = Q.fib→A (2 + n)
  π = Q.A→B (3 + n)
  K = kerGroup i
  private
    d : GroupHom B K
    fst d x = fst (Q.B→fib (2 + n)) x , Q.Im-B→fib⊂Ker-fib→A (2 + n) _ T.∣ x , refl ∣₁
    snd d = makeIsGroupHom λ x y → kerGroup≡ i (IsGroupHom.pres· (snd (Q.B→fib (2 + n))) x y)
    inc : GroupHom K E
    inc = fst , makeIsGroupHom (λ _ _ → refl)

    module M = By.Exact m (Q.fib→A (3 + n)) π d
      (Q.Ker-A→B⊂Im-fib→A (3 + n)) (Q.Im-fib→A⊂Ker-A→B (3 + n))
      (λ x h → Q.Ker-B→fib⊂Im-A→B (2 + n) x (cong fst h))
      (λ x h → kerGroup≡ i (Q.Im-A→B⊂Ker-B→fib (2 + n) x h))
      (π'-comm (2 + n) {A = X})

  abstract
    lift-boundary : Divisible m D →
      ((x : fst E) → isInKer i x → Period m E x → x ≡ GroupStr.1g (snd E)) → Divides m π
    lift-boundary div cancel = M.square div λ x p →
      kerGroup≡ i (cancel (fst x) (snd x) (sym (homPresℤ· inc x (pos m)) ∙ cong fst p))
