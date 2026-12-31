{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module CellRecursor where

-- A recursor with the specified value at the basepoint is an equivalence
-- when reading and writing the cell data are inverse.

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed using (Pointed₀; typ; pt; _→∙_)
open import Cubical.Foundations.Equiv using (isEquiv)
open import Cubical.Foundations.Isomorphism using (iso; isoToIsEquiv)

module At (B : Pointed₀) (T : Type₀) (Cell : T → Type₀)
  (write : (x : T) → Cell x → B →∙ (T , x))
  (read : (g : typ B → T) → Cell (g (pt B)))
  (unique : (g : typ B → T) → write (g (pt B)) (read g) ≡ (g , refl))
  (retract : (x : T) (c : Cell x) →
    PathP (λ i → Cell (snd (write x c) i)) (read (fst (write x c))) c) where

  private
    back : (x : T) → B →∙ (T , x) → Cell x
    back x (g , p) = subst Cell p (read g)

    abstract
      section : (x : T) (g : B →∙ (T , x)) → write x (back x g) ≡ g
      section x (g , p) = J (λ y q → write y (back y (g , q)) ≡ (g , q))
        (cong (write (g (pt B))) (transportRefl (read g)) ∙ unique g) p

  abstract
    good : (x : T) → isEquiv (write x)
    good x = isoToIsEquiv (iso (write x) (back x) (section x)
      (λ c → fromPathP (retract x c)))
