{-# OPTIONS --safe --cubical #-}
module TorusSections where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Isomorphism
open import Cubical.Data.Sigma using (_×_; _,_; fst; snd)
open import Cubical.Data.Nat using (ℕ; zero; suc)
open import Cubical.Data.Unit using (Unit; tt)
open import Cubical.HITs.S1 using (S¹)
open import Cubical.Homotopy.Connected
open import ConnectedCircleSections036 using (circleSectionConnected)

Torus : ℕ → Type₀
Torus zero = Unit
Torus (suc d) = S¹ × Torus d

-- The Cubical library indexes connectedness by h-level. A circle coordinate
-- consumes one successor of connectivity, including for a nonconstant family.
fiberBound : ℕ → ℕ → ℕ
fiberBound zero n = n
fiberBound (suc d) n = fiberBound d (suc n)

sectionsAtPoint : (P : Unit → Type₀) → Iso ((x : Unit) → P x) (P tt)
Iso.fun (sectionsAtPoint P) f = f tt
Iso.inv (sectionsAtPoint P) p tt = p
Iso.sec (sectionsAtPoint P) p = refl
Iso.ret (sectionsAtPoint P) f = funExt λ { tt → refl }

currySections : {A B : Type₀} (P : A × B → Type₀) →
  Iso ((z : A × B) → P z) ((a : A) (b : B) → P (a , b))
Iso.fun (currySections P) f a b = f (a , b)
Iso.inv (currySections P) f z = f (fst z) (snd z)
Iso.sec (currySections P) f = refl
Iso.ret (currySections P) f = refl

torusSectionConnected : (d n : ℕ) (P : Torus d → Type₀) →
  ((x : Torus d) → isConnected (fiberBound d n) (P x)) →
  isConnected n ((x : Torus d) → P x)
torusSectionConnected zero n P c =
  isConnectedRetractFromIso n (sectionsAtPoint P) (c tt)
torusSectionConnected (suc d) n P c = isConnectedRetractFromIso n (currySections P)
  (circleSectionConnected n (λ a → (b : Torus d) → P (a , b))
    (λ a → torusSectionConnected d (suc n) (λ b → P (a , b)) (λ b → c (a , b))))
