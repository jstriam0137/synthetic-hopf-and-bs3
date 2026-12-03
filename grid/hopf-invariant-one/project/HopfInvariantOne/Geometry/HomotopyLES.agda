{-# OPTIONS --safe --cubical --lossy-unification #-}
module HopfInvariantOne.Geometry.HomotopyLES where

-- Actual abelian homotopy groups and actual fiber-sequence exactness.
-- πAb n X is π_(n+2)(X), not π_n(X).  Every map and both exactness
-- directions below are the pinned library constructions.

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Pointed.Fiber
open import Cubical.Data.Nat
open import Cubical.Data.Sigma
open import Cubical.Algebra.AbGroup.Base
open import Cubical.Algebra.Group.Morphisms
import Cubical.HITs.PropositionalTruncation as PT
import Cubical.HITs.SetTruncation as ST
open import Cubical.Homotopy.Group.Base
  using (π; πGr; π-comm; πHom; πFun)
import Cubical.Homotopy.Group.LES as LES

private
  variable
    ℓ ℓ' : Level

πAb : (n : ℕ) → Pointed ℓ → AbGroup ℓ
πAb n X = Group→AbGroup (πGr (suc n) X) (π-comm n)

πAbMap : {X : Pointed ℓ} {Y : Pointed ℓ'} (n : ℕ)
  → X →∙ Y → AbGroupHom (πAb n X) (πAb n Y)
πAbMap n f = πHom (suc n) f

module FiberLES {A B : Pointed ℓ} (f : A →∙ B) where

  F : Pointed ℓ
  F = fiber∙ f

  inclusion : F →∙ A
  inclusion = fst , refl

  projection : (n : ℕ) → AbGroupHom (πAb n F) (πAb n A)
  projection n = LES.πLES.fib→A f (suc n)

  forward : (n : ℕ) → AbGroupHom (πAb n A) (πAb n B)
  forward n = LES.πLES.A→B f (suc n)

  boundary : (n : ℕ) → AbGroupHom (πAb (suc n) B) (πAb n F)
  boundary n = LES.πLES.B→fib f (suc n)

  forward-is-actual-map : (n : ℕ) → forward n ≡ πAbMap n f
  forward-is-actual-map n = refl

  projection-is-actual-map : (n : ℕ)
    → projection n .fst ≡ πAbMap n inclusion .fst
  projection-is-actual-map n = cong (λ u → ST.map (u .fst))
    (LES.Ω^fibf→A≡ (2 + n) f)

  kernel-forward : (n : ℕ) (x : πAb n A .fst)
    → isInKer (forward n) x → isInIm (projection n) x
  kernel-forward n = LES.πLES.Ker-A→B⊂Im-fib→A f (suc n)

  image-projection : (n : ℕ) (x : πAb n A .fst)
    → isInIm (projection n) x → isInKer (forward n) x
  image-projection n = LES.πLES.Im-fib→A⊂Ker-A→B f (suc n)

  kernel-projection : (n : ℕ) (x : πAb n F .fst)
    → isInKer (projection n) x → isInIm (boundary n) x
  kernel-projection n = LES.πLES.Ker-fib→A⊂Im-B→fib f (suc n)

  image-boundary : (n : ℕ) (x : πAb n F .fst)
    → isInIm (boundary n) x → isInKer (projection n) x
  image-boundary n = LES.πLES.Im-B→fib⊂Ker-fib→A f (suc n)

  kernel-boundary : (n : ℕ) (x : πAb (suc n) B .fst)
    → isInKer (boundary n) x → isInIm (forward (suc n)) x
  kernel-boundary n = LES.πLES.Ker-B→fib⊂Im-A→B f (suc n)

  image-forward : (n : ℕ) (x : πAb (suc n) B .fst)
    → isInIm (forward (suc n)) x → isInKer (boundary n) x
  image-forward n = LES.πLES.Im-A→B⊂Ker-B→fib f (suc n)

  forward-projection-zero : (n : ℕ) (x : πAb n F .fst)
    → forward n .fst (projection n .fst x) ≡ AbGroupStr.0g (πAb n B .snd)
  forward-projection-zero n x = image-projection n _ PT.∣ x , refl ∣₁

  projection-boundary-zero : (n : ℕ) (x : πAb (suc n) B .fst)
    → projection n .fst (boundary n .fst x) ≡ AbGroupStr.0g (πAb n A .snd)
  projection-boundary-zero n x = image-boundary n _ PT.∣ x , refl ∣₁

  boundary-forward-zero : (n : ℕ) (x : πAb (suc n) A .fst)
    → boundary n .fst (forward (suc n) .fst x) ≡ AbGroupStr.0g (πAb n F .snd)
  boundary-forward-zero n x = image-forward n _ PT.∣ x , refl ∣₁
