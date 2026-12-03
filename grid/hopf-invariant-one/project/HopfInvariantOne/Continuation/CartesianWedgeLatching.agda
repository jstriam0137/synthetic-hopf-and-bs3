{-# OPTIONS --safe --cubical #-}
module HopfInvariantOne.Continuation.CartesianWedgeLatching where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Function using (idfun)
open import Cubical.Foundations.Isomorphism
open import Cubical.Foundations.Equiv using (isEquiv)
open import Cubical.Foundations.Pointed
open import Cubical.Data.Unit using (Unit; tt)
open import Cubical.HITs.Pushout.Base using (Pushout; inl; inr; push)
open import Cubical.HITs.Pushout.Properties using (pushoutIso)
open import Cubical.HITs.Wedge.Base using (_⋁_; ⋁↪)
import HopfInvariantOne.Continuation.CartesianCofiberFields as Box
import HopfInvariantOne.Continuation.CartesianCofiberExcision as Excision
open import Cubical.HITs.Pushout.Base using (cofib∙)

-- Vary the two wedge summands independently. Both marked codomains are
-- based at the image of the corresponding marked domain point.
module At {ℓ : Level} {A C : Pointed ℓ} {B D : Type ℓ}
  (f : typ A → B) (g : typ C → D) where
  private
    a₀ = pt A
    c₀ = pt C
    B∙ : Pointed ℓ
    B∙ = B , f a₀
    D∙ : Pointed ℓ
    D∙ = D , g c₀
  along-g : A ⋁ C → A ⋁ D∙
  along-g (inl a) = inl a
  along-g (inr c) = inr (g c)
  along-g (push tt i) = push tt i
  along-f : A ⋁ C → B∙ ⋁ C
  along-f (inl a) = inl (f a)
  along-f (inr c) = inr c
  along-f (push tt i) = push tt i

  Latch = Pushout along-g along-f

  attach : Latch → B∙ ⋁ D∙
  attach (inl (inl a)) = inl (f a)
  attach (inl (inr d)) = inr d
  attach (inl (push tt j)) = push tt j
  attach (inr (inl b)) = inl b
  attach (inr (inr c)) = inr (g c)
  attach (inr (push tt j)) = push tt j
  attach (push (inl a) i) = inl (f a)
  attach (push (inr c) i) = inr (g c)
  attach (push (push tt j) i) = push tt j

  private
    F = Pushout (idfun (typ A)) f
    G = Pushout g (idfun (typ C))
    U = Pushout (idfun Unit) (idfun Unit)
    m : U → F
    m (inl tt) = inl a₀
    m (inr tt) = inr (f a₀)
    m (push tt i) = push a₀ i
    n : U → G
    n (inl tt) = inl (g c₀)
    n (inr tt) = inr c₀
    n (push tt i) = push c₀ i

    switch : Iso Latch (Pushout m n)
    Iso.fun switch (inl (inl a)) = inl (inl a)
    Iso.fun switch (inl (inr d)) = inr (inl d)
    Iso.fun switch (inl (push tt j)) = push (inl tt) j
    Iso.fun switch (inr (inl b)) = inl (inr b)
    Iso.fun switch (inr (inr c)) = inr (inr c)
    Iso.fun switch (inr (push tt j)) = push (inr tt) j
    Iso.fun switch (push (inl a) i) = inl (push a i)
    Iso.fun switch (push (inr c) i) = inr (push c i)
    Iso.fun switch (push (push tt j) i) = push (push tt i) j
    Iso.inv switch (inl (inl a)) = inl (inl a)
    Iso.inv switch (inl (inr b)) = inr (inl b)
    Iso.inv switch (inl (push a i)) = push (inl a) i
    Iso.inv switch (inr (inl d)) = inl (inr d)
    Iso.inv switch (inr (inr c)) = inr (inr c)
    Iso.inv switch (inr (push c i)) = push (inr c) i
    Iso.inv switch (push (inl tt) j) = inl (push tt j)
    Iso.inv switch (push (inr tt) j) = inr (push tt j)
    Iso.inv switch (push (push tt i) j) = push (push tt j) i
    Iso.sec switch (inl (inl _)) = refl
    Iso.sec switch (inl (inr _)) = refl
    Iso.sec switch (inl (push _ _)) = refl
    Iso.sec switch (inr (inl _)) = refl
    Iso.sec switch (inr (inr _)) = refl
    Iso.sec switch (inr (push _ _)) = refl
    Iso.sec switch (push (inl tt) _) = refl
    Iso.sec switch (push (inr tt) _) = refl
    Iso.sec switch (push (push tt _) _) = refl
    Iso.ret switch (inl (inl _)) = refl
    Iso.ret switch (inl (inr _)) = refl
    Iso.ret switch (inl (push tt _)) = refl
    Iso.ret switch (inr (inl _)) = refl
    Iso.ret switch (inr (inr _)) = refl
    Iso.ret switch (inr (push tt _)) = refl
    Iso.ret switch (push (inl _) _) = refl
    Iso.ret switch (push (inr _) _) = refl
    Iso.ret switch (push (push tt _) _) = refl

    foldF : Iso F B
    Iso.fun foldF (inl a) = f a
    Iso.fun foldF (inr b) = b
    Iso.fun foldF (push a i) = f a
    Iso.inv foldF = inr
    Iso.sec foldF _ = refl
    Iso.ret foldF (inl a) = sym (push a)
    Iso.ret foldF (inr b) = refl
    Iso.ret foldF (push a i) j = push a (i ∨ ~ j)

    foldG : Iso G D
    Iso.fun foldG (inl d) = d
    Iso.fun foldG (inr c) = g c
    Iso.fun foldG (push c i) = g c
    Iso.inv foldG = inl
    Iso.sec foldG _ = refl
    Iso.ret foldG (inl d) = refl
    Iso.ret foldG (inr c) = push c
    Iso.ret foldG (push c i) j = push c (i ∧ j)

    foldU : Iso U Unit
    Iso.fun foldU _ = tt
    Iso.inv foldU = inl
    Iso.sec foldU _ = refl
    Iso.ret foldU (inl tt) = refl
    Iso.ret foldU (inr tt) = push tt
    Iso.ret foldU (push tt i) j = push tt (i ∧ j)

    reduction : Iso Latch (B∙ ⋁ D∙)
    reduction = compIso switch (pushoutIso m n _ _ (isoToEquiv foldU)
      (isoToEquiv foldF) (isoToEquiv foldG)
      (funExt λ { (inl tt) → refl ; (inr tt) → refl ; (push tt _) → refl })
      (funExt λ { (inl tt) → refl ; (inr tt) → refl ; (push tt _) → refl }))

    computes : (x : Latch) → Iso.fun reduction x ≡ attach x
    computes (inl (inl _)) = refl
    computes (inl (inr _)) = refl
    computes (inl (push tt j)) t = doubleCompPath-filler refl (push tt) refl (~ t) j
    computes (inr (inl _)) = refl
    computes (inr (inr _)) = refl
    computes (inr (push tt j)) t = doubleCompPath-filler refl (push tt) refl (~ t) j
    computes (push (inl _) _) = refl
    computes (push (inr _) _) = refl
    computes (push (push tt j) i) t = doubleCompPath-filler refl (push tt) refl (~ t) j

  attach-is-equiv : isEquiv attach
  attach-is-equiv = subst isEquiv (funExt computes) (isoToIsEquiv reduction)

  module X = Box.At f g
  axes : Latch → X.Latch
  axes (inl z) = inl (⋁↪ {A = A} {B = D∙} z)
  axes (inr z) = inr (⋁↪ {A = B∙} {B = C} z)
  axes (push (inl a) i) = push (a , c₀) i
  axes (push (inr c) i) = push (a₀ , c) i
  axes (push (push tt j) i) = push (a₀ , c₀) i

  commutes : (x : Latch) → X.attach (axes x) ≡ ⋁↪ {A = B∙} {B = D∙} (attach x)
  commutes (inl (inl _)) = refl
  commutes (inl (inr _)) = refl
  commutes (inl (push tt _)) = refl
  commutes (inr (inl _)) = refl
  commutes (inr (inr _)) = refl
  commutes (inr (push tt _)) = refl
  commutes (push (inl _) _) = refl
  commutes (push (inr _) _) = refl
  commutes (push (push tt _) _) = refl

  private
    cross = ⋁↪ {A = B∙} {B = D∙}
    module Q = Excision.Upper axes X.attach cross
      (λ x → push (attach x) ∙ cong inr (sym (commutes x)))

  quotient-attachment = Q.c

  quotient-equivalence : X.total ≃∙ cofib∙ quotient-attachment
  quotient-equivalence = (Q.include ,
    Excision.Square.excise X.attach (attach , attach-is-equiv) axes cross commutes) , refl
