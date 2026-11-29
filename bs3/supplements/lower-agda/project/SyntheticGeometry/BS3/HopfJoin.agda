{-# OPTIONS --safe --cubical --guardedness #-}

module SyntheticGeometry.BS3.HopfJoin where

-- The Hopf family of the specified multiplication.  The total-space
-- equivalence follows by flattening and the actual two translations.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Equiv
open import Cubical.Foundations.Isomorphism
open import Cubical.Foundations.HLevels
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Univalence
open import Cubical.Data.Sigma
open import Cubical.Data.Unit using (Unit; tt)
open import Cubical.Homotopy.Connected
import Cubical.HITs.Truncation as Tr
import Cubical.HITs.Susp as S
import Cubical.HITs.Pushout as P
import Cubical.HITs.Join as Join
import Cubical.HITs.Pushout.Flattening as Flat

private
  variable ℓ : Level

module Construction (X : Pointed ℓ) (multiply : typ X → typ X → typ X)
  (left-unit : (x : typ X) → multiply (pt X) x ≡ x)
  (right-unit : (x : typ X) → multiply x (pt X) ≡ x)
  (connected : isConnected 2 (typ X)) where

  left : (a : typ X) → typ X ≃ typ X
  left a .fst = multiply a
  left a .snd = Tr.rec (isPropIsEquiv _)
    (λ p → subst (λ a → isEquiv (multiply a)) p
      (subst isEquiv (sym (funExt left-unit)) (idIsEquiv (typ X))))
    (isConnectedPath 1 connected (pt X) a .fst)
  right : (a : typ X) → typ X ≃ typ X
  right a .fst x = multiply x a
  right a .snd = Tr.rec (isPropIsEquiv _)
    (λ p → subst (λ a → isEquiv (λ x → multiply x a)) p
      (subst isEquiv (sym (funExt right-unit)) (idIsEquiv (typ X))))
    (isConnectedPath 1 connected (pt X) a .fst)

  Family : S.Susp (typ X) → Type ℓ
  Family S.north = typ X
  Family S.south = typ X
  Family (S.merid a i) = ua (left a) i

  module Flatten = Flat.FlatteningLemma {A = typ X} (λ _ → tt) (λ _ → tt)
    (λ (_ : Unit) → typ X) (λ (_ : Unit) → typ X) left
    using (E; Σf; Σg; flatten)

  private
    aligned : Iso (Σ (S.Susp (typ X)) Family)
      (Σ (P.Pushout (λ (_ : typ X) → tt) (λ _ → tt)) Flatten.E)
    aligned .Iso.fun (S.north , x) = P.inl tt , x
    aligned .Iso.fun (S.south , x) = P.inr tt , x
    aligned .Iso.fun (S.merid a i , x) = P.push a i , x
    aligned .Iso.inv (P.inl tt , x) = S.north , x
    aligned .Iso.inv (P.inr tt , x) = S.south , x
    aligned .Iso.inv (P.push a i , x) = S.merid a i , x
    aligned .Iso.sec (P.inl tt , x) = refl
    aligned .Iso.sec (P.inr tt , x) = refl
    aligned .Iso.sec (P.push a i , x) = refl
    aligned .Iso.ret (S.north , x) = refl
    aligned .Iso.ret (S.south , x) = refl
    aligned .Iso.ret (S.merid a i , x) = refl

    vertex : (Unit × typ X) ≃ typ X
    vertex = isoToEquiv (iso snd (λ x → tt , x) (λ _ → refl) (λ { (tt , x) → refl }))
    middle : (typ X × typ X) ≃ (typ X × typ X)
    middle = isoToEquiv (iso (λ { (a , x) → x , multiply a x })
      (λ { (x , y) → invEq (right x) y , x })
      (λ { (x , y) i → x , secEq (right x) y i })
      (λ { (a , x) i → retEq (right x) a i , x }))

  total-join : Σ (S.Susp (typ X)) Family ≃ Join.join (typ X) (typ X)
  total-join = compEquiv (isoToEquiv aligned) (compEquiv Flatten.flatten
    (compEquiv (P.pushoutEquiv Flatten.Σf Flatten.Σg fst snd middle vertex vertex refl refl)
      (Join.joinPushout≃join (typ X) (typ X))))

  pointed-total : (Σ (S.Susp (typ X)) Family , (S.north , pt X))
    ≃∙ (Join.join (typ X) (typ X) , Join.inl (pt X))
  pointed-total = total-join , refl
