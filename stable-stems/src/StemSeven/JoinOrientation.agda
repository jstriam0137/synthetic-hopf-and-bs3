{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module StemSeven.JoinOrientation where

-- Choose the usual pointed inverse, and use its comparison with
-- the smash-product inverse on unpointed maps.
open import Cubical.Foundations.Prelude hiding (J)
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Function using (_∘_)
open import Cubical.Foundations.Isomorphism using (Iso; invIso; isoToEquiv)
open import Cubical.HITs.Sn using (S₊∙)
open import Cubical.HITs.Sn.Multiplication using
  (⋀S; IsoSphereJoin; joinSphereIso'; sphere→Join≡)
open import Cubical.HITs.Susp using (suspFun)
import Cubical.HITs.Pushout as P
import Cubical.HITs.Join as Jn
open import StemSeven.FamilyRunCore

orient : Orientation
orient = isoToEquiv (invIso (IsoSphereJoin 7 7)) , refl

abstract
  reads : (α : S₊∙ 14 →∙ S₊∙ 7) →
    direct (λ x y → fst α (⋀S 7 7 (P.inr (x , y)))) ∘ fst (fst orient) ≡ suspFun (fst α)
  reads α = funExt λ x → cong f (sphere→Join≡ 7 7 x)
      ∙ compare (Iso.inv (joinSphereIso' 7 7) x)
      ∙ cong (suspFun (fst α)) (Iso.sec (joinSphereIso' 7 7) x)
    where
    f : typ J → typ (S₊∙ 8)
    f = direct (λ x y → fst α (⋀S 7 7 (P.inr (x , y))))
    compare : (z : typ J) → f z ≡ suspFun (fst α) (Iso.fun (joinSphereIso' 7 7) z)
    compare (Jn.inl x) = refl
    compare (Jn.inr y) = refl
    compare (Jn.push x y i) = refl

