{-# OPTIONS --safe --cubical #-}
module HopfInvariantOne.Serre.PushoutConnected where

-- Connectivity of an actual homotopy pushout from its three vertices.
-- The proof applies the pinned connected-map pushout theorem to the
-- collapse onto the contractible unit span.

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Function
open import Cubical.Foundations.Equiv
open import Cubical.Foundations.Isomorphism
open import Cubical.Foundations.HLevels
open import Cubical.Data.Nat using (ℕ; suc)
open import Cubical.Data.Unit
open import Cubical.HITs.Pushout.Base
open import Cubical.HITs.Pushout.Properties using (PushoutAlongEquiv)
open import Cubical.Homotopy.Connected

private
  unit-pushout : Type₀
  unit-pushout = Pushout (idfun Unit) (idfun Unit)

  unit-pushout-contractible : isContr unit-pushout
  unit-pushout-contractible = isOfHLevelRetractFromIso 0
    (PushoutAlongEquiv (idEquiv Unit) (idfun Unit)) isContrUnit

  collapse-equivalence : isEquiv (λ (_ : unit-pushout) → tt)
  collapse-equivalence = isoToIsEquiv
    (isContr→Iso unit-pushout-contractible isContrUnit)

pushout-connected : {ℓA ℓB ℓC : Level}
  {A : Type ℓA} {B : Type ℓB} {C : Type ℓC}
  (f : A → B) (g : A → C) (n : ℕ)
  → isConnected n A → isConnected (suc n) B → isConnected (suc n) C
  → isConnected (suc n) (Pushout f g)
pushout-connected f g n connected-A connected-B connected-C =
  isConnectedFun→isConnected (suc n)
    (isConnectedComp (λ (_ : unit-pushout) → tt) _ (suc n)
      (isEquiv→isConnected (λ (_ : unit-pushout) → tt) collapse-equivalence (suc n))
      (isConnectedPushout→ f g (idfun Unit) (idfun Unit)
        (λ _ → tt) (λ _ → tt) (λ _ → tt) refl refl n
        (isConnected→isConnectedFun n connected-A)
        (isConnected→isConnectedFun (suc n) connected-B)
        (isConnected→isConnectedFun (suc n) connected-C)))
