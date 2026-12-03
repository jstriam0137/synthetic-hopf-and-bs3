{-# OPTIONS --safe --cubical --lossy-unification #-}
module HopfInvariantOne.Geometry.GaneaJoinConnectivity where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Isomorphism using (isContr→Iso; isoToIsEquiv)
open import Cubical.Data.Nat.Base using (ℕ; _+_)
open import Cubical.Data.Unit using (Unit; tt; isContrUnit)
open import Cubical.HITs.Join.Base using (join)
open import Cubical.HITs.Join.Properties using (isContrJoinL; join→)
open import Cubical.Homotopy.Connected

connected-join : {A B : Type₀} (m n : ℕ) → isConnected m A → isConnected n B → isConnected (m + n) (join A B)
connected-join {A} {B} m n a b = isConnectedFun→isConnected (m + n)
  (isConnectedComp out cone (m + n)
    (isEquiv→isConnected out (isoToIsEquiv (isContr→Iso unitjoin isContrUnit)) (m + n))
    (joinConnected m n {v = λ (_ : A) → tt} (isConnected→isConnectedFun m a) b))
  where
  cone : join A B → join Unit B
  cone = join→ (λ _ → tt) (λ b → b)
  out : join Unit B → Unit
  out _ = tt
  unitjoin : isContr (join Unit B)
  unitjoin = isContrJoinL isContrUnit
