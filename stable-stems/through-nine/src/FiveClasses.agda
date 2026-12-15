{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module FiveClasses where

-- The finite-stage coordinates on ΩS⁵ agree with the recursive
-- functions on James words. The reader already factors through
-- these words, and stage three detects maps into both targets.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Equiv
open import Cubical.Foundations.Function using (_∘_)
open import Cubical.Foundations.Pointed using (typ)
open import Cubical.Foundations.Isomorphism using (Iso; isoFunInjective)
open import Cubical.Foundations.HLevels using (isOfHLevel; isOfHLevelPlus)
open import Cubical.Data.Nat using (+-comm)
open import Cubical.HITs.Sn using (S₊; S₊∙; sphereConnected)
import Cubical.HITs.James.Base as J
import Cubical.HITs.James.LoopSuspEquiv as JL
import Cubical.HITs.Truncation as T
open import Cubical.Homotopy.Connected
open import Cubical.ZCohomology.Base using (coHomK)
import StemSeven.JamesFinite as F
import StemSeven.JamesProduct as P
import StemSeven.LoopPower as L

encode : L.L ≃ J.James (S₊∙ 4)
encode = JL.ΩΣ≃J (S₊∙ 4) (isConnectedSubtr 2 3 (sphereConnected 4))

private
  read = fst F.read-three
  conn = isConnectedSubtr 2 3
    (subst (λ n → isConnected n (S₊ 4)) (+-comm 2 3) (sphereConnected 4))

  read-words : (w : typ F.three) → fst encode (read w) ≡ P.as-words w
  read-words w = cong (λ c → fst (JL.ΩΣ≃J (S₊∙ 4) c) (read w))
    (isPropIsContr _ conn) ∙ secEq (JL.ΩΣ≃J (S₊∙ 4) conn) (P.as-words w)

  agree : (Y : Type₀) (t : isOfHLevel 14 Y) (f : J.James (S₊∙ 4) → Y)
    → Iso.inv (elim.isIsoPrecompose read 14 (λ _ → Y , t)
        (isConnectedFunSubtr 14 2 read F.read-three-connected)) (f ∘ P.as-words)
      ≡ f ∘ fst encode
  agree Y t f = isoFunInjective e _ _ (Iso.sec e (f ∘ P.as-words)
    ∙ funExt λ w → cong f (sym (read-words w)))
    where
    e = elim.isIsoPrecompose read 14 (λ _ → Y , t)
      (isConnectedFunSubtr 14 2 read F.read-three-connected)

abstract
  linear : L.linear ≡ P.linear ∘ fst encode
  linear = agree (coHomK 4) (isOfHLevelPlus 8 (T.isOfHLevelTrunc 6)) P.linear

  quadratic : L.quadratic ≡ P.quadratic ∘ fst encode
  quadratic = agree (coHomK 8) (isOfHLevelPlus 4 (T.isOfHLevelTrunc 10)) P.quadratic
