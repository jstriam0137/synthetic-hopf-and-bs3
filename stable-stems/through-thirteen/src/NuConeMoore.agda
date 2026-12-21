{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module NuConeMoore where

-- Seven suspensions place the two cells of the Moore space in
-- dimensions nineteen and twenty. Against S¹⁵ the two obstruction
-- groups are precisely the fourth and fifth stable stems.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Isomorphism using (Iso; invIso; compIso; idIso)
open import Cubical.Foundations.Equiv using (equivToIso)
open import Cubical.Foundations.HLevels using (isOfHLevelRetractFromIso)
open import Cubical.Data.Nat.Base using (ℕ; suc; zero; _+_)
open import Cubical.HITs.Sn using (S₊∙; sphereConnected)
open import Cubical.HITs.Susp using (ΩSuspAdjointIso)
import Cubical.HITs.PropositionalTruncation as T
import Cubical.HITs.SetTruncation as ST
import Cubical.HITs.Truncation as Tr
open import Cubical.Homotopy.Loopspace using (Ω)
open import Cubical.Homotopy.Connected using (isConnected; isConnectedPath; isConnectedSubtr)
open import StableStems.Vanishing using (fourth-stem; fifth-stem)
open import SuspendedClasses using (S)
open import Puppe using (Maps; module Extension)
open import MooreEta using (M)
open import NinthStemCandidate using (middle)

private
  loops : ℕ → Pointed₀ → Pointed₀
  loops zero Y = Y
  loops (suc k) Y = loops k (Ω Y)

  opaque
    adj : (k : ℕ) (X Y : Pointed₀) → Iso (Maps X (loops k Y)) (Maps (S k X) Y)
    adj zero X Y = idIso
    adj (suc k) X Y = compIso (adj k X (Ω Y)) (ST.setTruncIso ΩSuspAdjointIso)

    connected : (k n : ℕ) (Y : Pointed₀) →
      isConnected (k + n) (typ Y) → isConnected n (typ (loops k Y))
    connected zero n Y c = c
    connected (suc k) n Y c = connected k n (Ω Y) (isConnectedPath (k + n) c (pt Y) (pt Y))

  Z = S₊∙ 15
  Y = loops 7 Z

  opaque
    low : isContr (Maps (S₊∙ 12) Y)
    low = isOfHLevelRetractFromIso 0 (adj 7 (S₊∙ 12) Z) (fourth-stem 9)

    high : isContr (Maps (S₊∙ 12) (Ω Y))
    high = isOfHLevelRetractFromIso 0 (adj 8 (S₊∙ 12) Z) (fifth-stem 8)

    paths : (p : typ (Ω Y)) → T.∥ p ≡ refl ∥₁
    paths p = Tr.rec T.squash₁ T.∣_∣₁ (fst (isConnectedPath 1
      (connected 8 2 Z (isConnectedSubtr 10 6 (sphereConnected 15))) p refl))

  module P = Extension middle Y paths low high

  opaque
    maps : isContr (Maps M Y)
    maps = isOfHLevelRetractFromIso 0 (equivToIso P.equivalence) low

opaque
  trivial : isContr (Maps (S 7 M) Z)
  trivial = isOfHLevelRetractFromIso 0 (invIso (adj 7 M Z)) maps
