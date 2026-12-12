{-# OPTIONS --safe --cubical --guardedness --lossy-unification #-}
module StemSeven.JamesModThree where

-- A model of reduction modulo three. All cofibres here are formed
-- from the integral Eilenberg–Mac Lane spaces already in Cubical.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Isomorphism using (invIso)
open import Cubical.Foundations.HLevels
open import Cubical.Data.Nat.Base using (ℕ; suc)
open import Cubical.Data.Unit using (tt)
import Cubical.HITs.Pushout as P
import Cubical.HITs.Truncation as Tr
open import Cubical.Homotopy.Connected
open import Cubical.ZCohomology.Base
open import Cubical.ZCohomology.GroupStructure
open import Cubical.ZCohomology.Properties using (isConnectedKn)

module At (n : ℕ) where
  K = coHomK (suc n)
  three : K → K
  three x = x +ₖ (x +ₖ x)
  C = P.cofib three
  Z = Tr.∥ C ∥ (suc (suc (suc n)))
  ρ : K → Z
  ρ x = Tr.∣ P.inr x ∣ₕ

  tripling : isConnectedFun (suc n) three
  tripling = isConnectedFunCancel' three (λ _ → tt) (suc n)
    (isConnected→isConnectedFun (suc (suc n)) (isConnectedKn n))
    (isConnected→isConnectedFun (suc n) (isConnectedSubtr (suc n) 1 (isConnectedKn n)))

  connected : isConnected (suc (suc n)) Z
  connected = isOfHLevelRetractFromIso 0 (invIso (Tr.truncOfTruncIso (suc (suc n)) 1))
    (isConnectedCofib n tripling)

  truncated : isOfHLevel (suc (suc (suc n))) Z
  truncated = Tr.isOfHLevelTrunc _

  private
    reverse : K → K
    reverse = -ₖ_ {n = suc n}
    flips : (x : K) → three (reverse x) ≡ reverse (three x)
    flips x = cong (reverse x +ₖ_) (sym (-distrₖ (suc n) x x))
      ∙ sym (-distrₖ (suc n) x (x +ₖ x))
    inj : K → C
    inj = P.inr
    seam : (x : K) → Path C (P.inl tt) (P.inr (three x))
    seam = P.push
    invert : C → C
    invert (P.inl tt) = P.inl tt
    invert (P.inr x) = P.inr (reverse x)
    invert (P.push x i) = (seam (reverse x) ∙ cong inj (flips x)) i
  respects-negation : (x : K) → ρ x ≡ ρ (0ₖ (suc n)) → ρ (reverse x) ≡ ρ (reverse (0ₖ (suc n)))
  respects-negation x p = cong (Tr.map invert) p

module Twelve = At 11
module Nine = At 8

level-twelve : isConnected 11 Twelve.Z
level-twelve = isConnectedSubtr 11 2 Twelve.connected

signed : (x : coHomK 12) → Twelve.ρ x ≡ Twelve.ρ (0ₖ 12) →
  Twelve.ρ (-ₖ_ {n = 12} x) ≡ Twelve.ρ (0ₖ 12)
signed = Twelve.respects-negation
