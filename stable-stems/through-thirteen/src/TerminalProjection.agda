{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module TerminalProjection where

-- The idempotent 280 ≡ 1 (mod 9), 280 ≡ 0 (mod 56).
-- Transport the chosen element back to the first stable stage.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Univalence using (hPropExt)
open import Cubical.Foundations.Equiv using (secEq)
open import Cubical.Data.Int.Base using (pos)
open import Cubical.Algebra.Group.Base using (GroupStr)
open import Cubical.Algebra.Group.MorphismProperties using (GroupEquiv→GroupHom; invGroupEquiv)
open import Cubical.Algebra.Group.ZAction using (_ℤ[_]·_; rUnitℤ·)
open import StableStems.Range using (module Stem)
open import StemSeven.TorsionTransfer using (inverse)
open import StemThree.TwoPrimaryReadout using (multiply)
open import ThreeByThree using (Period; send)
open import ElevenStability using (Stable)
open import ElevenExponent using (period)
open import TerminalReadout using (G)

private
  module X = GroupStr (snd Stable)
  module Y = GroupStr (snd G)
  e = Stem.stabilize 11 5
  down = GroupEquiv→GroupHom (invGroupEquiv e)
  up = GroupEquiv→GroupHom e

project : fst Stable → fst Stable
project x = pos 280 ℤ[ Stable ]· x

abstract
  nine : (x : fst Stable) → Period 9 Stable (project x)
  nine x = sym (multiply Stable x 9 280) ∙ multiply Stable x 5 504
    ∙ cong (pos 5 ℤ[ Stable ]·_) (period x) ∙ rUnitℤ· Stable (pos 5)

  fixed : (x : fst Stable) → Period 9 Stable x → project x ≡ x
  fixed x t = sym (X.·IdR (project x)) ∙ snd (inverse 9 280 1 31 refl) Stable x t

  test : (x : fst Stable) → Period 3 Stable (project x) ≡ Period 168 Stable x
  test x = hPropExt (X.is-set _ _) (X.is-set _ _) forward back
    where
    u : fst Stable
    u = pos 168 ℤ[ Stable ]· x
    t : Period 3 Stable u
    t = sym (multiply Stable x 3 168) ∙ period x
    factor : pos 5 ℤ[ Stable ]· u ≡ pos 3 ℤ[ Stable ]· project x
    factor = sym (multiply Stable x 5 168) ∙ multiply Stable x 3 280
    forward : Period 3 Stable (project x) → Period 168 Stable x
    forward p = sym (snd (inverse 3 5 2 3 refl) Stable u t)
      ∙ cong (pos 2 ℤ[ Stable ]·_) (factor ∙ p) ∙ rUnitℤ· Stable (pos 2)
    back : Period 168 Stable x → Period 3 Stable (project x)
    back p = sym factor ∙ cong (pos 5 ℤ[ Stable ]·_) p ∙ rUnitℤ· Stable (pos 5)

z : fst G → fst Stable
z v = project (fst down v)

abstract
  killed : (v : fst G) → Period 9 Stable (z v)
  killed v = nine (fst down v)

  criterion : (v : fst G) → Period 3 Stable (z v) ≡ Period 168 G v
  criterion v = test (fst down v) ∙ hPropExt (X.is-set _ _) (Y.is-set _ _)
    (λ p → subst (Period 168 G) (secEq (fst e) v) (send {n = 168} up (fst down v) p))
    (send {n = 168} down v)
