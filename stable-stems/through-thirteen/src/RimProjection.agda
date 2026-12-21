{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module RimProjection where

-- The marked Toda projection is nonzero. Its low lift is detected
-- by the top cell of J₂(S⁴) and survives eight more suspensions.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.GroupoidLaws
open import Cubical.Foundations.Isomorphism using (Iso)
open import Cubical.Foundations.Function using (_∘_)
open import Cubical.Data.Int.Base using (pos)
open import Cubical.HITs.Sn using (S₊; S₊∙; sphereConnected)
open import Cubical.HITs.Susp using (north; south; merid; Susp; Susp∙; suspFun; suspFun∙)
import Cubical.HITs.PropositionalTruncation as T
open import Cubical.HITs.SetTruncation as ST using (∣_∣₂; ∥_∥₂)
open import Cubical.Homotopy.Group.Base using (π'Gr; π'∘∙Hom; 1π')
open import Cubical.Homotopy.Group.SuspensionMap using (suspMap; suspMapπ'Hom)
open import Cubical.Homotopy.Connected
open import Cubical.Algebra.Group.ZAction using (_ℤ[_]·_; homPresℤ·)
open import Cubical.Relation.Nullary using (¬_)

open import Cubical.Data.Nat using (ℕ; suc; zero; _+_)
open import Cubical.HITs.Susp using (toSusp)
open import Cubical.Data.Empty using (⊥; isProp⊥)
open import SuspendedClasses using (pointed)
open import RimWalk
open Walk
open import RimTransit using (Compare; module Shift)
open import SuspensionComposition using (S; raise; iterate; module Along)
open import Cubical.Foundations.Equiv using (invEq; retEq)
import Cubical.Data.Sum.Base as Sum
open import Cubical.Homotopy.Group.Base using (-Π)
open import Cubical.Algebra.Group.Base using (GroupStr)
open import Cubical.Algebra.Group.Morphisms using (IsGroupHom; isInjective)
open import Cubical.Algebra.Group.MorphismProperties using (GroupEquiv→GroupHom)
open import Cubical.Algebra.Group.Properties using (module GroupTheory)
open import LowProducts using (η; module StableRight)
open import StableStems.Range using (module Stem)
open import StemSeven.JamesEta using (module W₄)

import ChangCorrection as Rim
import ChangScalar as C
import ChangRimLetter
open import MooreMiddleCell using (middle)
import RimLayer as L
import RimHigh
open import RimTower using (module Climb; adj-agree; represent)
open import RimWitness using (Witness; exists)
open import RimCoordinates using (Front; finish)
open import RimSign using (ρ; mirror; change)
open IsGroupHom

private
  up = GroupEquiv→GroupHom (Stem.stabilize 3 8)

  abstract
    negate : (a : C.P) → Front a → Front (ρ ∘∙ a)
    negate a (w , live) = post (fst ρ) w , change w live

    solve : (a : C.P) (y : fst Rim.P) → ∣ a ∣₂ ≡ fst up y → Front a →
      T.∥ (fst up y ≡ C.letter) Sum.⊎ (fst up (Rim.R.inv y) ≡ C.letter) ∥₁ →
      ¬ (C.scalar ≡ 1π' 20)
    solve a y signed w test z = T.rec isProp⊥ (Sum.rec
      (λ i → finish a (signed ∙ i) w z)
      (λ j → finish (ρ ∘∙ a) (mirror a ∙ cong C.A.inv signed
        ∙ sym (presinv (snd up) y) ∙ j) (negate a w) z)) test

    on-rep : (b : S₊∙ 8 →∙ S₊∙ 5) → ∣ raise 7 4 8 b ∣₂ ≡ fst up ∣ b ∣₂
    on-rep b = sym (Stem.on-representative 3 b 8)

  module At (v : L.Rep) where
    open RimHigh.At v using (a; b; c; high)

    abstract
      signed : ∣ c ∣₂ ≡ fst up (fst W₄.E Rim.y)
      signed = on-rep b ∙ cong (fst up) (cong (fst W₄.E) (snd v))

      conclude : Witness a → ¬ (C.scalar ≡ 1π' 20)
      conclude w = solve c (fst W₄.E Rim.y) signed (high w) ChangRimLetter.desuspends

abstract
  nonzero : ¬ (C.scalar ≡ 1π' 20)
  nonzero z = T.rec isProp⊥ (λ { (v , w) → At.conclude v w z }) exists

  projection-live : ¬ (fst middle C.direct ≡ 1π' 20)
  projection-live z = nonzero (sym C.evaluate ∙ z)

open import MooreEta using (mark)
open import MooreMiddleImage using (values)
open import ChosenCharts using (All)
import OneChoice
import Cubical.Data.Empty as Empty

abstract
  marked : fst middle C.direct ≡ mark
  marked = Sum.rec (λ p → Empty.rec (projection-live p)) (λ q → q) (values C.direct)

complete : All
complete = OneChoice.from-middle (C.direct , marked)
