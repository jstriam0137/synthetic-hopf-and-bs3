{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module BS3Seventh where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Equiv using (_≃_; retEq; invEq; propBiimpl→Equiv)
open import Cubical.Foundations.HLevels using (isProp×)
open import Cubical.Data.Int.Base using (pos)
open import Cubical.Data.Empty using (isProp⊥)
open import Cubical.Data.Nat.Base using (ℕ)
open import Cubical.Data.Nat.Mod using (_mod_)
open import Cubical.Data.Sigma.Base using (_×_)
open import Cubical.HITs.Sn.Base using (S₊∙)
open import Cubical.Homotopy.Group.SuspensionMap using (suspMap)
import Cubical.HITs.SetTruncation as ST
import Cubical.HITs.PropositionalTruncation as T
open import Cubical.Relation.Nullary using (¬_; isProp¬)
open import Cubical.Algebra.Group.Base using (GroupStr)
open import Cubical.Algebra.Group.Morphisms using (IsGroupHom)
open import Cubical.Algebra.Group.MorphismProperties using (GroupEquiv→GroupHom)
open import Cubical.Algebra.Group.ZAction using (_ℤ[_]·_; homPresℤ·)
open import StemSeven.SeventhStem using (K; G; AtOne; module Given)
open import StemSeven.Stable using (bridge; comparison-path; stabilize)
import StemSeven.Client as C
import StemSeven.TwoPrimaryCriterion as Binary
open import BS3OctonionicProjection public using (projection; spherical)
open import BS3OctonionicExtension using (Extension; extension-test)

module Calculation = Given projection spherical
open Calculation public using (σ; seventh-stem; seventh-one; formula; two-primary; two-one)

private
  x = ST.∣ suspMap 14 projection ∣₂
  module GK = GroupStr (snd K)
  module G9 = GroupStr (snd G)

  image : (k : ℕ) → fst (fst bridge) (pos k ℤ[ G ]· x) ≡ pos k ℤ[ K ]· σ
  image k = homPresℤ· (GroupEquiv→GroupHom bridge) x (pos k)
    ∙ cong (pos k ℤ[ K ]·_) (comparison-path projection)

abstract
  -- The stabilized multiple vanishes exactly when the corresponding power
  -- of the suspension unit on S⁸ extends across this octonionic plane.
  extension-criterion : (k : ℕ) → (pos k ℤ[ K ]· σ ≡ GK.1g) ≃ T.∥ Extension k ∥₁
  extension-criterion k = propBiimpl→Equiv (GK.is-set _ _) T.squash₁
    (λ p → fst (extension-test k) (sym (retEq (fst bridge) _)
      ∙ cong (invEq (fst bridge)) (image k ∙ p ∙ sym (IsGroupHom.pres1 (snd bridge)))
      ∙ retEq (fst bridge) G9.1g))
    (λ e → sym (image k) ∙ cong (fst (fst bridge)) (invEq (extension-test k) e)
      ∙ IsGroupHom.pres1 (snd bridge))

  extends-240 : T.∥ Extension 240 ∥₁
  extends-240 = fst (extension-criterion 240) (Calculation.period-240 σ)

  extends-only-at-multiples-of-16 : (k : ℕ) → Extension k → k mod 16 ≡ 0
  extends-only-at-multiples-of-16 k e = Binary.On.divides-sixteen projection spherical k
    (invEq (extension-criterion k) T.∣ e ∣₁)

  generator-criterion : AtOne K σ ≃ ((¬ Extension 80) × (¬ Extension 48))
  generator-criterion = propBiimpl→Equiv (C.unique K σ) (isProp× (isProp¬ _) (isProp¬ _))
    (λ gen → let a , b = C.necessary K σ gen in
      (λ p → a (invEq (extension-criterion 80) T.∣ p ∣₁)) ,
      (λ p → b (invEq (extension-criterion 48) T.∣ p ∣₁)))
    (λ { (a , b) → Calculation.at-projection
      ((λ p → T.rec isProp⊥ a (fst (extension-criterion 80) p)) ,
       (λ p → T.rec isProp⊥ b (fst (extension-criterion 48) p))) })
