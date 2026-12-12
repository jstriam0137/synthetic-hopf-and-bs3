{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module StemSeven.Client where

-- Instantiate On h s with a pointed S¹⁵ → S⁸ and a mere equivalence
-- between its homotopy fibre over the basepoint and S⁷.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Equiv using (_≃_; equivEq; invEq; retEq; propBiimpl→Equiv)
open import Cubical.Foundations.HLevels using (isProp×)
open import Cubical.Data.Fin.Base using (Fin; fone; toℕ-injective)
open import Cubical.Data.Int.Base using (pos)
open import Cubical.Data.Nat.Base using (ℕ)
open import Cubical.Data.Nat.Mod using (_mod_; <→mod≡id)
open import Cubical.Data.Nat.Order.Inductive using (<ᵗ→<)
open import Cubical.Data.Nat.Properties using (·-identityʳ; snotz)
open import Cubical.Data.Sigma using (_×_; Σ≡Prop)
open import Cubical.Data.Unit using (tt)
open import Cubical.Relation.Nullary using (¬_; isProp¬)
import Cubical.HITs.PropositionalTruncation as T
open import Cubical.Algebra.Group.Base using (Group₀; GroupStr)
open import Cubical.Algebra.Group.Instances.IntMod using (ℤGroup/_)
open import Cubical.Algebra.Group.Morphisms using (GroupHom; GroupEquiv; IsGroupHom)
open import Cubical.Algebra.Group.MorphismProperties using (GroupEquiv→GroupHom; GroupEquiv≡)
open import Cubical.Algebra.Group.ZAction using (_ℤ[_]·_; homPresℤ·)
open import StemSeven.Main public using (Projection; SphereFibre; D₇; G; NoHalf;
  FibreCalculation; Stem; StableStem)
open import StemSeven.Stable public using (π₇ˢ; sphere≤7; K; stabilize; bridge; comparison-path)
open import StemSeven.Parity public using (double; χ)
open import StemSeven.Residues using (reduce)
import StemSeven.Main as Main
import StemSeven.NormalForm as Normal
import StemSeven.Parity as Parity

-- Charts have the constructive orientation from the standard cyclic group.
-- Fixing the image of 1 removes every choice of chart.
AtOne : (B : Group₀) → fst B → Type₀
AtOne B z = Σ[ e ∈ GroupEquiv (ℤGroup/ 240) B ] fst (fst e) (1 , tt) ≡ z

OddTests : (B : Group₀) → fst B → Type₀
OddTests B z = (¬ pos 80 ℤ[ B ]· z ≡ GroupStr.1g (snd B))
             × (¬ pos 48 ℤ[ B ]· z ≡ GroupStr.1g (snd B))

private
  one : Fin 240
  one = 1 , tt

  abstract
    coordinate : (i : Fin 240) → pos (fst i) ℤ[ ℤGroup/ 240 ]· one ≡ i
    coordinate i = toℕ-injective {k = 240} (reduce 239 one (fst i)
      ∙ cong (_mod 240) (·-identityʳ (fst i))
      ∙ <→mod≡id (fst i) 240 (<ᵗ→< {n = fst i} {m = 240} (snd i)))

    value : (B : Group₀) (z : fst B) (p : AtOne B z) (i : Fin 240)
      → fst (fst (fst p)) i ≡ pos (fst i) ℤ[ B ]· z
    value B z (e , hit) i = cong (fst (fst e)) (sym (coordinate i))
      ∙ homPresℤ· (GroupEquiv→GroupHom e) one (pos (fst i))
      ∙ cong (pos (fst i) ℤ[ B ]·_) hit

    test : (B : Group₀) (z : fst B) (p : AtOne B z) (i : Fin 240)
      → pos (fst i) ℤ[ B ]· z ≡ GroupStr.1g (snd B) → fst i ≡ 0
    test B z p@(e , _) i q = cong fst (sym (retEq (fst e) i)
      ∙ cong (invEq (fst e)) (value B z p i ∙ q ∙ sym (IsGroupHom.pres1 (snd e)))
      ∙ retEq (fst e) (0 , tt))

abstract
  unique : (B : Group₀) (z : fst B) → isProp (AtOne B z)
  unique B z p q = Σ≡Prop (λ _ → GroupStr.is-set (snd B) _ _)
    (GroupEquiv≡ (equivEq (funExt λ i → value B z p i ∙ sym (value B z q i))))

  necessary : (B : Group₀) (z : fst B) → AtOne B z → OddTests B z
  necessary B z p = (λ q → snotz (test B z p (80 , tt) q)) ,
                    (λ q → snotz (test B z p (48 , tt) q))

module On (h : Projection) (s : SphereFibre h) where
  open Main.On h s public
  open Parity.On h s public using (hit; mono; exact; onto; doubles)
  module Coordinates = Normal.On h s

  abstract
    no-odd-involution : (g : fst G) → fst χ g ≡ fone
      → ¬ pos 2 ℤ[ G ]· g ≡ GroupStr.1g (snd G)
    no-odd-involution = Coordinates.no-odd-involution no-half

    not-split : (r : GroupHom (ℤGroup/ 2) G) → ¬ fst χ (fst r fone) ≡ fone
    not-split = Coordinates.not-split no-half

    -- The equivalences concern mere existence. The untruncated
    -- constructions in both directions remain available from Main.
    calculation : T.∥ FibreCalculation ∥₁ ≃ T.∥ Stem ∥₁
    calculation = propBiimpl→Equiv T.squash₁ T.squash₁ (T.map from-fibre) (T.map to-fibre)

    stable-calculation : T.∥ FibreCalculation ∥₁ ≃ T.∥ StableStem ∥₁
    stable-calculation = propBiimpl→Equiv T.squash₁ T.squash₁ merely-from-fibre merely-to-fibre

    -- Even a mere group calculation suffices to recover the actual
    -- chart sending 1 to the projection, once the two tests are supplied.
    specified : T.∥ FibreCalculation ∥₁ → OddTests G x → AtOne G x
    specified d (three , five) = T.rec (unique G x)
      (λ e → WithStem.Tested.equivalence e three five , WithStem.Tested.at-one e three five)
      (fst calculation d)

    specified-iff : (T.∥ FibreCalculation ∥₁ × OddTests G x) ≃ AtOne G x
    specified-iff = propBiimpl→Equiv (isProp× T.squash₁ (isProp× (isProp¬ _) (isProp¬ _)))
      (unique G x) (λ p → specified (fst p) (snd p))
      (λ p → T.∣ to-fibre (fst p) ∣₁ , necessary G x p)

  private
    abstract
      compare : (n : ℕ) → pos n ℤ[ G ]· x ≡ GroupStr.1g (snd G)
        → pos n ℤ[ K ]· stabilize h ≡ GroupStr.1g (snd K)
      compare n p = cong (pos n ℤ[ K ]·_) (sym (comparison-path h))
        ∙ sym (homPresℤ· (GroupEquiv→GroupHom bridge) x (pos n))
        ∙ cong (fst (fst bridge)) p ∙ IsGroupHom.pres1 (snd bridge)

  abstract
    stable-specified : T.∥ FibreCalculation ∥₁ → OddTests K (stabilize h) → AtOne K (stabilize h)
    stable-specified d (three , five) = T.rec (unique K (stabilize h))
      (λ e → WithStem.Tested.stable e at-three at-five ,
             WithStem.Tested.stable-at-one e at-three at-five)
      (fst calculation d)
      where
      at-three : ¬ pos 80 ℤ[ G ]· x ≡ GroupStr.1g (snd G)
      at-three = λ p → three (compare 80 p)
      at-five : ¬ pos 48 ℤ[ G ]· x ≡ GroupStr.1g (snd G)
      at-five = λ p → five (compare 48 p)

    stable-specified-iff : (T.∥ FibreCalculation ∥₁ × OddTests K (stabilize h))
      ≃ AtOne K (stabilize h)
    stable-specified-iff = propBiimpl→Equiv (isProp× T.squash₁ (isProp× (isProp¬ _) (isProp¬ _)))
      (unique K (stabilize h)) (λ p → stable-specified (fst p) (snd p))
      (λ p → T.∣ to-fibre-stable (fst p) ∣₁ , necessary K (stabilize h) p)

    -- A client working only in the spectrum can state both the abstract
    -- calculation and the odd-prime tests there.
    stable-generator : T.∥ StableStem ∥₁ → OddTests K (stabilize h) → AtOne K (stabilize h)
    stable-generator e = stable-specified (merely-to-fibre e)
