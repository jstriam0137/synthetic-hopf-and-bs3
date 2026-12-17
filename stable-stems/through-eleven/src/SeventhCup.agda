{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module SeventhCup where

-- Evaluate the six divided-power identities in reverse order.
-- This keeps the proof small even when the input is an actual loop.
open import Cubical.Foundations.Prelude
open import Cubical.Data.Nat using (ℕ; suc; module PlusBis)
open import Cubical.Data.Int.Base using (pos)
open import Cubical.Data.Fin.Base using (toℕ-injective)
open import Cubical.Algebra.Group.Base using (Group₀; GroupStr)
open import Cubical.Algebra.Group.Morphisms
open import Cubical.Algebra.Group.MorphismProperties using (compGroupHom; makeIsGroupHom)
open import Cubical.Algebra.Group.Instances.IntMod using (ℤGroup/_)
open import Cubical.Algebra.Group.ZAction using (_ℤ[_]·_; rUnitℤ·; homPresℤ·)
import Cubical.HITs.SetTruncation as ST
open import Cubical.ZCohomology.Base
open import Cubical.ZCohomology.GroupStructure
open import Cubical.ZCohomology.RingStructure.CupProduct
open import Cubical.ZCohomology.RingStructure.RingLaws using (leftDistr-⌣)
open import JamesThreeLetterProduct using (linear; quadratic; cubic)
open import StemSeven.JamesPowers using (mul; W; quartic; quintic; square; third; fourth; fifth)
open import StemSeven.ProjectiveExtension using (L)
open import StemSeven.FifthRead using (read; word-map; linear-read)
open PlusBis

R = ℤGroup/ 7
module Z = GroupStr (snd R)

open import StemSeven.FifthClass public using (by; reveal)
import StemSeven.FifthClass as Fifth
open import NineJamesPowers using (sextic; sixth)
open import SeventhDividedPower using (septic; seventh)

power : {X : Type₀} → coHom 2 X → coHom 14 X
power a = fst (by 12 a) (fst (by 10 a) (Fifth.power a))

private
  seven-zero : (x : fst R) → pos 7 ℤ[ R ]· x ≡ Z.1g
  seven-zero (0 , _) = toℕ-injective {k = 7} refl
  seven-zero (1 , _) = toℕ-injective {k = 7} refl
  seven-zero (2 , _) = toℕ-injective {k = 7} refl
  seven-zero (3 , _) = toℕ-injective {k = 7} refl
  seven-zero (4 , _) = toℕ-injective {k = 7} refl
  seven-zero (5 , _) = toℕ-injective {k = 7} refl
  seven-zero (6 , _) = toℕ-injective {k = 7} refl
  seven-zero (suc (suc (suc (suc (suc (suc (suc _)))))) , ())

  zero : {A : Group₀} (p : GroupHom A R) (n : ℕ) (x y : fst A)
    → x ≡ pos n ℤ[ A ]· y → isInKer p y → isInKer p x
  zero p n x y eq nil = cong (fst p) eq ∙ homPresℤ· p y (pos n)
    ∙ cong (pos n ℤ[ R ]·_) nil ∙ rUnitℤ· R (pos n)

  module Evaluate {X : Type₀} (p : GroupHom (coHomGr 14 X) R)
    (a : coHom 2 X) (b : coHom 4 X) (c : coHom 6 X) (d : coHom 8 X) (e : coHom 10 X)
    (f : coHom 12 X) (g : coHom 14 X) where
    p12 = compGroupHom (by 12 a) p
    p10 = compGroupHom (by 10 a) p12
    p8 = compGroupHom (by 8 a) p10
    p6 = compGroupHom (by 6 a) p8
    p4 = compGroupHom (by 4 a) p6
    abstract
      chain : a ⌣ a ≡ mul 2 b → a ⌣ b ≡ mul 3 c → a ⌣ c ≡ mul 4 d →
        a ⌣ d ≡ mul 5 e → a ⌣ e ≡ mul 6 f → a ⌣ f ≡ mul 7 g → isInKer p (power a)
      chain h i j k l m = zero p4 2 (fst (by 2 a) a) b (reveal 2 a a ∙ h)
        (zero p6 3 (fst (by 4 a) b) c (reveal 4 a b ∙ i)
          (zero p8 4 (fst (by 6 a) c) d (reveal 6 a c ∙ j)
            (zero p10 5 (fst (by 8 a) d) e (reveal 8 a d ∙ k)
              (zero p12 6 (fst (by 10 a) e) f (reveal 10 a e ∙ l)
                (cong (fst p) (reveal 12 a f ∙ m) ∙ homPresℤ· p g (pos 7) ∙ seven-zero (fst p g))))))

  words-zero : {X : Type₀} (p : GroupHom (coHomGr 14 X) R) (v : X → W) →
    isInKer p (power ST.∣ (λ x → linear (v x)) ∣₂)
  words-zero p v = Evaluate.chain p ST.∣ (λ x → linear (v x)) ∣₂
    ST.∣ (λ x → quadratic (v x)) ∣₂ ST.∣ (λ x → cubic (v x)) ∣₂
    ST.∣ (λ x → quartic (v x)) ∣₂ ST.∣ (λ x → quintic (v x)) ∣₂
    ST.∣ (λ x → sextic (v x)) ∣₂ ST.∣ (λ x → septic (v x)) ∣₂
    (square v) (third v) (fourth v) (fifth v) (sixth v) (seventh v)

abstract
  vanishes : {X : Type₀} (p : GroupHom (coHomGr 14 X) R) (f : X → L) →
    isInKer p (power (read f))
  vanishes p f = cong (λ a → fst p (power a)) (linear-read f)
    ∙ words-zero p (λ x → word-map (f x))
