{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module StemSeven.FifthClass where

-- Evaluate the four divided-power identities in reverse order.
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

R = ℤGroup/ 5
module Z = GroupStr (snd R)

module _ {X : Type₀} where
  opaque
    by : (n : ℕ) → coHom 2 X → GroupHom (coHomGr n X) (coHomGr (2 +' n) X)
    by n a = (a ⌣_) , makeIsGroupHom (leftDistr-⌣ 2 n a)
    reveal : (n : ℕ) (a : coHom 2 X) (b : coHom n X) → fst (by n a) b ≡ a ⌣ b
    reveal n a b = refl

  power : coHom 2 X → coHom 10 X
  power a = fst (by 8 a) (fst (by 6 a) (fst (by 4 a) (fst (by 2 a) a)))

private
  five-zero : (x : fst R) → pos 5 ℤ[ R ]· x ≡ Z.1g
  five-zero (0 , _) = toℕ-injective {k = 5} refl
  five-zero (1 , _) = toℕ-injective {k = 5} refl
  five-zero (2 , _) = toℕ-injective {k = 5} refl
  five-zero (3 , _) = toℕ-injective {k = 5} refl
  five-zero (4 , _) = toℕ-injective {k = 5} refl
  five-zero (suc (suc (suc (suc (suc _)))) , ())

  zero : {A : Group₀} (p : GroupHom A R) (n : ℕ) (x y : fst A)
    → x ≡ pos n ℤ[ A ]· y → isInKer p y → isInKer p x
  zero p n x y eq nil = cong (fst p) eq ∙ homPresℤ· p y (pos n)
    ∙ cong (pos n ℤ[ R ]·_) nil ∙ rUnitℤ· R (pos n)

  module Evaluate {X : Type₀} (p : GroupHom (coHomGr 10 X) R)
    (a : coHom 2 X) (b : coHom 4 X) (c : coHom 6 X) (d : coHom 8 X) (e : coHom 10 X) where
    p8 = compGroupHom (by 8 a) p
    p6 = compGroupHom (by 6 a) p8
    p4 = compGroupHom (by 4 a) p6
    abstract
      chain : a ⌣ a ≡ mul 2 b → a ⌣ b ≡ mul 3 c → a ⌣ c ≡ mul 4 d →
        a ⌣ d ≡ mul 5 e → isInKer p (power a)
      chain h i j k = zero p4 2 (fst (by 2 a) a) b (reveal 2 a a ∙ h)
        (zero p6 3 (fst (by 4 a) b) c (reveal 4 a b ∙ i)
          (zero p8 4 (fst (by 6 a) c) d (reveal 6 a c ∙ j)
            (cong (fst p) (reveal 8 a d ∙ k) ∙ homPresℤ· p e (pos 5) ∙ five-zero (fst p e))))

  words-zero : {X : Type₀} (p : GroupHom (coHomGr 10 X) R) (v : X → W) →
    isInKer p (power ST.∣ (λ x → linear (v x)) ∣₂)
  words-zero p v = Evaluate.chain p ST.∣ (λ x → linear (v x)) ∣₂
    ST.∣ (λ x → quadratic (v x)) ∣₂ ST.∣ (λ x → cubic (v x)) ∣₂
    ST.∣ (λ x → quartic (v x)) ∣₂ ST.∣ (λ x → quintic (v x)) ∣₂
    (square v) (third v) (fourth v) (fifth v)

abstract
  vanishes : {X : Type₀} (p : GroupHom (coHomGr 10 X) R) (f : X → L) →
    isInKer p (power (read f))
  vanishes p f = cong (λ a → fst p (power a)) (linear-read f)
    ∙ words-zero p (λ x → word-map (f x))
