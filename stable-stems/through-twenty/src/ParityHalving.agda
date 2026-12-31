{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module ParityHalving where

-- A zero parity coordinate is precisely an even class.
open import Cubical.Foundations.Prelude hiding (lift)
open import Cubical.Data.Nat using (ℕ; zero; suc; _·_)
open import Cubical.Data.Int.Base using (pos)
open import Cubical.Data.Sigma using (≡-×)
open import Cubical.Data.Unit using (tt)
import Cubical.HITs.PropositionalTruncation as T
open import Cubical.Algebra.Group.Base using (Group₀; GroupStr)
open import Cubical.Algebra.Group.Morphisms
open import Cubical.Algebra.Group.MorphismProperties
open import Cubical.Algebra.Group.Instances.IntMod using (ℤGroup/_; ℤ/2-elim)
open import Cubical.Algebra.Group.ZAction using (_ℤ[_]·_)
open import StemSeven.Cyclic120 using (module Chart)
open import StemThree.TwoPrimaryReadout using (multiply)
open import ThreeByThree using (Period)
open import Cubical.Data.Empty as Empty using ()
open import Cubical.Data.Nat using (snotz)
import CyclicParityFactor
open IsGroupHom

C₂ = ℤGroup/ 2
private
  module U = GroupStr (snd C₂)
  unit : fst C₂
  unit = 1 , tt

  two : (x : fst C₂) → Period 2 C₂ x
  two = ℤ/2-elim {A = Period 2 C₂} refl refl

module At (A : Group₀) (n : ℕ) where
  open CyclicParityFactor.Even A n
  private
    module A = GroupStr (snd A)
    module V = GroupStr (snd N)
    module C = Chart m N idGroupEquiv

    divide : (k : ℕ) → pos k ℤ[ C₂ ]· unit ≡ U.1g →
      Σ[ l ∈ ℕ ] l · 2 ≡ k
    divide zero p = 0 , refl
    divide (suc zero) p = Empty.rec (snotz (cong fst p))
    divide (suc (suc k)) p = suc (fst v) , cong (λ j → suc (suc j)) (snd v)
      where
      v = divide k (sym (U.·IdL _) ∙ sym (U.·Assoc unit unit (pos k ℤ[ C₂ ]· unit)) ∙ p)

  abstract
    half : (v : fst Whole) → isInKer reduce v →
      Σ[ w ∈ fst Whole ] pos 2 ℤ[ Whole ]· w ≡ v
    half (a , x) p = (A.1g , pos (fst d) ℤ[ N ]· C.generator) ,
      ≡-× (cong (A.1g A.·_) (A.·IdR _) ∙ A.·IdR _ ∙ sym (cong fst p))
        (sym (multiply N C.generator 2 (fst d)) ∙ cong (λ t → pos t ℤ[ N ]· C.generator)
          (Cubical.Data.Nat.·-comm 2 (fst d) ∙ snd d) ∙ C.generates x)
      where
      d : Σ[ l ∈ ℕ ] l · 2 ≡ fst x
      d = divide (fst x) (cong snd p)
