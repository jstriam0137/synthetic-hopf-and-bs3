{-# OPTIONS --safe --cubical --guardedness #-}
module DivisibleKernelImage where

-- A class which factors after applying a comparison also factors
-- after multiplication by the odd part of the exponent, whenever
-- every kernel class has a half in the kernel.
open import Cubical.Foundations.Prelude
open import Cubical.Data.Nat using (ℕ; zero; suc; _·_; _^_)
open import Cubical.Data.Int.Base using (pos)
open import Cubical.Data.Sigma using (_×_)
import Cubical.HITs.PropositionalTruncation as T
open import Cubical.Algebra.Group.Base using (Group₀; GroupStr)
open import Cubical.Algebra.Group.Morphisms
open import Cubical.Algebra.Group.MorphismProperties using (compGroupHom)
open import Cubical.Algebra.Group.ZAction using (_ℤ[_]·_; homPresℤ·)
open import ThreeByThree using (Period)
open import StemSeven.TorsionTransfer using (Comm; module Torsion)
open import StemThree.TwoPrimaryReadout using (multiply)
open IsGroupHom

module At {A B : Group₀} (c : Comm A) (d : GroupHom A B)
  (halve : (x : fst A) → isInKer d x →
    T.∥ Σ[ y ∈ fst A ] isInKer d y × (pos 2 ℤ[ A ]· y ≡ x) ∥₁)
  (r k : ℕ) (bound : (x : fst A) → Period (r · (2 ^ k)) A x) where
  private
    module X = GroupStr (snd A)
    module Y = GroupStr (snd B)
    scale = Torsion.scale A c r

    abstract
      divide : (n : ℕ) (x : fst A) → isInKer d x →
        T.∥ Σ[ y ∈ fst A ] pos (2 ^ n) ℤ[ A ]· y ≡ x ∥₁
      divide zero x q = T.∣ x , X.·IdR x ∣₁
      divide (suc n) x q = T.rec T.squash₁ (λ { (v , t , p) → T.map
        (λ { (z , s) → z , multiply A z 2 (2 ^ n) ∙ cong (pos 2 ℤ[ A ]·_) s ∙ p })
        (divide n v t) }) (halve x q)

  abstract
    kernel : (x : fst A) → isInKer d x → Period r A x
    kernel x q = T.rec (X.is-set _ _) (λ { (z , s) →
      cong (fst scale) (sym s) ∙ sym (multiply A z r (2 ^ k)) ∙ bound z }) (divide k x q)

    agree : (x y : fst A) → fst d x ≡ fst d y → fst scale x ≡ fst scale y
    agree x y q = sym (X.·IdL _) ∙ cong (X._· fst scale x)
      (sym (X.·InvR (fst scale y)))
      ∙ sym (X.·Assoc _ _ _) ∙ cong (fst scale y X.·_)
        (sym (cong (X._· fst scale x) (presinv (snd scale) y))
          ∙ sym (pres· (snd scale) (X.inv y) x)
          ∙ kernel (X.inv y X.· x)
            (pres· (snd d) _ _ ∙ cong₂ Y._·_ (presinv (snd d) y) q ∙ Y.·InvL _))
      ∙ X.·IdR _

    image : {C : Group₀} (f : GroupHom C A) (x : fst A) →
      isInIm (compGroupHom f d) (fst d x) → isInIm f (fst scale x)
    image {C} f x = T.map (λ { (v , t) → pos r ℤ[ C ]· v ,
      homPresℤ· f v (pos r) ∙ agree (fst f v) x t })
