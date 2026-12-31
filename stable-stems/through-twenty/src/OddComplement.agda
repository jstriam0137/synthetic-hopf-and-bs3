{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality #-}
module OddComplement where

-- Odd torsion in a finitely generated group splits off without
-- a list of generators. Exactly two small odd primes are allowed
-- by the input here, with no restriction on the power of two.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Isomorphism using (iso; isoToIsEquiv)
open import Cubical.Data.Nat using (ℕ; suc; zero; _·_)
open import Cubical.Data.Int.Base using (pos)
open import Cubical.Data.Sigma using (Σ≡Prop)
import Cubical.HITs.PropositionalTruncation as T
open import Cubical.Algebra.Group.Base using (GroupStr)
open import Cubical.Algebra.Group.Morphisms using (IsGroupHom; GroupEquiv; isInIm)
open import Cubical.Algebra.Group.MorphismProperties using (makeIsGroupHom)
open import Cubical.Algebra.Group.Subgroup using (kerGroup≡)
open import Cubical.Algebra.Group.ZAction using (homPresℤ·; rUnitℤ·)
open import Cubical.Algebra.AbGroup.Base
open import GeneratedFrames using (Generated)
open import StemSeven.TorsionTransfer using (module Torsion)
open import StemThree.TwoPrimaryReadout using (multiply)
open import PrimeTransfer using (Reduced)
open import DyadicPowers using (module At)
import DyadicSplitting
import SmallPrimeTest
import OddScalar
open IsGroupHom

module For (V : AbGroup ℓ-zero) (r : ℕ) where
  module A = AbGroupStr (snd V)
  open DyadicSplitting.For V r using (G; Halves; Cancels; finite-cancel; L)
  open At V
  module P = SmallPrimeTest.Test G
  open P using (times; Period; Clear; Away)
  module I = OddScalar.Image V V (mul r)
  module U = Torsion G A.+Comm 15

  module Bound (gen : Generated V) (divide : Halves) where
    abstract
      exponent : T.∥ Σ[ k ∈ ℕ ] ((x : fst V) → Period (suc (2 · k)) (D r x)) ∥₁
      exponent = I.bound gen (λ x → T.map
        (λ { (v , t) → v , cong (D r v A.+_) (A.+IdR _) ∙ t }) (divide x))

      clear-two : (x : fst V) (m : ℕ) → Clear 2 (times m (D r x))
      clear-two x m n p = finite-cancel gen divide _ T.∣ times n (times m x) ,
        homPresℤ· (mul r) _ (pos n) ∙ cong (times n) (homPresℤ· (mul r) x (pos m)) ∣₁
        (cong (times n (times m (D r x)) A.+_) (sym (A.+IdR _)) ∙ p)

  private
    abstract
      clear-prime : (p q : ℕ) → p · q ≡ 15 → Reduced p G → (x : fst V) → Clear p (times 15 x)
      clear-prime p q e small x n t = sym path ∙ small _ (cong (times p) path ∙ t)
        where
        path : times p (times q (times n x)) ≡ times n (times 15 x)
        path = sym (multiply G (times n x) p q)
          ∙ cong (λ j → times j (times n x)) e
          ∙ sym (homPresℤ· (Torsion.scale G A.+Comm n) x (pos 15))

      im : (x : fst V) → Period 15 x → (n : ℕ) → isInIm (mul n) x
      im x t zero = T.∣ x , refl ∣₁
      im x t (suc n) = T.map (λ { (w , u) → w , cong₂ A._+_ u u
        ∙ sym (cong (times 8 x A.+_) (A.+IdR _))
        ∙ sym (multiply G x 2 8) ∙ cong (x A.+_) t ∙ A.+IdR _ })
        (im (times 8 x) (sym (homPresℤ· (Torsion.scale G A.+Comm 8) x (pos 15))
          ∙ cong (times 8) t ∙ rUnitℤ· G (pos 8)) n)

  module AtPrimes (gen : Generated V) (divide : Halves) (away : Away)
    (three : Reduced 3 G) (five : Reduced 5 G) where
    module B = Bound gen divide

    abstract
      kill : (x : fst V) → Period 15 (D r x)
      kill x = T.rec (A.is-set _ _) (λ { (k , e) →
        P.At.vanish away (times 15 (D r x)) (B.clear-two x 15)
          (clear-prime 3 5 refl three (D r x)) (clear-prime 5 3 refl five (D r x))
          (2 · k) (sym (homPresℤ· U.scale _ (pos (suc (2 · k))))
            ∙ cong (times 15) (e x) ∙ rUnitℤ· G (pos 15)) }) B.exponent

      on-image : (x : fst L) → Period 15 (fst x)
      on-image (x , h) = T.rec (A.is-set _ _) (λ { (y , p) → cong (times 15) (sym p) ∙ kill y }) h

    identify : GroupEquiv U.group L
    identify = ((λ x → fst x , im (fst x) (snd x) r) , isoToIsEquiv
      (iso _ (λ x → fst x , on-image x) (λ _ → Σ≡Prop (λ _ → T.squash₁) refl)
        (λ _ → kerGroup≡ U.scale refl))) , makeIsGroupHom (λ _ _ → Σ≡Prop (λ _ → T.squash₁) refl)
