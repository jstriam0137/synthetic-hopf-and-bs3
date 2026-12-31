{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module AdjacentHopfParity where

-- Adjacent suspension kernels of order two. A secondary invariant
-- P on B descends to C and reads its kernel. The primary invariant
-- H then reads precisely what is lost between A and the quotient.
open import Cubical.Foundations.Prelude
open import Cubical.Data.Sum as Sum using (_⊎_)
open import Cubical.Data.Sigma using (_×_)
import Cubical.Data.Empty as Empty
open import Cubical.Relation.Nullary using (¬_)
import Cubical.HITs.PropositionalTruncation as T
open import Cubical.Algebra.Group.Base using (Group₀; GroupStr)
open import Cubical.Algebra.Group.Morphisms
open import Cubical.Algebra.Group.MorphismProperties using (compGroupHom)
import JamesDifferential
import ParityAndQuotient
open IsGroupHom
open GroupStr using (1g; is-set)

module At {A B C D U V : Group₀}
  (a : GroupHom A B) (b : GroupHom B C) (c : GroupHom C D)
  (H : GroupHom A U) (P : GroupHom B V)
  (u : fst U) (casesU : (x : fst U) → (x ≡ 1g (snd U)) ⊎ (x ≡ u))
  (v : fst V) (casesV : (x : fst V) → (x ≡ 1g (snd V)) ⊎ (x ≡ v))
  (monic : isInjective a) (ontoB : isSurjective b) (ontoC : isSurjective c)
  (suspends : (x : fst A) → isInKer P (fst a x))
  (exact : (x : fst B) → isInKer P x → isInIm a x)
  (g : fst B) (w : fst C) (dies : isInKer b g) (zero : isInKer c w)
  (kernelB : (x : fst B) → isInKer b x → T.∥ (x ≡ 1g (snd B)) ⊎ (x ≡ g) ∥₁)
  (kernelC : (x : fst C) → isInKer c x → (x ≡ 1g (snd C)) ⊎ (x ≡ w))
  (lifted : isInIm a g)
  (reads : (x : fst A) → fst a x ≡ g → ¬ isInKer H x)
  (sees : (x : fst B) → fst b x ≡ w → ¬ isInKer P x) where

  s = compGroupHom a (compGroupHom b c)

  private
    abstract
      same : (x : fst B) → isInKer b x → isInKer P x
      same x k = T.rec (is-set (snd V) _ _) (Sum.rec
        (λ q → cong (fst P) q ∙ pres1 (snd P))
        (λ q → T.rec (is-set (snd V) _ _) (λ { (v , t) →
          cong (fst P) (q ∙ sym t) ∙ suspends v }) lifted))
        (kernelB x k)

  module Descend = JamesDifferential.Along.Onto b P same ontoB
  parity = Descend.hom
  private
    abstract
      detects : ¬ isInKer parity w
      detects k = T.rec Empty.isProp⊥ (λ { (y , p) → sees y p
        (sym (Descend.triangle y) ∙ cong (fst parity) p ∙ k) }) (ontoB w)

      high : (x : fst C) → isInKer c x → isInKer parity x → x ≡ 1g (snd C)
      high x k p = Sum.rec (λ q → q)
        (λ q → Empty.rec (detects (cong (fst parity) (sym q) ∙ p))) (kernelC x k)

  module Upper = ParityAndQuotient.At c parity v casesV ontoC high T.∣ w , zero , detects ∣₁

  abstract
    surjective : isSurjective s
    surjective y = let x , p , q = Upper.lift y in T.rec T.squash₁ (λ { (z , r) → T.map
      (λ { (t , h) → t , cong (fst c) (cong (fst b) h ∙ r) ∙ q })
      (exact z (sym (Descend.triangle z) ∙ cong (fst parity) r ∙ p)) }) (ontoB x)

    in-kernel : (x : fst A) → isInKer s x → isInKer b (fst a x)
    in-kernel x p = Sum.rec (λ z → z) (λ q → Empty.rec (sees _ q (suspends x))) (kernelC _ p)

    low : (x : fst A) → isInKer s x → isInKer H x → x ≡ 1g (snd A)
    low x p k = T.rec (is-set (snd A) _ _) (Sum.rec (monic x)
      (λ q → Empty.rec (reads x q k))) (kernelB _ (in-kernel x p))

    hit : T.∥ Σ[ x ∈ fst A ] isInKer s x × (¬ isInKer H x) ∥₁
    hit = T.map (λ { (x , q) → x , cong (fst c) (cong (fst b) q ∙ dies)
      ∙ pres1 (snd c) , reads x q }) lifted

  module Lower = ParityAndQuotient.At s H u casesU surjective low hit
