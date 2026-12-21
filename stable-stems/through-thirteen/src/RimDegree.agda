{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module RimDegree where

-- On each of the two sphere quotients the suspended degree-two map
-- acts by doubling. Surjectivity of suspension is enough here.

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Function using (_∘_)
open import Cubical.Foundations.Equiv using (invEq; secEq)
open import Cubical.Data.Nat using (+-comm; ℕ; suc)
open import Cubical.Data.Int.Base using (pos; abs)
open import Cubical.HITs.Sn using (S₊; S₊∙; sphereConnected)
import Cubical.HITs.PropositionalTruncation as T
import Cubical.HITs.SetTruncation as S
open import Cubical.Homotopy.Connected
open import Cubical.Homotopy.Group.Base using (π'; π'Gr; π'∘∙Hom)
open import Cubical.Algebra.Group.Morphisms using (isSurjective)
open import Cubical.Algebra.Group.ZAction using (_ℤ[_]·_)
open import StemSeven.NineRunExcision using (up)
open S using (∣_∣₂)
open import Cubical.HITs.Sn.Degree using (degree; degreeSusp)
open import Cubical.Homotopy.Group.SuspensionMap using (suspMap)
open import StableStems.Range using (module Stem)
open import SuspendedClasses using (pointed)
import HigherStems.ScalarComposition as Scalar
import FreeScalar

abstract
  raised8 : (g : S₊ 6 → S₊ 6) → degree 6 g ≡ degree 14 (up 8 g)
  raised8 g = degreeSusp 6 (up 0 g)
    ∙ degreeSusp 7 (up 1 g)
    ∙ degreeSusp 8 (up 2 g)
    ∙ degreeSusp 9 (up 3 g)
    ∙ degreeSusp 10 (up 4 g)
    ∙ degreeSusp 11 (up 5 g)
    ∙ degreeSusp 12 (up 6 g)
    ∙ degreeSusp 13 (up 7 g)

  raised11 : (g : S₊ 6 → S₊ 6) → degree 6 g ≡ degree 17 (up 11 g)
  raised11 g = raised8 g
    ∙ degreeSusp 14 (up 8 g)
    ∙ degreeSusp 15 (up 9 g)
    ∙ degreeSusp 16 (up 10 g)

  double : (n : ℕ) (d : S₊∙ (suc (suc n)) →∙ S₊∙ (suc (suc n))) →
    degree (suc (suc n)) (fst d) ≡ pos 2 →
    isSurjective (Cubical.Homotopy.Group.SuspensionMap.suspMapπ'Hom {A = S₊∙ (suc n)} 15) →
    (x : π' 17 (S₊∙ (suc (suc n)))) →
    fst (π'∘∙Hom 16 d) x ≡ pos 2 ℤ[ π'Gr 16 (S₊∙ (suc (suc n))) ]· x
  double n d deg onto x = T.rec (S.squash₂ _ _) (λ { (v , t) → subst R t (aux v) }) (onto x)
    where
    R : π' 17 (S₊∙ (suc (suc n))) → Type₀
    R y = fst (π'∘∙Hom 16 d) y ≡ pos 2 ℤ[ π'Gr 16 (S₊∙ (suc (suc n))) ]· y
    agree : ∣ d ∣₂ ≡ ∣ Scalar.degree (suc n) 2 ∣₂
    agree = T.rec (S.squash₂ _ _) (pointed (isConnectedSubtr 3 n (subst (λ j → isConnected j (S₊ (suc (suc n)))) (+-comm 3 n) (sphereConnected (suc (suc n)))))
      d (Scalar.degree (suc n) 2)) (FreeScalar.equal (suc n) (fst d) _ (deg ∙ sym (FreeScalar.value (suc n) 2)))
    aux : (v : π' 16 (S₊∙ (suc n))) → R (fst (Cubical.Homotopy.Group.SuspensionMap.suspMapπ'Hom 15) v)
    aux = S.elim (λ _ → S.isSetPathImplicit) λ u →
      cong (S.map (_∘∙ suspMap 15 u)) agree ∙ Scalar.target-degree u 2

  fourteen : (d : S₊ 6 → S₊ 6) → degree 6 d ≡ pos 2 →
    (x : π' 17 (S₊∙ 14)) → fst (π'∘∙Hom 16 (up 8 d , refl)) x ≡ pos 2 ℤ[ π'Gr 16 (S₊∙ 14) ]· x
  fourteen d e = double 12 (up 8 d , refl) (sym (raised8 d) ∙ e)
    (λ x → let g = fst (Stem.step 3 8) in T.∣ invEq g x , secEq g x ∣₁)

  seventeen : (d : S₊ 6 → S₊ 6) → degree 6 d ≡ pos 2 →
    (x : π' 17 (S₊∙ 17)) → fst (π'∘∙Hom 16 (up 11 d , refl)) x ≡ pos 2 ℤ[ π'Gr 16 (S₊∙ 17) ]· x
  seventeen d e = double 15 (up 11 d , refl) (sym (raised11 d) ∙ e)
    (λ x → let g = fst (Stem.step 0 14) in T.∣ invEq g x , secEq g x ∣₁)
