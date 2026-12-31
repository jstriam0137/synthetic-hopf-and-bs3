{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality #-}
module OrderedFiniteKernel where

-- An enumeration of a group and of the image of a homomorphism gives
-- an actual enumeration of the kernel. The codomain need not be finite.

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Equiv using (_≃_; compEquiv; invEq; secEq; retEq)
open import Cubical.Foundations.Isomorphism using (iso; isoToEquiv)
open import Cubical.Data.Nat using (ℕ; suc; _+_; _·_; +-suc; ·-comm)
open import Cubical.Data.Nat.Order using (_<_)
open import Cubical.Data.Fin.Base using (Fin)
open import Cubical.Data.Fin.Properties using (discreteFin; pigeonhole)
open import Cubical.Data.Sigma using (Σ≡Prop)
open import Cubical.Relation.Nullary using (¬_; yes; no; Discrete; EquivPresDiscrete)
open import Cubical.Relation.Nullary.HLevels using (isPropDiscrete)
import Cubical.Data.Empty as Empty
import Cubical.HITs.PropositionalTruncation as T
open import Cubical.Algebra.Group.Base using (GroupStr; Group₀)
open import Cubical.Algebra.Group.Morphisms
open import Cubical.Algebra.Group.MorphismProperties using (makeIsGroupHom; isSetKer)
open import Cubical.Algebra.Group.Subgroup using (kerGroup≡; imGroup)
open import StemThree.FiniteFamilyBound using (Bound; isPropBound)
open import StemThree.BoundTransfers using (fin-bound; equivalence-bound; group-extension)
open import StemThree.BoundExhaustion using (finite-equivalence)
open import FiniteQuotientFamily using (module Search)
open import FiniteKernelLift using (Family)
import FiniteKernelOrder
open IsGroupHom

module Along {G H : Group₀} (f : GroupHom G H) (onto : isSurjective f)
  (m n : ℕ) (g : Fin (suc m · suc n) ≃ fst G) (h : T.∥ Fin (suc n) ≃ fst H ∥₁) where
  private
    module A = GroupStr (snd G)
    module B = GroupStr (snd H)
    disc : Discrete (fst H)
    disc = T.rec isPropDiscrete (λ e → EquivPresDiscrete e discreteFin) h

    upper : Bound (suc n) (fst H)
    upper = T.rec (isPropBound _ _) (λ e → equivalence-bound e (fin-bound _)) h

    take : fst G → Ker f
    take x with disc (fst f x) B.1g
    ... | yes t = x , t
    ... | no _ = A.1g , pres1 (snd f)
    fixes : (x : Ker f) → take (fst x) ≡ x
    fixes (x , e) with disc (fst f x) B.1g
    ... | yes _ = kerGroup≡ f refl
    ... | no t = Empty.rec (t e)

    listed : Fin (suc m · suc n) → Ker f
    listed i = take (fst g i)
    covers : (x : Ker f) → T.∥ Σ[ i ∈ Fin (suc m · suc n) ] listed i ≡ x ∥₁
    covers x = T.∣ invEq g (fst x) , cong take (secEq g _) ∙ fixes x ∣₁

    decide : Discrete (Ker f)
    decide x y with EquivPresDiscrete g discreteFin (fst x) (fst y)
    ... | yes t = yes (kerGroup≡ f t)
    ... | no t = no (λ e → t (cong fst e))

    abstract
      large : ¬ Bound m (Ker f)
      large b = T.rec Empty.isProp⊥ (λ { (v , t) →
        let i , j , different , e = pigeonhole strict v
        in different (sym (retEq g i) ∙ cong (invEq g) (t i j e) ∙ retEq g j) })
        (group-extension f (λ k r → upper k (λ i → fst f (r i)))
          b _ (fst g))
        where
        strict : suc n · m < suc m · suc n
        strict = n , +-suc n _ ∙ cong (λ j → suc (n + j)) (·-comm (suc n) m)

      distinct : Family (suc m) (Ker f)
      distinct = Search.family _ listed covers (λ i j → decide (listed i) (listed j)) m large

  abstract
    table : Fin (suc m) ≃ Ker f
    table = fst distinct , finite-equivalence (isSetKer f)
      (T.rec (isPropBound _ _) (FiniteKernelOrder.Along.bound f onto {suc m} {n} g) h) (fst distinct) (snd distinct)

module FromImage {G H : Group₀} (f : GroupHom G H) (m n : ℕ)
    (g : Fin (suc m · suc n) ≃ fst G) (b : T.∥ Fin (suc n) ≃ Im f ∥₁) where
  private
    p : GroupHom G (imGroup f)
    p = (λ x → fst f x , T.∣ x , refl ∣₁) , makeIsGroupHom
      (λ x y → Σ≡Prop (λ _ → T.squash₁) (pres· (snd f) x y))

    onto : isSurjective p
    onto (y , t) = T.map (λ { (x , e) → x , Σ≡Prop (λ _ → T.squash₁) e }) t

    identify : Ker p ≃ Ker f
    identify = isoToEquiv (iso (λ { (x , e) → x , cong fst e })
      (λ { (x , e) → x , Σ≡Prop (λ _ → T.squash₁) e })
      (λ _ → kerGroup≡ f refl) (λ _ → kerGroup≡ p refl))

  abstract
    table : Fin (suc m) ≃ Ker f
    table = compEquiv (Along.table p onto m n g b) identify
