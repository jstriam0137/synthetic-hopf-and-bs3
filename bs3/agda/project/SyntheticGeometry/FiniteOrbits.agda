{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module SyntheticGeometry.FiniteOrbits where

-- An actual finite orbit over a connected finite-group classifier is a
-- finite set when its stabilizers are trivial.  The finite quotient is
-- constructed from the fibre at the origin and its decidable path test.

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Function
open import Cubical.Foundations.Equiv
open import Cubical.Foundations.HLevels
open import Cubical.Foundations.Isomorphism
open import Cubical.Data.Sigma
open import Cubical.Data.Bool using (true; false)
open import Cubical.Data.Unit using (isContr→≃Unit)
import Cubical.Data.Empty as Empty
open import Cubical.Data.FinSet.Base
open import Cubical.Data.FinSet.Properties
open import Cubical.Data.FinSet.Constructors
import Cubical.Data.FinSet.Quotients as FinQ
open import Cubical.Relation.Nullary
import Cubical.Relation.Nullary.DecidablePropositions as DP
open import Cubical.Relation.Binary using (module BinaryRelation)
open BinaryRelation using (isEquivRel; equivRel)
import Cubical.HITs.PropositionalTruncation as PT
import Cubical.HITs.SetQuotients as Q
open import Cubical.Homotopy.Connected
open import SyntheticGeometry.LoopRelations using (mere-path)

private
  variable ℓA ℓB ℓP : Level

dec-proposition : {P : Type ℓP} → isProp P → Dec P → DP.isDecProp P
dec-proposition prop (yes p) = true , isContr→≃Unit (p , prop p)
dec-proposition prop (no p) = false , Empty.uninhabEquiv p (idfun _)

module FiniteImage {A : Type ℓA} {B : Type ℓB}
  (finite : isFinSet A) (set-B : isSet B) (f : A → B)
  (onto : (b : B) → PT.∥ fiber f b ∥₁)
  (test : (x y : A) → Dec (f x ≡ f y)) where

  Rel : A → A → Type ℓB
  Rel x y = f x ≡ f y
  relation : isEquivRel Rel
  relation = equivRel (λ _ → refl) (λ _ _ → sym) (λ _ _ _ → _∙_)
  induced : A Q./ Rel → B
  induced = Q.rec set-B f (λ _ _ → idfun _)
  injective : (x y : A Q./ Rel) → induced x ≡ induced y → x ≡ y
  injective = Q.elimProp2 (λ x y → isPropΠ (λ _ → Q.squash/ x y))
    (λ x y → Q.eq/ x y)
  fiber-prop : (b : B) → isProp (fiber induced b)
  fiber-prop b (x , p) (y , q) = Σ≡Prop (λ _ → set-B _ _)
    (injective x y (p ∙ sym q))
  induced-equiv : (A Q./ Rel) ≃ B
  induced-equiv .fst = induced
  induced-equiv .snd .equiv-proof b = inhProp→isContr
    (PT.rec (fiber-prop b) (λ { (a , p) → Q.[ a ] , p }) (onto b)) (fiber-prop b)
  finite-image : isFinSet B
  finite-image = EquivPresIsFinSet induced-equiv
    (FinQ.isFinSetQuot (A , finite) Rel relation
      (λ x y → dec-proposition (set-B _ _) (test x y)))

module Free {B : Type ℓB} (b : B) (connected : isConnected 2 B)
  (loops-finite : isFinSet (b ≡ b)) (P : B → Type ℓP)
  (fibre-finite : isFinSet (P b))
  (free : (v : P b) (q : b ≡ b) → subst P q v ≡ v → q ≡ refl) where

  fibres-finite : (x : B) → isFinSet (P x)
  fibres-finite x = PT.rec isPropIsFinSet
    (λ p → subst (λ x → isFinSet (P x)) p fibre-finite) (mere-path connected b x)

  fibres-set : (x : B) → isSet (P x)
  fibres-set x = isFinSet→isSet (fibres-finite x)

  base-groupoid : isGroupoid B
  base-groupoid u v = PT.rec isPropIsSet
    (λ p → subst (λ u → isSet (u ≡ v)) p
      (PT.rec isPropIsSet (λ q → subst (λ v → isSet (b ≡ v)) q
        (isFinSet→isSet loops-finite)) (mere-path connected b v)))
    (mere-path connected b u)

  total-groupoid : isGroupoid (Σ B P)
  total-groupoid = isGroupoidΣ base-groupoid (λ x → isSet→isGroupoid (fibres-set x))

  private
    origin-loops : (v : P b) (p : Path (Σ B P) (b , v) (b , v)) → p ≡ refl
    origin-loops v p = sym (secEq e p)
      ∙ cong (e .fst) (Σ≡Prop (λ q → fibres-set b _ _)
        (free v (code .fst) (code .snd)))
      ∙ secEq e refl
      where
      e = ΣPathTransport≃PathΣ (b , v) (b , v)
      code = invEq e p

    all-loops : (z : Σ B P) (p : z ≡ z) → p ≡ refl
    all-loops (x , v) = PT.rec
      (isPropΠ (λ p → total-groupoid (x , v) (x , v) p refl))
      (λ q → subst (λ x → (v : P x) (p : Path (Σ B P) (x , v) (x , v)) → p ≡ refl)
        q origin-loops v) (mere-path connected b x)

  orbit-set : isSet (Σ B P)
  orbit-set x y p = J (λ y p → (q : x ≡ y) → p ≡ q)
    (λ q → sym (all-loops x q)) p

  origin-paths-finite : (v w : P b) → isFinSet (Path (Σ B P) (b , v) (b , w))
  origin-paths-finite v w = EquivPresIsFinSet (ΣPathTransport≃PathΣ (b , v) (b , w))
    (isFinSetΣ ((b ≡ b) , loops-finite)
      (λ q → _ , isFinSet≡ (P b , fibre-finite) (subst P q v) w))

  origin-onto : (z : Σ B P) → PT.∥ fiber (λ v → b , v) z ∥₁
  origin-onto (x , v) = PT.rec PT.squash₁
    (λ q → subst (λ x → (v : P x) → PT.∥ fiber (λ v → b , v) (x , v) ∥₁)
      q (λ v → PT.∣ v , refl ∣₁) v) (mere-path connected b x)

  finite-orbit : isFinSet (Σ B P)
  finite-orbit = FiniteImage.finite-image fibre-finite orbit-set (λ v → b , v)
    origin-onto (λ v w → isFinProp→Dec (origin-paths-finite v w) (orbit-set _ _))
