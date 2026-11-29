{-# OPTIONS --safe --cubical --guardedness #-}

module SyntheticGeometry.BS3.CyclicSmallOrders where

-- A cyclic surjection and the actual finite cardinality force the
-- generator's square/fourth power to be nontrivial.  Integer powers
-- are found constructively in an explicit two/four-element orbit.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Equiv
open import Cubical.Data.Sigma
open import Cubical.Data.Bool using (Bool; false; true; not; notnot)
open import Cubical.Data.Nat using (ℕ; zero; suc)
open import Cubical.Data.Nat.Order using (_≤_; pred-≤-pred; ¬-<-zero)
open import Cubical.Data.Int using (ℤ; pos; negsuc; predℤ)
open import Cubical.Data.FinSet.Base using (FinSet)
open import Cubical.Data.FinSet.Constructors using (isFinSet×)
open import Cubical.Data.FinSet.Cardinality using (card↠Inequality')
open import Cubical.Data.SumFin using (Fin; SumFin2≃Bool)
open import Cubical.Functions.Surjection using (isSurjection)
open import Cubical.Relation.Nullary using (¬_)
import Cubical.HITs.PropositionalTruncation as PT
open import Cubical.Algebra.Group.Base
open import Cubical.Algebra.Group.Morphisms
open import Cubical.Algebra.Group.Instances.Int using (ℤGroup)

module Period {ℓ : Level} (G : Group ℓ) (h : GroupHom ℤGroup G)
  (I : Type₀) (origin : I) (value : I → G .fst) (next prev : I → I)
  (back : (i : I) → next (prev i) ≡ i)
  (at-origin : value origin ≡ GroupStr.1g (G .snd))
  (advance : (i : I) → GroupStr._·_ (G .snd) (value i) (h .fst (pos 1)) ≡ value (next i)) where
  private
    module GG = GroupStr (G .snd)
    module HH = IsGroupHom (h .snd)
    c = h .fst (pos 1)

  retreat : (i : I) → value (prev i) ≡ GG._·_ (value i) (GG.inv c)
  retreat i = sym (GG.·IdR (value (prev i)))
    ∙ cong (GG._·_ (value (prev i))) (sym (GG.·InvR c))
    ∙ GG.·Assoc (value (prev i)) c (GG.inv c)
    ∙ cong (λ x → GG._·_ x (GG.inv c)) (advance (prev i) ∙ cong value (back i))

  positive : (n : ℕ) → Σ[ i ∈ I ] value i ≡ h .fst (pos n)
  positive zero = origin , (at-origin ∙ sym HH.pres1)
  positive (suc n) = next i , (sym (advance i)
    ∙ cong (λ x → GG._·_ x c) p ∙ sym (HH.pres· (pos n) (pos 1)))
    where
    i = positive n .fst
    p = positive n .snd

  backwards : (z : ℤ) → (Σ[ i ∈ I ] value i ≡ h .fst z)
    → Σ[ i ∈ I ] value i ≡ h .fst (predℤ z)
  backwards z (i , p) = prev i , (retreat i
    ∙ cong (λ x → GG._·_ x (GG.inv c)) p
    ∙ cong (GG._·_ (h .fst z)) (sym (HH.presinv (pos 1)))
    ∙ sym (HH.pres· z (negsuc 0)))

  negative : (n : ℕ) → Σ[ i ∈ I ] value i ≡ h .fst (negsuc n)
  negative zero = backwards (pos 0) (positive zero)
  negative (suc n) = backwards (negsuc n) (negative n)

  find : (z : ℤ) → Σ[ i ∈ I ] value i ≡ h .fst z
  find (pos n) = positive n
  find (negsuc n) = negative n

  covers : isSurjection (h .fst) → isSurjection value
  covers onto g = PT.map (λ { (z , p) → find z .fst , (find z .snd ∙ p) }) (onto g)

private
  two : FinSet ℓ-zero
  two = Bool , (2 , PT.∣ invEquiv SumFin2≃Bool ∣₁)
  four : FinSet ℓ-zero
  four = (Bool × Bool) , isFinSet× two two

module Four {ℓ : Level} (G : Group ℓ) (h : GroupHom ℤGroup G)
  (onto : isSurjection (h .fst)) (size : PT.∥ G .fst ≃ Fin 4 ∥₁) where
  private
    open GroupStr (G .snd)
    c = h .fst (pos 1)
  square-nontrivial : ¬ (_·_ c c ≡ 1g)
  square-nontrivial square = ¬-<-zero (pred-≤-pred (pred-≤-pred bound))
    where
    value : Bool → G .fst
    value false = 1g
    value true = c
    advance : (b : Bool) → value b · c ≡ value (not b)
    advance false = ·IdL c
    advance true = square
    module Cover = Period G h Bool false value not not notnot refl advance using (covers)
    bound : 4 ≤ 2
    bound = card↠Inequality' two (G .fst , (4 , size)) value (Cover.covers onto)

module Eight {ℓ : Level} (G : Group ℓ) (h : GroupHom ℤGroup G)
  (onto : isSurjection (h .fst)) (size : PT.∥ G .fst ≃ Fin 8 ∥₁) where
  private
    open GroupStr (G .snd)
    c = h .fst (pos 1)
  fourth-nontrivial : ¬ (_·_ (_·_ c c) (_·_ c c) ≡ 1g)
  fourth-nontrivial fourth = ¬-<-zero
    (pred-≤-pred (pred-≤-pred (pred-≤-pred (pred-≤-pred bound))))
    where
    Index = Bool × Bool
    value : Index → G .fst
    value (false , false) = 1g
    value (false , true) = c
    value (true , false) = c · c
    value (true , true) = (c · c) · c
    next prev : Index → Index
    next (false , false) = false , true
    next (false , true) = true , false
    next (true , false) = true , true
    next (true , true) = false , false
    prev (false , false) = true , true
    prev (false , true) = false , false
    prev (true , false) = false , true
    prev (true , true) = true , false
    back : (i : Index) → next (prev i) ≡ i
    back (false , false) = refl
    back (false , true) = refl
    back (true , false) = refl
    back (true , true) = refl
    advance : (i : Index) → value i · c ≡ value (next i)
    advance (false , false) = ·IdL c
    advance (false , true) = refl
    advance (true , false) = refl
    advance (true , true) = sym (·Assoc (c · c) c c) ∙ fourth
    module Cover = Period G h Index (false , false) value next prev back refl advance using (covers)
    bound : 8 ≤ 4
    bound = card↠Inequality' four (G .fst , (8 , size)) value (Cover.covers onto)
