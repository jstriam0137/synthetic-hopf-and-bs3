{-# OPTIONS --safe --cubical --guardedness #-}
module FiniteKernelLift where

-- Finite lower bounds go backwards through a surjection. A chosen
-- nonidentity kernel element doubles the number of distinct lifts.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Isomorphism using (Iso)
open import Cubical.Foundations.Equiv using (_≃_; invEq; retEq)
open import Cubical.Data.Nat using (ℕ; _·_)
open import Cubical.Data.Fin.Base using (Fin)
open import Cubical.Data.Fin.Properties using (Iso-Fin×Fin-Fin·)
open import Cubical.Data.Sigma using (_×_; ≡-×)
open import Cubical.Relation.Nullary using (¬_)
import Cubical.Data.Empty as Empty
import Cubical.HITs.PropositionalTruncation as T
open import Cubical.Algebra.Group.Base using (GroupStr; Group₀)
open import Cubical.Algebra.Group.Morphisms
open import Cubical.Algebra.Group.MorphismProperties using (isPropIsInjective)
open import Cubical.Algebra.Group.Properties using (module GroupTheory)
open import StemThree.FiniteFamilyBound using (Bound; finite-choice)
open import StemThree.BoundExhaustion using (exhausts)
open IsGroupHom

Family : ℕ → Type₀ → Type₀
Family n X = Σ[ v ∈ (Fin n → X) ] ({i j : Fin n} → v i ≡ v j → i ≡ j)

private
  module Pair (m n : ℕ) {X : Type₀} (v : Fin m × Fin n → X)
    (inj : {i j : Fin m × Fin n} → v i ≡ v j → i ≡ j) where
    module I = Iso (Iso-Fin×Fin-Fin· {m} {n})
    indexed : Family (m · n) X
    indexed = (λ k → v (I.inv k)) , λ {i} {j} p →
      sym (I.sec i) ∙ cong I.fun (inj p) ∙ I.sec j

chart : (m n : ℕ) {X : Type₀} → (Fin m × Fin n) ≃ X → Family (m · n) X
chart m n e = Pair.indexed m n (fst e)
  (λ {i} {j} p → sym (retEq e i) ∙ cong (invEq e) p ∙ retEq e j)

module Along {G H : Group₀} (f : GroupHom G H) (onto : isSurjective f) where
  private
    module A = GroupStr (snd G)
    module B = GroupStr (snd H)

  module With {n : ℕ} (a : Family n (fst H)) where
    private
      Lifts = (i : Fin n) → Σ[ x ∈ fst G ] fst f x ≡ fst a i
      lifts : T.∥ Lifts ∥₁
      lifts = finite-choice {l = n} {P = λ i → Σ[ x ∈ fst G ] fst f x ≡ fst a i} (λ i → onto (fst a i))

    module At (w : fst G) (k : isInKer f w) (live : ¬ (w ≡ A.1g)) where
      private
        code : Fin 2 → fst G
        code (0 , _) = A.1g
        code (1 , _) = w
        code (2 , ())

        zero : (i : Fin 2) → isInKer f (code i)
        zero (0 , _) = pres1 (snd f)
        zero (1 , _) = k
        zero (2 , ())

        separate : (i j : Fin 2) → code i ≡ code j → i ≡ j
        separate (0 , _) (0 , _) p = refl
        separate (0 , _) (1 , _) p = Empty.rec (live (sym p))
        separate (1 , _) (0 , _) p = Empty.rec (live p)
        separate (1 , _) (1 , _) p = refl
        separate (2 , ()) _ p
        separate _ (2 , ()) p

        module Lifted (s : Lifts) where
          v : Fin 2 × Fin n → fst G
          v (i , j) = code i A.· fst (s j)
          read : (i : Fin 2) (j : Fin n) → fst f (v (i , j)) ≡ fst a j
          read i j = pres· (snd f) (code i) (fst (s j))
            ∙ cong₂ B._·_ (zero i) (snd (s j)) ∙ B.·IdL _
          inj : {x y : Fin 2 × Fin n} → v x ≡ v y → x ≡ y
          inj {i , j} {r , t} p = ≡-× (separate i r
            (GroupTheory.·CancelR G (fst (s j)) (p ∙ cong (λ z → v (r , z)) (sym e)))) e
            where
            e : j ≡ t
            e = snd a (sym (read i j) ∙ cong (fst f) p ∙ read r t)

      abstract
        double : T.∥ Family (2 · n) (fst G) ∥₁
        double = T.map (λ s → Pair.indexed 2 n (Lifted.v s) (Lifted.inj s)) lifts

    private
      abstract
        mono : Bound n (fst G) → Lifts → isInjective f
        mono small s x p = T.rec2 (A.is-set _ _) (λ { (i , u) (j , v) →
          sym u ∙ cong (λ k → fst (s k)) (snd a (sym (snd (s i))
            ∙ cong (fst f) u ∙ p ∙ sym (pres1 (snd f))
            ∙ cong (fst f) (sym v) ∙ snd (s j))) ∙ v })
          (cover x) (cover A.1g)
          where
          cover : (x : fst G) → T.∥ Σ[ i ∈ Fin n ] fst (s i) ≡ x ∥₁
          cover = exhausts {m = n} small (λ i → fst (s i))
            (λ {i} {j} q → snd a (sym (snd (s i)) ∙ cong (fst f) q ∙ snd (s j)))

    abstract
      exact : Bound n (fst G) → isInjective f
      exact small = T.rec (isPropIsInjective f) (mono small) lifts
