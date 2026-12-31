{-# OPTIONS --safe --cubical --guardedness #-}
module FiniteQuotientFamily where

-- Turn a strict lower bound on a finite quotient into visibly distinct
-- classes. Equality is tested by a finite search in the covering kernel.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Equiv using (_≃_; invEq; secEq)
open import Cubical.Foundations.Function using (_∘_)
open import Cubical.Data.Nat.Base using (ℕ; suc; zero)
open import Cubical.Data.Unit using (tt)
open import Cubical.Data.Fin.Base using (Fin; fsuc; any?)
open import Cubical.Data.Fin.Properties using (discreteFin; fsuc-inj)
open import Cubical.Relation.Nullary using (¬_; Dec; yes; no; Discrete)
import Cubical.Data.Empty as Empty
import Cubical.HITs.PropositionalTruncation as T
open import Cubical.Algebra.Group.Base using (Group₀; GroupStr)
open import Cubical.Algebra.Group.Morphisms
open import StemThree.FiniteFamilyBound using (Bound)
open import StemThree.BoundTransfers using (finite-cover-bound)
open import FiniteKernelLift using (Family)
import FiniteKernelComparison
open IsGroupHom

private
  neg : {A : Type₀} → Dec A → Dec (¬ A)
  neg (yes x) = no (λ h → h x)
  neg (no p) = yes p

  weaken : {X : Type₀} (n : ℕ) → Bound n X → Bound (suc n) X
  weaken n small l f = T.map (λ { (v , t) → fsuc ∘ v ,
    λ i j p → t i j (fsuc-inj {n} {v i} {v j} p) }) (small l f)

module Search {X : Type₀} (r : ℕ) (g : Fin r → X)
  (onto : (x : X) → T.∥ Σ[ i ∈ Fin r ] g i ≡ x ∥₁)
  (dec : (i j : Fin r) → Dec (g i ≡ g j)) where

  private
    List : ℕ → Type₀
    List n = Σ[ v ∈ (Fin n → Fin r) ] ((i j : Fin n) → g (v i) ≡ g (v j) → i ≡ j)

    module More (n : ℕ) (v : Fin n → Fin r)
      (inj : (i j : Fin n) → g (v i) ≡ g (v j) → i ≡ j) (large : ¬ Bound n X) where
      Present : Fin r → Type₀
      Present z = Σ[ i ∈ Fin n ] g (v i) ≡ g z
      test : (z : Fin r) → Dec (Present z)
      test z = any? {n = n} (λ i → dec (v i) z)
      force : (z : Fin r) → ¬ (¬ Present z) → Present z
      force z t with test z
      ... | yes p = p
      ... | no a = Empty.rec (t a)

      missing : Σ[ z ∈ Fin r ] ¬ Present z
      missing with any? {n = r} {P = λ z → ¬ Present z} (λ z → neg (test z))
      ... | yes p = p
      ... | no a = Empty.rec (large (finite-cover-bound {m = n} (g ∘ v) (λ x →
        T.map (λ { (z , p) → let i , t = force z (λ h → a (z , h)) in i , t ∙ p }) (onto x))))

      values : Fin (suc n) → Fin r
      values (zero , tt) = fst missing
      values (suc i , p) = v (i , p)
      distinct : (i j : Fin (suc n)) → g (values i) ≡ g (values j) → i ≡ j
      distinct (zero , tt) (zero , tt) _ = refl
      distinct (zero , tt) (suc i , p) t = Empty.rec (snd missing ((i , p) , sym t))
      distinct (suc i , p) (zero , tt) t = Empty.rec (snd missing ((i , p) , t))
      distinct (suc i , p) (suc j , q) t = cong fsuc (inj (i , p) (j , q) t)

      next : List (suc n)
      next = values , distinct

    grow : (n : ℕ) → ¬ Bound n X → List (suc n)
    grow zero large = More.next 0 (λ ()) (λ ()) large
    grow (suc n) large = let v , t = grow n (large ∘ weaken n) in More.next (suc n) v t large

  abstract
    family : (n : ℕ) → ¬ Bound n X → Family (suc n) X
    family n large = let v , t = grow n large in (g ∘ v) , (λ {i} {j} → t i j)

module Quotient {K G X : Group₀} (i : GroupHom K G) (q : GroupHom G X)
  (onto : isSurjective q)
  (kill : (x : fst K) → isInKer q (fst i x))
  (exact : (x : fst G) → isInKer q x → isInIm i x)
  (m r : ℕ) (small : Fin m ≃ fst K) (all : Fin r ≃ fst G) where

  private
    module A = GroupStr (snd G)
    module B = GroupStr (snd X)
    test : Discrete (fst G)
    test x y with discreteFin {r} (invEq all x) (invEq all y)
    ... | yes p = yes (sym (secEq all x) ∙ cong (fst all) p ∙ secEq all y)
    ... | no h = no (λ p → h (cong (invEq all) p))

    open FiniteKernelComparison.Along i q kill exact m small test using (compare)

    module R = Search r (fst q ∘ fst all)
      (λ x → T.map (λ { (v , e) → invEq all v , cong (fst q) (secEq all v) ∙ e }) (onto x))
      (λ j k → compare (fst all j) (fst all k))

  open R public using (family)
