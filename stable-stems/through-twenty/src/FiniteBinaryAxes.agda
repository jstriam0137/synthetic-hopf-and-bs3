{-# OPTIONS --safe --cubical --guardedness --lossy-unification #-}
module FiniteBinaryAxes where

-- Extend a specified independent family to a basis of a finite
-- elementary abelian group. The resulting equivalences are data.
-- Only the added axes depend on the ordering of the enumeration.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Equiv using (_≃_; invEq; retEq; secEq; compEquiv; idEquiv)
open import Cubical.Foundations.Isomorphism using (isoToEquiv; invIso)
open import Cubical.Data.Nat using (ℕ; _·_)
open import Cubical.Data.Nat.Order using (_<_)
open import Cubical.Data.Fin.Base using (Fin; any?; fzero; fone)
open import Cubical.Data.Fin.Properties using (discreteFin; pigeonhole; Iso-Fin×Fin-Fin·)
open import Cubical.Data.Sigma using (≡-×; _×_)
open import Cubical.Data.Sigma.Properties using (≃-×)
open import Cubical.Relation.Nullary using (¬_; yes; no; Dec; Discrete; EquivPresDiscrete)
open import Cubical.Data.Sum.Base using (inl; inr)
import OrderTwoRigidity
import StemThree.CyclicPower as Power
import Cubical.Data.Empty as Empty
import Cubical.HITs.PropositionalTruncation as T
open import Cubical.Algebra.Group.Base using (Group₀; GroupStr)
open import Cubical.Algebra.Group.Morphisms
open import Cubical.Algebra.Group.MorphismProperties
open import Cubical.Algebra.Group.DirProd using (DirProd)
open import Cubical.Algebra.Group.Properties using (module GroupTheory)
open import Cubical.Algebra.Group.Instances.IntMod using (ℤ/2-elim)
open import StemSeven.TorsionTransfer using (Comm)
open import StemThree.FiniteFamilyBound using (Bound)
open import StemThree.BoundExhaustion using (exhausts)
open import ThreeByThree using (Period)
open import SevenSplit using (C₂; module Extend)
open IsGroupHom

private
  neg : {A : Type₀} → Dec A → Dec (¬ A)
  neg (yes a) = no λ t → t a
  neg (no h) = yes h

-- A finite family longer than the old span must include a new vector.
module Find {X : Type₀} (d : Discrete X) (m n : ℕ) (more : m < n)
  (old : Fin m → X) (all : Fin n → X) (mono : {i j : Fin n} → all i ≡ all j → i ≡ j) where
  private
    Present : Fin n → Type₀
    Present i = Σ[ j ∈ Fin m ] old j ≡ all i

    test : (i : Fin n) → Dec (Present i)
    test i = any? {n = m} (λ j → d (old j) (all i))

    force : (i : Fin n) → ¬ (¬ Present i) → Present i
    force i h with test i
    ... | yes t = t
    ... | no t = Empty.rec (h t)

    impossible : ((i : Fin n) → Present i) → Empty.⊥
    impossible cover = let i , j , different , e = pigeonhole more (λ k → fst (cover k))
      in different (mono {i} {j} (sym (snd (cover i)) ∙ cong old e ∙ snd (cover j)))

  abstract
    outside : Σ[ i ∈ Fin n ] ¬ Present i
    outside with any? {n = n} {P = λ i → ¬ Present i} (λ i → neg (test i))
    ... | yes t = t
    ... | no a = Empty.rec (impossible (λ i → force i (λ h → a (i , h))))

module Add {G K : Group₀} (comm : Comm G) (two : (x : fst G) → Period 2 G x)
  (n : ℕ) (all : Fin n ≃ fst G)
  (m : ℕ) (old : Fin m ≃ fst K) (more : m < n)
  (i : GroupHom K G) (mono : isInjective i) where
  private
    module A = GroupStr (snd G)
    module B = GroupStr (snd K)
    module Search = Find (EquivPresDiscrete all discreteFin) m n more
      (λ j → fst i (fst old j)) (fst all)
      (λ {u} {v} p → sym (retEq all u) ∙ cong (invEq all) p ∙ retEq all v)
  new : fst G
  new = fst all (fst Search.outside)
  module E = Extend K G i comm new (two new)
  open E public using (hom; first; last)

  indices : Fin (m · 2) ≃ fst (DirProd K C₂)
  indices = compEquiv (isoToEquiv (invIso (Iso-Fin×Fin-Fin· {m} {2}))) (≃-× old (idEquiv _))

  private
    outside : (k : fst K) → ¬ (fst i k A.· new ≡ A.1g)
    outside k p = snd Search.outside (invEq old (B.inv k) ,
      cong (fst i) (secEq old (B.inv k)) ∙ presinv (snd i) k ∙ GroupTheory.·CancelL G (fst i k)
        (A.·InvR _ ∙ sym p))

  abstract
    injective : isInjective hom
    injective (k , b) = ℤ/2-elim
      {A = λ c → isInKer hom (k , c) → (k , c) ≡ (B.1g , fzero)}
      (λ p → ≡-× (mono k (sym (first k) ∙ p)) refl)
      (λ p → Empty.rec (outside k p)) b

module Full {G K : Group₀} (n : ℕ) (e : Fin n ≃ fst K) (bound : Bound n (fst G))
  (i : GroupHom K G) (mono : isInjective i) where
  abstract
    onto : isSurjective i
    onto x = T.map (λ { (j , t) → fst e j , t })
      (exhausts bound (λ j → fst i (fst e j))
        (λ {u} {v} p → sym (retEq e u) ∙ cong (invEq e)
          (isInjective→isMono i mono {fst e u} {fst e v} p) ∙ retEq e v) x)

  chart : GroupEquiv K G
  chart = BijectionIsoToGroupEquiv (bijIso i mono onto)

-- Start with a vector on which a prescribed binary functional is nonzero.
module Pivot {G Z : Group₀} (f : GroupHom G Z) (z : GroupEquiv C₂ Z)
  (two : (x : fst G) → Period 2 G x)
  (n : ℕ) (all : Fin n ≃ fst G) (live : ¬ ((x : fst G) → isInKer f x)) where
  module Last = OrderTwoRigidity.With z
  private
    module A = GroupStr (snd G)
    d : Discrete (fst Z)
    d = EquivPresDiscrete (fst z) discreteFin

    abstract
      choose : Σ[ j ∈ Fin n ] fst f (fst all j) ≡ Last.generator
      choose with any? {n = n} (λ j → d (fst f (fst all j)) Last.generator)
      ... | yes t = t
      ... | no h = Empty.rec (live zero)
        where
        zero : (x : fst G) → isInKer f x
        zero x with Last.cases (fst f x)
        ... | inl p = p
        ... | inr p = Empty.rec (h (invEq all x , cong (fst f) (secEq all x) ∙ p))

  point : fst G
  point = fst all (fst choose)
  value : fst f point ≡ Last.generator
  value = snd choose
  axis : GroupHom C₂ G
  axis = Power.Generated.hom G point 1 (two point)

  abstract
    at-one : fst axis fone ≡ point
    at-one = A.·IdR _

    nonzero : ¬ isInKer f point
    nonzero p = Last.nonzero (sym value ∙ p)

    onto : isSurjective f
    onto w with Last.cases w
    ... | inl p = T.∣ A.1g , pres1 (snd f) ∙ sym p ∣₁
    ... | inr p = T.∣ point , value ∙ sym p ∣₁

    injective : isInjective axis
    injective = ℤ/2-elim {A = λ b → isInKer axis b → b ≡ fzero}
      (λ _ → refl) (λ p → Empty.rec (nonzero (cong (fst f) (sym at-one ∙ p) ∙ pres1 (snd f))))
