{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality #-}
module KernelFromLabels where

-- A finite family of size mn and at most m image labels gives an
-- n-element family in the kernel. Equality is needed only in the source.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Function using (_∘_)
open import Cubical.Data.Nat using (ℕ; suc; _·_; +-suc; ·-suc)
open import Cubical.Data.Fin.Base using (Fin)
open import Cubical.Data.Fin.Properties using (pigeonhole)
open import Cubical.Data.Sum.Base as Sum
open import Cubical.Relation.Nullary using (Discrete)
import Cubical.Data.Empty as Empty
open import Cubical.Algebra.Group.Base using (GroupStr; Group₀)
open import Cubical.Algebra.Group.Morphisms
open import Cubical.Algebra.Group.Properties using (module GroupTheory)
open import StemThree.FiniteFamilyBound using (Labels; pair-label; pair-label-injective)
open import FiniteKernelLift using (Family)
open import FiniteImageScan using (module Scan)
import LabelDifferences

module At {G H : Group₀} (f : GroupHom G H) (m n : ℕ) (u : Family (suc m · suc n) (fst G))
  (s : Labels (suc m) (fst f ∘ fst u)) (d : Discrete (fst G)) where
  private
    module A = GroupStr (snd G)
    l = suc m · suc n
    a = fst u
    open LabelDifferences.At.By f a s using (tag; rep; diff)
    x : Fin l → fst G
    x i = fst (diff i)
    module V = Scan x (λ i j → d (x i) (x j))

    module By (t : Labels n x) where
      label : Fin l → Fin (suc m · n)
      label i = pair-label (tag i , fst t i)
      unique : (i j : Fin l) → label i ≡ label j → i ≡ j
      unique i j e =
        let t₀ = pair-label-injective {m = suc m} {n = n} {a = tag i , fst t i} {b = tag j , fst t j} e in
        snd u (GroupTheory.·CancelR G (A.inv (rep (tag j)))
          (cong (λ z → a i A.· A.inv (rep z)) (sym (cong fst t₀)) ∙ snd t i j (cong snd t₀)))
      impossible : Empty.⊥
      impossible = let i , j , p , q = pigeonhole {m = suc m · n} {n = l}
                         (m , +-suc m _ ∙ sym (·-suc (suc m) n)) label
                   in p (unique i j q)

  abstract
    family : Σ[ v ∈ Family (suc n) (fst G) ] ((i : Fin (suc n)) → isInKer f (fst v i))
    family = Sum.rec (λ t → Empty.rec (By.impossible t))
      (λ { (v , p) → ((x ∘ v) , (λ {i} {j} → p i j)) , λ i → snd (diff (v i)) }) (V.split n)
