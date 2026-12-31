{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality #-}
module FibreSelection where

-- A family with nk members projects to at least k distinct
-- elements whenever each fibre of the homomorphism has size ≤ n.
-- Equality only needs to be tested between the displayed images.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Function using (_∘_)
open import Cubical.Data.Nat using (ℕ; zero; suc; _·_; +-suc; ·-suc)
open import Cubical.Data.Fin.Base using (Fin; any?; fzero)
open import Cubical.Data.Fin.Properties using (pigeonhole; discreteFin)
open import Cubical.Data.Sum.Base as Sum using ()
open import Cubical.Relation.Nullary using (Dec; yes; no; ¬_)
import Cubical.Data.Empty as Empty
import Cubical.HITs.PropositionalTruncation as T
open import Cubical.Algebra.Group.Base using (GroupStr; Group₀)
open import Cubical.Algebra.Group.Morphisms
open import Cubical.Algebra.Group.Properties using (module GroupTheory)
open import StemThree.FiniteFamilyBound using (Bound; Labels; pair-label; pair-label-injective)
open import FiniteKernelLift using (Family)
open import FiniteImageScan using (module Scan)
import LabelDifferences
open IsGroupHom

module At {G H : Group₀} (f : GroupHom G H) where
  private
    module A = GroupStr (snd G)
    module B = GroupStr (snd H)

    module Small (n m : ℕ) (u : Family (suc n · suc m) (fst G))
      (s : Labels m (fst f ∘ fst u)) where
      l = suc n · suc m
      a = fst u
      open LabelDifferences.At.By f a s using (tag; rep; diff)

      module By (t : Labels (suc n) diff) where
        label : Fin l → Fin (suc n · m)
        label i = pair-label (fst t i , tag i)

        unique : (i j : Fin l) → label i ≡ label j → i ≡ j
        unique i j e = let t₀ = pair-label-injective {m = suc n} {n = m} {a = fst t i , tag i} {b = fst t j , tag j} e
          in snd u (GroupTheory.·CancelR G (A.inv (rep (tag j)))
            (cong (λ z → a i A.· A.inv (rep z)) (sym (cong snd t₀)) ∙ cong fst (snd t i j (cong fst t₀))))

        impossible : Empty.⊥
        impossible = let i , j , d , e = pigeonhole {m = suc n · m} {n = l}
                           (n , +-suc n _ ∙ sym (·-suc (suc n) m)) label
          in d (unique i j e)

      impossible : Bound (suc n) (Ker f) → Empty.⊥
      impossible b = T.rec Empty.isProp⊥ By.impossible (b l diff)

    no-empty : Bound 0 (Ker f) → Empty.⊥
    no-empty b = T.rec Empty.isProp⊥ (λ { (v , t) → out (v fzero) })
      (b 1 (λ _ → A.1g , pres1 (snd f)))
      where
      out : Fin 0 → Empty.⊥
      out ()

  Sublist : (n m : ℕ) → Family (n · m) (fst G) → Type₀
  Sublist n m u = Σ[ v ∈ (Fin m → Fin (n · m)) ]
    ((i j : Fin m) → fst f (fst u (v i)) ≡ fst f (fst u (v j)) → i ≡ j)

  abstract
    choose : (n m : ℕ) → Bound n (Ker f) → (u : Family (n · m) (fst G))
      → ((i j : Fin (n · m)) → Dec (fst f (fst u i) ≡ fst f (fst u j))) → Sublist n m u
    choose zero m b u d = Empty.rec (no-empty b)
    choose (suc n) zero b u d = (λ ()) , λ ()
    choose (suc n) (suc m) b u d = Sum.rec
      (λ s → Empty.rec (Small.impossible n m u s b)) (λ x → x)
      (Scan.split (fst f ∘ fst u) d m)
