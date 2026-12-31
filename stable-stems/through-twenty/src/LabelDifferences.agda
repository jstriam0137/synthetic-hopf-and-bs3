{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality #-}
module LabelDifferences where

-- Choose a reference in each occupied row. Differences from these
-- references are kernel elements indexed by the original list.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Function using (_∘_)
open import Cubical.Data.Nat using (ℕ)
open import Cubical.Data.Fin.Base using (Fin; any?)
open import Cubical.Data.Fin.Properties using (discreteFin)
open import Cubical.Relation.Nullary using (yes; no)
import Cubical.Data.Empty as Empty
open import Cubical.Algebra.Group.Base using (GroupStr; Group₀)
open import Cubical.Algebra.Group.Morphisms
open import StemThree.FiniteFamilyBound using (Labels)
open IsGroupHom

module At {G H : Group₀} (f : GroupHom G H) where
  private
    module A = GroupStr (snd G)
    module B = GroupStr (snd H)

  module By {l m : ℕ} (a : Fin l → fst G) (s : Labels m (fst f ∘ a)) where
    tag = fst s
    rep : Fin m → fst G
    rep i with any? (λ j → discreteFin (tag j) i)
    ... | yes (j , _) = a j
    ... | no _ = A.1g

    mark : (i : Fin l) → fst f (rep (tag i)) ≡ fst f (a i)
    mark i with any? (λ j → discreteFin (tag j) (tag i))
    ... | yes (j , p) = snd s j i p
    ... | no absent = Empty.rec (absent (i , refl))

    diff : Fin l → Ker f
    diff i = (a i A.· A.inv (rep (tag i))) , (pres· (snd f) _ _
      ∙ cong (fst f (a i) B.·_) (presinv (snd f) _ ∙ cong B.inv (mark i)) ∙ B.·InvR _)
