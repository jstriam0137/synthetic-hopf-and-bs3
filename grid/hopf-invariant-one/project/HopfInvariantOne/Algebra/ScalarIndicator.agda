{-# OPTIONS --safe --cubical #-}
module HopfInvariantOne.Algebra.ScalarIndicator where

-- Sum those scalar coordinates whose indices satisfy a decidable
-- predicate. The map is defined on the actual direct sum, independently
-- of any May page or particular numerical predicate.
open import Cubical.Foundations.Prelude
open import Cubical.Data.Bool.Base using (false; true)
open import Cubical.Data.Empty as Empty using ()
open import Cubical.Relation.Nullary using (Dec; yes; no; ¬_)
open import Cubical.Algebra.AbGroup.Base
open import Cubical.Algebra.Group.Morphisms
open import Cubical.Algebra.Group.MorphismProperties
import Cubical.Algebra.DirectSum.DirectSumHIT.UniversalProperty as UP
import HopfInvariantOne.Algebra.AugmentedTensorContraction as AC
import HopfInvariantOne.Algebra.DirectSumSelection as DS

module Construction (I : Type₀) (P : I → Type₀) (test : (i : I) → Dec (P i)) where
  private module S = DS.Construction I (λ _ → AC.Scalars)
  pick : (i : I) → AbGroupHom AC.Scalars AC.Scalars
  pick i with test i
  ... | yes _ = idGroupHom
  ... | no _ = trivGroupHom
  evaluate : AbGroupHom S.Total AC.Scalars
  evaluate = UP.⊕HIT→H-hom I S.Carrier S.structure AC.Scalars pick
  included : (i : I) → P i → evaluate .fst (S.basis i .fst true) ≡ true
  included i value with test i
  ... | yes _ = refl
  ... | no absent = Empty.rec (absent value)
  excluded : (i : I) → ¬ P i → evaluate .fst (S.basis i .fst true) ≡ false
  excluded i absent with test i
  ... | yes value = Empty.rec (absent value)
  ... | no _ = refl
