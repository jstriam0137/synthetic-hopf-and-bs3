{-# OPTIONS --safe --cubical --guardedness #-}
module DyadicCyclicChart where

-- A class of exact order 2ʳ in a group bounded by 2ʳ gives
-- coordinates matching every specified nonzero involution.
open import Cubical.Foundations.Prelude
open import Cubical.Data.Nat using (ℕ; suc; _+_)
open import Cubical.Data.Sum.Base using (inl; inr)
open import Cubical.Relation.Nullary using (¬_)
import Cubical.Data.Empty as Empty
import Cubical.HITs.PropositionalTruncation as T
open import Cubical.Algebra.Group.Base using (Group₀)
open import Cubical.Algebra.Group.Morphisms using
  (GroupHom; GroupEquiv; IsGroupHom; isInKer; isInjective; isSurjective; bijIso)
open import Cubical.Algebra.Group.MorphismProperties using (isInjective→isMono; BijectionIsoToGroupEquiv)
open import StemThree.FiniteFamilyBound using (Bound)
open import StemThree.BoundExhaustion using (exhausts)
open import DyadicPowers using (module Op; dyadic; size)
open import CyclicDyadic using (module Powers; module At)
open IsGroupHom

module Along (r m : ℕ) (e : size (suc r) ≡ 2 + m) where
  module A = At r m e
  open A public using (C; middle; one)
  module Given {G : Group₀} (small : Bound (2 + m) (fst G)) (x : fst G)
    (period : dyadic G (suc r) x ≡ Op.1g G) (live : ¬ (dyadic G r x ≡ Op.1g G)) where
    module L = A.Into {G} x period
    open L using (f)
    private
      abstract
        faithful : isInjective f
        faithful y h = Powers.reduce C f (suc r) y on-two h (A.period y)
          where
          on-two : (z : fst C) → isInKer f z → Op.twice C z ≡ Op.1g C → z ≡ Op.1g C
          on-two z k t with A.classify z t
          ... | inl p = p
          ... | inr p = Empty.rec (live (sym L.mark ∙ cong (fst f) (sym p) ∙ k))

        onto : isSurjective f
        onto = exhausts {m = 2 + m} small (fst f) (isInjective→isMono f faithful)

    chart : GroupEquiv C G
    chart = BijectionIsoToGroupEquiv (bijIso f faithful onto)

    abstract
      first : fst (fst chart) one ≡ x
      first = L.first

      unique : (w : fst G) → Op.twice G w ≡ Op.1g G → ¬ (w ≡ Op.1g G) →
        fst (fst chart) middle ≡ w
      unique w h nz = T.rec (Op.is-set G _ _) (λ { (v , p) → resolve v p }) (onto w)
        where
        resolve : (v : fst C) → fst f v ≡ w → fst f middle ≡ w
        resolve v p with A.classify v (faithful _ (pres· (snd f) v v ∙ cong (Op.twice G) p ∙ h))
        ... | inl z = Empty.rec (nz (sym p ∙ cong (fst f) z ∙ pres1 (snd f)))
        ... | inr z = cong (fst f) (sym z) ∙ p
