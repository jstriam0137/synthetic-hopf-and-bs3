{-# OPTIONS --safe --cubical --guardedness --lossy-unification #-}
module HopfInvariantOne.Geometry.OperationWordProductSplit where

open import Cubical.Foundations.Prelude
open import Cubical.Data.Nat using (ℕ; suc; zero; _+_)
open import Cubical.Data.Bool using (true; _and_; and-identityʳ)
open import Cubical.Data.Unit using (tt)
import Cubical.Data.List as L
import Cubical.Data.FinData.Base as F
open import Cubical.Algebra.AbGroup.Base
open import Cubical.Algebra.Group.MorphismProperties using (makeIsGroupHom; compGroupHom)
open import Cubical.Algebra.CommRing
open import Cubical.Algebra.CommRing.Instances.Bool using (BoolCR)
open import HopfInvariantOne.Algebra.AugmentedTensorContraction using (Scalars)
import HopfInvariantOne.Algebra.MilnorFullCofaces as Full
import HopfInvariantOne.Algebra.MilnorConcatenation as Cat
import HopfInvariantOne.Algebra.MilnorPolynomial as M
import HopfInvariantOne.Algebra.MilnorRowConcatenation as Rows
import HopfInvariantOne.Algebra.NativePolynomialRowInduction as Ind
import HopfInvariantOne.Geometry.OrderedWordTensorEvaluation as E
import HopfInvariantOne.Geometry.StableNormalizedBarWordPairing as Word

private
  module R = CommRingStr (BoolCR .snd)
  compose : ∀ {a b c} (f : F.Fin a → F.Fin b) (g : F.Fin b → F.Fin c) (h : F.Fin a → F.Fin c)
    → (∀ i → g (f i) ≡ h i) → ∀ z → M.renameSlots g .fst (M.renameSlots f .fst z) ≡ M.renameSlots h .fst z
  compose {c = c} f g h eq = Cat.hom-agreement (M.renameSlots g ∘cr M.renameSlots f) (M.renameSlots h) λ i k →
    cong (M.renameSlots g .fst) (Cat.Renaming.ξ-image f i k) ∙ Cat.Renaming.ξ-image g (f i) k
    ∙ cong (λ j → M.Slots.ξ (F.Fin c) j k) (eq i) ∙ sym (Cat.Renaming.ξ-image h i k)
  module Head (n m : ℕ) where
    module A = CommRingStr (Full.C (suc (n + m)) .snd)
    associate : ∀ x y z → Cat.concatenate (suc n) m (Cat.concatenate 1 n x y) z
      ≡ Cat.concatenate 1 (n + m) x (Cat.concatenate n m y z)
    associate x y z = cong (A._· Cat.rightHom (suc n) m .fst z)
      (IsCommRingHom.pres· (Cat.leftHom (suc n) m .snd) _ _ ∙ cong₂ A._·_
        (compose (Cat.left 1 n) (Cat.left (suc n) m) (Cat.left 1 (n + m)) (λ { F.zero → refl }) x)
        (compose (Cat.right 1 n) (Cat.left (suc n) m) (λ i → F.suc (Cat.left n m i)) (λ _ → refl) y
          ∙ sym (compose (Cat.left n m) (Cat.right 1 (n + m)) (λ i → F.suc (Cat.left n m i)) (λ _ → refl) y)))
      ∙ sym (A.·Assoc _ _ _) ∙ cong (Cat.leftHom 1 (n + m) .fst x A.·_)
        (cong (Cat.rightHom 1 (n + m) .fst (Cat.leftHom n m .fst y) A.·_)
          (sym (compose (Cat.right n m) (Cat.right 1 (n + m)) (Cat.right (suc n) m) (λ _ → refl) z))
          ∙ sym (IsCommRingHom.pres· (Cat.rightHom 1 (n + m) .snd) _ _))
  module One (t : E.Tape 1) where
    module A = CommRingStr (Full.C 1 .snd)
    module U = CommRingStr (Full.C 0 .snd)
    identity : ∀ x → Cat.leftHom 1 0 .fst x ≡ x
    identity = Cat.hom-agreement (Cat.leftHom 1 0) (idCommRingHom (Full.C 1)) λ { F.zero k → Cat.Renaming.ξ-image (Cat.left 1 0) F.zero k }
    unit : ∀ x → Cat.concatenate 1 0 x U.1r ≡ x
    unit x = cong₂ A._·_ (identity x) (IsCommRingHom.pres1 (Cat.rightHom 1 0 .snd)) ∙ A.·IdR x
    same : ∀ x → E.read 1 t .fst x ≡ E.single (t F.zero) .fst x
    same x = cong (E.read 1 t .fst) (sym (unit x)) ∙ E.one 0 t x U.1r
      ∙ cong (E.single (t F.zero) .fst x and_) (sym (Word.matching L.[] tt (λ ())))
      ∙ and-identityʳ _

prefix : ∀ n m → E.Tape (n + m) → E.Tape n
prefix n m t i = t (Cat.left n m i)
suffix : ∀ n m → E.Tape (n + m) → E.Tape m
suffix n m t i = t (Cat.right n m i)

-- This reads an arbitrary ordered operation tuple of the whole product.
-- In particular its two cut degrees are allowed to vary with the tuple.
split : ∀ n m (t : E.Tape (suc n + m)) x y →
  E.read (suc n + m) t .fst (Cat.concatenate (suc n) m x y) ≡
  E.read (suc n) (prefix (suc n) m t) .fst x and E.read m (suffix (suc n) m t) .fst y
split zero m t x y = E.one m t x y ∙ cong (_and E.read m (suffix 1 m t) .fst y) (sym (One.same (prefix 1 m t) x))
split (suc n) m t x y = Ind.At.on-rows (suc (suc n)) Scalars f g axis x
  where
  k = suc n
  l = suc k
  a = prefix l m t
  v = E.read m (suffix l m t) .fst y
  f = compGroupHom (Cat.leftLinear l m y) (E.read (l + m) t)
  scale : AbGroupHom Scalars Scalars
  scale = (_and v) , makeIsGroupHom (λ p q → R.·DistL+ p q v)
  g = compGroupHom (E.read l a) scale
  axis : ∀ r → f .fst (Rows.At.polynomial l r) ≡ g .fst (Rows.At.polynomial l r)
  axis r = cong (f .fst) (sym P.split) ∙ cong (E.read (l + m) t .fst) (Head.associate k m h b y)
    ∙ E.one (k + m) t h (Cat.concatenate k m b y)
    ∙ cong (E.single (t F.zero) .fst h and_) (split n m (E.tail t) b y) ∙ R.·Assoc _ _ _
    ∙ cong (_and v) (sym (E.one k a h b)) ∙ cong (g .fst) P.split
    where
    module P = Rows.More k r using (head; tail; split)
    h = Rows.At.polynomial 1 P.head
    b = Rows.At.polynomial k P.tail
