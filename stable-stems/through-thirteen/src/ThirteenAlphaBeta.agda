{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module ThirteenAlphaBeta where

-- The first product on the seventh sphere involves the canonical
-- tenth-stem lift. Its sign is reversed by the five suspensions
-- from the Toda bracket on S⁷ to the one on S¹².
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Univalence using (hPropExt)
open import Cubical.Data.Int.Base using (pos)
open import Cubical.Data.Nat.Base using (ℕ; suc; zero)
open import Cubical.HITs.Sn.Base using (S₊∙)
import Cubical.HITs.SetTruncation as ST
open import Cubical.Homotopy.Group.Base using (π'Gr; π'∘∙Hom; 1π')
open import Cubical.Algebra.Group.Base using (GroupStr)
open import Cubical.Algebra.Group.Properties using (module GroupTheory)
open import Cubical.Algebra.Group.Morphisms using (IsGroupHom; GroupHom; isInKer)
open import Cubical.Algebra.Group.MorphismProperties using (compGroupHom; GroupEquiv→GroupHom)
open import Cubical.Algebra.Group.ZAction using (_ℤ[_]·_; homPresℤ·)
open import StableStems.Range using (module Stem)
open import SuspensionComposition using (iterate; module Post; raise)
open import TenthSuspensions using (A; E₉)
open import TenthUnstable using (β₁₀)
open import TenthMarks using (β₁)
open import BetaOne as B using (α₁)
open import ThirteenJames using (Stable)
open import ThirteenSeven using (A₇; stabilize; two)
open import ThreeByThree using (send; Period)
import BetaSeven
open ST using (∣_∣₂)
open IsGroupHom

post : GroupHom (A 10) A₇
post = π'∘∙Hom 19 (α₁ 2)

low : fst A₇
low = fst post β₁₀

shift = GroupEquiv→GroupHom (Stem.stabilize 10 6)
product : GroupHom (A 12) Stable
product = compGroupHom shift (π'∘∙Hom 27 (α₁ 10))

αβ : fst Stable
αβ = fst product β₁

private
  module X = GroupStr (snd A₇)
  module Y = GroupStr (snd Stable)
  module U = GroupStr (snd (A 18))
  E = iterate 19 9 8

  abstract
    alpha : ∣ raise 9 6 8 (α₁ 2) ∣₂ ≡ ∣ α₁ 10 ∣₂
    alpha = sym (cong (fst (iterate 9 6 8)) (at 2))
          ∙ at 10
      where
      at : (k : ℕ) → ∣ Stem.suspend 3 (α₁ 0) k ∣₂ ≡ ∣ α₁ k ∣₂
      at zero = refl
      at (suc k) = cong (fst (fst (Stem.step 3 k))) (at k) ∙ B.step k

    beta : fst E β₁₀ ≡ U.inv (fst shift β₁)
    beta = cong (fst shift) TenthUnstable.stabilizes ∙ presinv (snd shift) β₁

    change : (x : fst (A 18)) →
      fst (π'∘∙Hom 27 (raise 9 6 8 (α₁ 2))) x ≡ fst (π'∘∙Hom 27 (α₁ 10)) x
    change = ST.elim (λ _ → ST.isSetPathImplicit) λ g → cong (ST.map (_∘∙ g)) alpha

abstract
  low-three : Period 3 A₇ low
  low-three = send {n = 3} (compGroupHom (iterate 16 6 3) post) BetaSeven.β₁ BetaSeven.three

  three : Period 3 Stable αβ
  three = send {n = 3} product β₁ TenthMarks.three

  projects : fst stabilize low ≡ Y.inv αβ
  projects = Post.natural 19 9 6 (α₁ 2) 8 β₁₀ ∙ change (fst E β₁₀)
    ∙ cong (fst (π'∘∙Hom 27 (α₁ 10))) beta ∙ presinv (snd (π'∘∙Hom 27 (α₁ 10))) _

  reflect : (x : fst A₇) → Period 3 A₇ x → isInKer stabilize x → x ≡ X.1g
  reflect x t k = sym (X.·IdR x) ∙ cong (x X.·_) (sym (two x k)) ∙ t

  criterion : (low ≡ X.1g) ≡ (αβ ≡ Y.1g)
  criterion = hPropExt (X.is-set _ _) (Y.is-set _ _)
    (λ p → sym (GroupTheory.invInv Stable αβ)
      ∙ cong Y.inv (sym projects ∙ cong (fst stabilize) p ∙ pres1 (snd stabilize)) ∙ GroupTheory.inv1g Stable)
    (λ q → reflect low low-three (projects ∙ cong Y.inv q ∙ GroupTheory.inv1g Stable))
