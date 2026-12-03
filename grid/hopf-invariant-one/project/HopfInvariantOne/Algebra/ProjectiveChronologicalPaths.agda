{-# OPTIONS --safe --cubical --lossy-unification #-}
module HopfInvariantOne.Algebra.ProjectiveChronologicalPaths where

open import Cubical.Foundations.Prelude hiding (empty)
open import Cubical.Data.Nat using (ℕ; zero; suc; discreteℕ)
open import Cubical.Data.Bool using (Bool; true; false; _⊕_)
import Cubical.Data.Vec as V
open import Cubical.Relation.Nullary using (yes; no)
open import Cubical.Algebra.AbGroup.Base
open import Cubical.Algebra.Group.Morphisms using (IsGroupHom)
open import HopfInvariantOne.Algebra.AugmentedTensorContraction using (Scalars)
import HopfInvariantOne.Algebra.ProjectiveLeadingCartanStep as M
import HopfInvariantOne.Algebra.ProjectiveCartanMaskParity as P

module Fold (G : AbGroup ℓ-zero) where
  open AbGroupStr (G .snd)
  A = G .fst
  masks : ∀ n → (M.Choices n → A) → A
  masks zero f = f V.[]
  masks (suc n) f = masks n (λ bs → f (true V.∷ bs)) + masks n (λ bs → f (false V.∷ bs))
  terminal : ∀ {n} → M.Heights n → M.Heights n → A → A
  terminal {n} xs hs a with V.VecPath.discreteA→discreteVecA discreteℕ n xs hs
  ... | yes p = a
  ... | no ne = 0g
  paths : ∀ {r} p → M.Heights r → M.Heights r → (V.Vec ℕ p → A) → A
  paths zero xs hs f = terminal xs hs (f V.[])
  paths {r} (suc p) xs hs f = masks r λ cs → paths p (M.apply xs cs) hs (λ t → f (M.cost xs cs V.∷ t))

module Map {G H : AbGroup ℓ-zero} (f : AbGroupHom G H) where
  private module S = Fold G
  private module T = Fold H
  masks : ∀ n g → f .fst (S.masks n g) ≡ T.masks n (λ bs → f .fst (g bs))
  masks zero g = refl
  masks (suc n) g = IsGroupHom.pres· (f .snd) _ _ ∙ cong₂ (AbGroupStr._+_ (H .snd)) (masks n (λ bs → g (true V.∷ bs))) (masks n (λ bs → g (false V.∷ bs)))
  terminal : ∀ {n} (xs hs : M.Heights n) a → f .fst (S.terminal xs hs a) ≡ T.terminal xs hs (f .fst a)
  terminal {n} xs hs a with V.VecPath.discreteA→discreteVecA discreteℕ n xs hs
  ... | yes e = refl
  ... | no ne = IsGroupHom.pres1 (f .snd)
  natural : ∀ {r} p (xs hs : M.Heights r) g → f .fst (S.paths p xs hs g) ≡ T.paths p xs hs (λ a → f .fst (g a))
  natural zero xs hs g = terminal xs hs (g V.[])
  natural {r} (suc p) xs hs g = masks r _ ∙ cong (T.masks r) (funExt λ cs → natural p (M.apply xs cs) hs (λ t → g (M.cost xs cs V.∷ t)))

module Boolean where
  module F = Fold Scalars
  match : ∀ {n} → M.Heights n → M.Heights n → Bool
  match xs hs = F.terminal xs hs true
  charges : ∀ {p} → V.Vec ℕ p → V.Vec ℕ p → Bool
  charges V.[] V.[] = true
  charges (a V.∷ w) (b V.∷ ds) = P.gate b a (charges w ds)

  run : ∀ {p r} → V.Vec ℕ p → (M.Heights r → Bool) → M.Heights r → Bool
  run V.[] f xs = f xs
  run (a V.∷ w) f xs = P.step a xs (run w f)

  private
    sum : ∀ n g → F.masks n g ≡ P.total n g
    sum zero g = refl
    sum (suc n) g = cong₂ _⊕_ (sum n (λ bs → g (true V.∷ bs))) (sum n (λ bs → g (false V.∷ bs)))
    empty : ∀ {r} p (xs hs : M.Heights r) → F.paths p xs hs (λ _ → false) ≡ false
    empty {r} zero xs hs with V.VecPath.discreteA→discreteVecA discreteℕ r xs hs
    ... | yes eq = refl
    ... | no ne = refl
    empty {r} (suc p) xs hs = sum r _ ∙ P.empty r _ (λ cs → empty p (M.apply xs cs) hs)
    charged : ∀ {r} p (xs hs : M.Heights r) a b f →
      F.paths p xs hs (λ ds → P.gate b a (f ds)) ≡ P.gate b a (F.paths p xs hs f)
    charged p xs hs a b f with discreteℕ b a
    ... | yes e = refl
    ... | no ne = empty p xs hs

  coefficient : ∀ {r p} (w : V.Vec ℕ p) (xs hs : M.Heights r) →
    F.paths p xs hs (charges w) ≡ run w (λ ys → match ys hs) xs
  coefficient V.[] xs hs = refl
  coefficient {r} (a V.∷ w) xs hs = sum r _ ∙ P.congruent r _ _ (λ cs → charged _ (M.apply xs cs) hs a (M.cost xs cs) (charges w)
    ∙ cong (P.gate (M.cost xs cs) a) (coefficient w (M.apply xs cs) hs))
