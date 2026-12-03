{-# OPTIONS --safe --cubical #-}
module HopfInvariantOne.Algebra.MayNormalizedFiltration where

-- Intersect the actual May filtration with the actual normalized
-- Milnor complex. This constructs a filtered normalized complex
-- directly; no normalization equivalence is assumed.

open import Cubical.Foundations.Prelude
open import Cubical.Data.Nat.Base using (ℕ; suc)
open import Cubical.Data.Nat.Order using (_≤_)
open import Cubical.Data.Sigma using (Σ-syntax)
open import Cubical.Algebra.AbGroup.Base
open import Cubical.Algebra.Group.Morphisms
open import Cubical.Algebra.Group.MorphismProperties
open import Cubical.Algebra.Group.Subgroup using (kerGroup; kerGroup≡)
import Cubical.HITs.PropositionalTruncation as PT
import HopfInvariantOne.Algebra.MilnorFullCofaces as Full
import HopfInvariantOne.Algebra.MilnorNormalized as Normalized
import HopfInvariantOne.Algebra.MayFiltration as Filtration
import HopfInvariantOne.Algebra.MayCoproductFiltration as May

module F (n : ℕ) = Filtration.Construction n

discard : (p n : ℕ) → AbGroupHom (Normalized.N n) (Full.A n)
discard p n = compGroupHom (Normalized.include n) (F.Level.discard n p)

Filtered : ℕ → ℕ → AbGroup ℓ-zero
Filtered p n = Group→AbGroup (kerGroup (discard p n))
  (λ x y → kerGroup≡ (discard p n) (AbGroupStr.+Comm (Normalized.N n .snd) (x .fst) (y .fst)))

include : (p n : ℕ) → AbGroupHom (Filtered p n) (Normalized.N n)
include p n = fst , makeIsGroupHom (λ _ _ → refl)

asFiltered : (p n : ℕ) → AbGroupHom (Filtered p n) (F.Filtered n p)
asFiltered p n .fst x = x .fst .fst , x .snd
asFiltered p n .snd = makeIsGroupHom λ x y → kerGroup≡ (F.Level.discard n p) refl

d : (p n : ℕ) → AbGroupHom (Filtered p n) (Filtered p (suc n))
d p n .fst x = Normalized.d n .fst (x .fst) ,
  (cong (F.Level.discard (suc n) p .fst) (sym (May.d-underlying p n (asFiltered p n .fst x)))
   ∙ May.d p n .fst (asFiltered p n .fst x) .snd)
d p n .snd = makeIsGroupHom λ x y → kerGroup≡ (discard p (suc n))
  (IsGroupHom.pres· (Normalized.d n .snd) (x .fst) (y .fst))

d-squared : (p n : ℕ) (x : Filtered p n .fst)
  → d p (suc n) .fst (d p n .fst x) ≡ AbGroupStr.0g (Filtered p (suc (suc n)) .snd)
d-squared p n x = kerGroup≡ (discard p (suc (suc n))) (Normalized.d-squared n (x .fst))

d-underlying : (p n : ℕ) (x : Filtered p n .fst)
  → include p (suc n) .fst (d p n .fst x) ≡ Normalized.d n .fst (include p n .fst x)
d-underlying p n x = refl

enlarge : (p q : ℕ) → p ≤ q → (n : ℕ) → AbGroupHom (Filtered p n) (Filtered q n)
enlarge p q le n .fst x = x .fst , F.enlarge n p q le .fst (asFiltered p n .fst x) .snd
enlarge p q le n .snd = makeIsGroupHom λ x y → kerGroup≡ (discard q n) refl

enlarge-d : (p q : ℕ) (le : p ≤ q) (n : ℕ) (x : Filtered p n .fst)
  → enlarge p q le (suc n) .fst (d p n .fst x) ≡ d q n .fst (enlarge p q le n .fst x)
enlarge-d p q le n x = kerGroup≡ (discard q (suc n)) refl

Bounded : (n : ℕ) → Normalized.N n .fst → Type₀
Bounded n x = PT.∥ Σ[ p ∈ ℕ ] Σ[ y ∈ Filtered p n .fst ] (y .fst ≡ x) ∥₁

exhaustive : (n : ℕ) (x : Normalized.N n .fst) → Bounded n x
exhaustive n x = PT.map (λ { (p , y , equal) → p ,
  (x , cong (F.Level.discard n p .fst) (sym equal) ∙ y .snd) , refl })
  (F.exhaustive n (x .fst))
