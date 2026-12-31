{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module ComplexProjectiveGysin where

-- The path fibration over K(ℤ,2) has fibre the circle. Its
-- mod-two Euler class shifts ordinary cohomology by two.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Equiv using (_≃_; compEquiv; invEquiv)
open import Cubical.Data.Nat using (ℕ; suc; _+_; +-comm; isSetℕ; module PlusBis)
open import Cubical.Data.Nat.Order using (_≤_)
open import Cubical.HITs.Susp.Base using (Susp∙; south)
open import Cubical.HITs.S1 using (S¹; isGroupoidS¹)
open import Cubical.HITs.Truncation using (truncIdempotent≃)
open import Cubical.HITs.SetTruncation as ST using (∣_∣₂; squash₂)
import Cubical.HITs.PropositionalTruncation as T
open import Cubical.Algebra.AbGroup.Instances.IntMod using (ℤ/2)
open import Cubical.Algebra.CommRing.Instances.IntMod using (ℤ/2CommRing; ℤ/2Ring)
open import Cubical.Algebra.Group.Morphisms using (IsGroupHom; isInIm; isInKer)
open import Cubical.ZCohomology.Base using (coHomK-ptd)
open import Cubical.ZCohomology.Properties using (isConnectedKn; Kn≃ΩKn+1)
open import Cubical.Cohomology.EilenbergMacLane.Base using (coHom; 0ₕ; coHomPointedElim)
open import Cubical.Cohomology.EilenbergMacLane.Gysin using (module GysinCon; module genThom)
open import Cubical.Foundations.Transport using (substComposite)
open import Cubical.Homotopy.EilenbergMacLane.Base using (EM)
open import Cubical.Homotopy.EilenbergMacLane.CupProduct using (_⌣ₖ_)
open import HopfInvariantOne.SteenrodSource.CupArithmetic using (mul; mul-source; mul-comm)
open PlusBis
open IsGroupHom

B = coHomK-ptd 2
X = typ B
H : ℕ → Type₀
H d = coHom d ℤ/2 X

private
  P : X → Type₀
  P x = pt B ≡ x
  loop : P (pt B) ≃ S¹
  loop = compEquiv (invEquiv (Kn≃ΩKn+1 {n = 1})) (truncIdempotent≃ 3 isGroupoidS¹)
  module G = GysinCon B P (isConnectedKn 1) ℤ/2CommRing 1 loop

  module Tm = genThom B (λ b → Susp∙ (P b)) (isConnectedKn 1) ℤ/2CommRing 2 (G.Q≃ 1 G.eq)
    using (c; c-id)
  abstract
    vanishes : (n : ℕ) (u : coHom (suc n) ℤ/2 G.E) → u ≡ 0ₕ (suc n)
    vanishes n = coHomPointedElim {G = ℤ/2} n (pt B , refl) (λ _ → squash₂ _ _)
      (λ f p → cong ∣_∣₂ (funExt λ x → sym (cong f (isContrSingl (pt B) .snd x)) ∙ p))

representative : X → EM ℤ/2 2
representative x = fst (Tm.c x) south

euler : H 2
euler = G.e Tm.c-id

module In (n : ℕ) where
  private
    t : 2 ≤ 2 + n
    t = n , +-comm n 2
    cup : EM ℤ/2 n → EM ℤ/2 2 → EM ℤ/2 (n +' 2)
    cup = _⌣ₖ_ {G'' = ℤ/2Ring} {n} {2}

    abstract
      shift : (p : n +' 2 ≡ 2 + n) (x : EM ℤ/2 n) (y : EM ℤ/2 2) →
        subst (EM ℤ/2) p (cup x y) ≡ mul 2 n y x
      shift p x y = cong (λ q → subst (EM ℤ/2) q (cup x y))
        (isSetℕ _ _ p (+'≡+ n 2 ∙ +-comm n 2))
        ∙ substComposite (EM ℤ/2) (+'≡+ n 2) (+-comm n 2) (cup x y)
        ∙ cong (subst (EM ℤ/2) (+-comm n 2)) (sym (mul-source n 2 x y))
        ∙ fromPathP (mul-comm n 2 x y)
  step = G.⌣-hom Tm.c-id (2 + n) t
  abstract
    onto : (x : H (2 + n)) → isInIm step x
    onto x = G.Ker-mapᵣ⊂Im--⌣ Tm.c-id (2 + n) t x (vanishes (suc n) _)

    ker : (x : H n) → isInKer step x → x ≡ 0ₕ n
    ker x z = T.rec (squash₂ _ _) (λ { (v , p) → sym p
      ∙ cong (fst (G.mapₗ Tm.c-id (suc n) t)) (vanishes n v)
      ∙ pres1 (snd (G.mapₗ Tm.c-id (suc n) t)) })
      (G.Ker-⌣⊂Im-mapₗ Tm.c-id (suc n) t x z)

    on-map : (f : X → EM ℤ/2 n) → fst step ∣ f ∣₂ ≡
      ∣ (λ x → mul 2 n (representative x) (f x)) ∣₂
    on-map f = fromPathP {A = λ i → H (p i)} (λ i → ∣ (λ x → subst-filler (EM ℤ/2) p (cup (f x) (representative x)) i) ∣₂)
      ∙ cong ∣_∣₂ (funExt λ x → shift p (f x) (representative x))
      where
      p : (n +' 2) ≡ 2 + n
      p = G.minusPath Tm.c-id (2 + n) t
