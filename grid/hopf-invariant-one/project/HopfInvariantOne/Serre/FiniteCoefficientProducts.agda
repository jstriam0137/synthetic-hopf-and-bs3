{-# OPTIONS --safe --cubical #-}
module HopfInvariantOne.Serre.FiniteCoefficientProducts where

-- EM preserves actual finite products of coefficient groups.  The map
-- is literally the family of induced coefficient projections.  Finite
-- connectedness is constructive; no infinite choice is used.

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Equiv
open import Cubical.Foundations.Equiv.Properties
open import Cubical.Foundations.Isomorphism
open import Cubical.Foundations.HLevels
open import Cubical.Foundations.GroupoidLaws using (rUnit)
open import Cubical.Data.Nat using (ℕ; zero; suc)
open import Cubical.Data.Fin.Base using (Fin)
open import Cubical.Algebra.AbGroup.Base
open import Cubical.Algebra.AbGroup.Instances.Pi using (ΠAbGroup)
open import Cubical.Algebra.Group.MorphismProperties using (makeIsGroupHom)
open import Cubical.Homotopy.Loopspace using (Ω; Ω→)
open import Cubical.Homotopy.Connected
open import Cubical.Homotopy.EilenbergMacLane.Base
open import Cubical.Homotopy.EilenbergMacLane.Properties
  using (inducedFun-EM; inducedFun-EM0ₖ; inducedFun-EM-pres+ₖ;
    EMFun-EM→ΩEM+1; EM≃ΩEM+1; EM→ΩEM+1; isConnectedEM)
import Cubical.Axiom.Choice as Finite
import HopfInvariantOne.Serre.ConnectedEquivalence as Connected

private
  loop-map-detects : {ℓ : Level} {A B : Type ℓ} (a : A) (f : A → B)
    (b : B) (p : f a ≡ b)
    → isEquiv (Ω→ {A = A , a} {B = B , b} (f , p) .fst)
    → isEquiv (cong {x = a} {y = a} f)
  loop-map-detects a f b p = J
    (λ b p → isEquiv (Ω→ {A = _ , a} {B = _ , b} (f , p) .fst)
      → isEquiv (cong {x = a} {y = a} f))
    (λ e → subst isEquiv (funExt λ q → sym (rUnit (cong f q))) e) p

module Construction {ℓ : Level} (count : ℕ) (G : Fin count → AbGroup ℓ) where

  Product : AbGroup ℓ
  Product = ΠAbGroup G

  projection : (j : Fin count) → AbGroupHom Product (G j)
  projection j = (λ x → x j) , makeIsGroupHom (λ x y → refl)

  EMProduct : ℕ → Pointed ℓ
  EMProduct n = Πᵘ∙ (Fin count) (λ j → EM∙ (G j) n)

  coordinates : (n : ℕ) → EM Product n → typ (EMProduct n)
  coordinates n x j = inducedFun-EM (projection j) n x

  coordinates-pointed : (n : ℕ) → EM∙ Product n →∙ EMProduct n
  coordinates-pointed n = coordinates n , funExt λ j → inducedFun-EM0ₖ {ϕ = projection j} n

  private
    connected-product : (n : ℕ) → isConnected 2 (typ (EMProduct (suc n)))
    connected-product n = isOfHLevelRespectEquiv 0
      (invEquiv (_ , Finite.FinSatAC 2 count (λ j → EM (G j) (suc n))))
      (isContrΠ λ j → isConnectedSubtr' n 2 (isConnectedEM (suc n)))

    path-product-iso : (n : ℕ)
      → Iso ((j : Fin count) → typ (Ω (EM∙ (G j) (suc n))))
          (typ (Ω (EMProduct (suc n))))
    path-product-iso n .Iso.fun = funExt
    path-product-iso n .Iso.inv = funExt⁻
    path-product-iso n .Iso.sec p = refl
    path-product-iso n .Iso.ret p = refl

    coordinate-loops : (n : ℕ) → isEquiv (coordinates n)
      → EM Product n ≃ typ (Ω (EMProduct (suc n)))
    coordinate-loops n e = compEquiv (coordinates n , e)
      (compEquiv (equivΠCod (λ j → EM≃ΩEM+1 {G = G j} n))
        (isoToEquiv (path-product-iso n)))

    loop-square : (n : ℕ) (x : EM Product n)
      → Ω→ (coordinates-pointed (suc n)) .fst (EM→ΩEM+1 {G = Product} n x)
        ≡ (λ i j → EM→ΩEM+1 {G = G j} n (coordinates n x j) i)
    loop-square zero x = sym (rUnit (cong (coordinates 1) (EM→ΩEM+1 {G = Product} 0 x)))
      ∙ (λ i k j → EMFun-EM→ΩEM+1 {G = Product} {H = G j} {ϕ = projection j} zero x (~ i) k)
    loop-square (suc n) x = sym (rUnit (cong (coordinates (suc (suc n))) (EM→ΩEM+1 {G = Product} (suc n) x)))
      ∙ (λ i k j → EMFun-EM→ΩEM+1 {G = Product} {H = G j} {ϕ = projection j} (suc n) x (~ i) k)

    step-is-equivalence : (n : ℕ) → isEquiv (coordinates n)
      → isEquiv (coordinates (suc n))
    step-is-equivalence n e = Connected.Construction.is-equivalence
      (0ₖ (suc n))
      (isConnectedSubtr' n 2 (isConnectedEM (suc n))) (connected-product n)
      (coordinates (suc n))
      (loop-map-detects (0ₖ (suc n)) (coordinates (suc n))
        (pt (EMProduct (suc n))) (coordinates-pointed (suc n) .snd)
        (isEquiv[f∘equivFunA≃B]→isEquiv[f]
          (Ω→ (coordinates-pointed (suc n)) .fst) (EM≃ΩEM+1 {G = Product} n)
          (subst isEquiv (sym (funExt (loop-square n))) (coordinate-loops n e .snd))))

  coordinates-is-equivalence : (n : ℕ) → isEquiv (coordinates n)
  coordinates-is-equivalence zero = idEquiv (Product .fst) .snd
  coordinates-is-equivalence (suc n) = step-is-equivalence n (coordinates-is-equivalence n)

  coefficient-product-equivalence : (n : ℕ) → EM∙ Product n ≃∙ EMProduct n
  coefficient-product-equivalence n =
    (coordinates n , coordinates-is-equivalence n) , coordinates-pointed n .snd
