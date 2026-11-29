{-# OPTIONS --safe --cubical #-}
module Hopf.Cochains.CochainCoordinateChange where

-- Ordinary univalence changes the complete incidence coordinate type.
-- The equivalence preserves constants and all region restrictions; its
-- normalization is part of the package transported by equivalence induction.
-- This is not the separate theorem removing cells outside a region.

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Equiv
open import Cubical.Foundations.Univalence using (EquivJ)
open import Cubical.Data.Nat using (ℕ)
import Hopf.Cochains.BoundedCochains as Core
import Hopf.Cochains.BoundedPost10 as Post
import Hopf.Cochains.SectionChangePackage as Packages
open import Hopf.Foundations.EquivalenceInductionComputation using (equivJRefl)

module Construction {ℓ : Level}
  (D : Type ℓ) (proper inclusive : D → D → Type ℓ)
  (weaken : {p q : D} → proper p q → inclusive p q)
  (rank : D → ℕ) where

  module Target = Core.Construction D proper inclusive weaken rank
    using (Cochain9; const9; res9)
  module TargetPost = Post.Construction D proper inclusive weaken rank using (post9)

  module Pulled (A : Type ℓ) (e : A ≃ D) where
    f = equivFun e
    module Source = Core.Construction A
      (λ p q → proper (f p) (f q))
      (λ p q → inclusive (f p) (f q))
      (λ {p} {q} h → weaken {f p} {f q} h)
      (λ p → rank (f p)) using (Cochain9; const9; res9)
    module SourcePost = Post.Construction A
      (λ p q → proper (f p) (f q))
      (λ p q → inclusive (f p) (f q))
      (λ {p} {q} h → weaken {f p} {f q} h)
      (λ p → rank (f p)) using (post9)

    module Q = Packages.Construction D Target.Cochain9
      (λ U X → Source.Cochain9 (λ p → U (f p)) X)
      Target.const9
      (λ U {X} → Source.const9 (λ p → U (f p)) {X = X})
      Target.res9
      (λ j {X} → Source.res9 (λ p u → j (f p) u) {X = X})
      TargetPost.post9
      (λ U h → SourcePost.post9 (λ p → U (f p)) h)
    open Q public renaming (Package to Change9; cochainEquiv to coordinateEquiv)

  identityChange9 : Pulled.Change9 D (idEquiv D)
  identityChange9 = Packages.Identity.identity D Target.Cochain9
    Target.const9 Target.res9 TargetPost.post9

  abstract
    change9 : {A : Type ℓ} (e : A ≃ D) → Pulled.Change9 A e
    change9 {A} e = EquivJ (λ A e → Pulled.Change9 A e) identityChange9 e

    change9Refl : change9 (idEquiv D) ≡ identityChange9
    change9Refl = equivJRefl (λ A e → Pulled.Change9 A e) identityChange9
