{-# OPTIONS --safe --cubical #-}
module HopfInvariantOne.Geometry.SmashExteriorBoundaryTransport where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.GroupoidLaws
open import Cubical.Data.Nat.Base using (ℕ; suc; _+_)
open import Cubical.Data.Sigma
open import Cubical.HITs.Pushout.Base using (cofib∙)
open import Cubical.HITs.SmashProduct.Base using (_⋀∙_; _⋀→∙_)
open import Cubical.HITs.Susp.Base using (Susp∙; suspFun∙)
open import Cubical.HITs.Susp.Properties using (suspFunComp)
import HopfInvariantOne.Geometry.CofiberCounit as Cof
import HopfInvariantOne.Geometry.SmashExteriorLocalBoundary as Local
import HopfInvariantOne.Geometry.SmashExteriorIncidentQuotient as Exterior

combine : ∀ {ℓ} {A : Pointed ℓ} {U V W : Type ℓ}
  (δ : A →∙ Susp∙ U) (ρ : A →∙ Susp∙ V) (β : A →∙ Susp∙ W)
  (p : U → W) (h : V → W) (d : U → V)
  → β ≡ suspFun∙ p ∘∙ δ
  → ((x : U) → p x ≡ h (d x))
  → ρ ≡ suspFun∙ d ∘∙ δ
  → β ≡ suspFun∙ h ∘∙ ρ
combine δ ρ β p h d boundary factor local = boundary
  ∙ cong (_∘∙ δ) (cong suspFun∙ (funExt factor) ∙ ΣPathP (suspFunComp h d , rUnit refl))
  ∙ ∘∙-assoc (suspFun∙ h) (suspFun∙ d) δ ∙ cong (suspFun∙ h ∘∙_) (sym local)

module At {ℓ : Level} (F G : ℕ → Pointed ℓ) (f : (i : ℕ) → F (suc i) →∙ F i)
  (g : (j : ℕ) → G (suc j) →∙ G j) (n i j : ℕ) where
  r = n + j
  module L = Local.At (f i) (g r) using (module O; module P; Form; factor; collapse; change)
  module X = Exterior.At F G f g n i j using (module A; projected; factor)
  m = suc r
  q : cofib∙ (f i .fst) ⋀∙ G m →∙ cofib∙ (f i .fst) ⋀∙ cofib∙ (g m .fst)
  q = idfun∙ (cofib∙ (f i .fst)) ⋀→∙ Cof.PointedArrow.quotient (g m)
