{-# OPTIONS --safe --cubical --lossy-unification #-}
module HopfInvariantOne.Geometry.SmashExteriorTensorBoundary where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Data.Nat.Base using (ℕ; suc; _+_)
open import Cubical.Data.Sigma
open import Cubical.HITs.Pushout.Base using (cofib∙)
open import Cubical.HITs.Susp.Base using (Susp∙; suspFun∙)
open import Cubical.HITs.SmashProduct.Base using (_⋀∙_; _⋀→∙_)
import HopfInvariantOne.Geometry.CofiberCounit as Cof
import HopfInvariantOne.Geometry.SmashPushoutProduct as Prod
import HopfInvariantOne.Geometry.SmashCofiberRightConnecting as Connect
import HopfInvariantOne.Geometry.SmashExteriorIncidentBoundary as Component

module Tensor {ℓ : Level} {A A′ B B′ : Pointed ℓ} (f : A →∙ A′) (g : B →∙ B′) where
  module P = Prod.Construction f g using (Target; right-boundary)
  module R = Connect.Right (cofib∙ (f .fst)) g using (module S; inverse-connecting-square)
  suspension = R.S.equivalence
  back = ≃∙map (invEquiv∙ suspension)
  boundary : P.Target →∙ (cofib∙ (f .fst) ⋀∙ Susp∙ (typ B))
  boundary = idfun∙ (cofib∙ (f .fst)) ⋀→∙ Cof.connecting∙ (g .fst)

  local : P.right-boundary ≡ back ∘∙ boundary
  local = sym (∘∙-idʳ P.right-boundary)
    ∙ cong (_∘∙ P.right-boundary) (sym (≃∙→ret/sec∙ suspension .fst))
    ∙ ∘∙-assoc back R.S.forward P.right-boundary
    ∙ cong (back ∘∙_) R.inverse-connecting-square

module At {ℓ : Level} (F G : ℕ → Pointed ℓ) (f : (i : ℕ) → F (suc i) →∙ F i)
  (g : (j : ℕ) → G (suc j) →∙ G j) (n i j : ℕ) where
  module C = Component.At F G f g using (module K; module B; boundary)
  module T = Tensor (f i) (g (n + j)) using (back; boundary; local)
  cell : cofib∙ (C.B.attach n i j .fst) ≃∙ C.K.L.P.Target n i j
  cell = C.boundary n i j .fst

  boundary : C.B.B.projected n i j ≡
    suspFun∙ (C.K.q n i j .fst) ∘∙ ((T.back ∘∙ T.boundary) ∘∙ ≃∙map cell)
  boundary = C.boundary n i j .snd ∙ cong (λ a → suspFun∙ (C.K.q n i j .fst) ∘∙ (a ∘∙ ≃∙map cell)) T.local
