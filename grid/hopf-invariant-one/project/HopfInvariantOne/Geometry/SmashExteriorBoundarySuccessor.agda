{-# OPTIONS --safe --cubical --lossy-unification #-}
module HopfInvariantOne.Geometry.SmashExteriorBoundarySuccessor where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Data.Nat.Base using (ℕ; suc)
open import Cubical.Data.Unit using (tt)
open import Cubical.Data.Sum.Base using () renaming (inl to left)
open import Cubical.HITs.Pushout.Base using (inl; inr; push)
open import Cubical.HITs.Susp.Base using (suspFun∙)
import HopfInvariantOne.Geometry.SmashExteriorBoundaryTransport as Exterior
import HopfInvariantOne.Geometry.SmashProjectedBoundaryCells as Cells
import HopfInvariantOne.Geometry.CofiberCounit as Cof

module At {ℓ : Level} (F G : ℕ → Pointed ℓ) (f : (i : ℕ) → F (suc i) →∙ F i)
  (g : (j : ℕ) → G (suc j) →∙ G j) (n i j : ℕ) where
  module K = Exterior.At F G f g (suc n) i j using (module L; module X; q)
  module B = Cells.At.Vertex F G f g (suc n) i j (left tt) (left tt) using (attach; normal; module L; module B; restricts; boundary)
  private
    agrees : (x : K.L.O.First.P) → B.attach .fst x ≡ K.L.O.First.attachment x
    agrees (inl x) = refl
    agrees (inr x) = refl
    agrees (push x t) = refl

    same : (x : typ B.L.L) → K.X.A.V.collapse x ≡ K.L.collapse x
    same (inl x) = refl
    same (inr x) = refl
    same (push x t) = refl

    components : (x : typ B.L.L) → B.normal x ≡ K.q .fst (K.L.factor x)
    components x = sym (B.restricts x) ∙ K.X.projected x ∙ cong (K.X.factor .fst) (same x)

  source : K.L.Form (B.attach .fst)
  source = K.L.change (B.attach .fst) agrees

  boundary : B.B.projected ≡ suspFun∙ (K.q .fst) ∘∙ (K.L.P.right-boundary ∘∙ ≃∙map (source .fst))
  boundary = Exterior.combine (Cof.connecting∙ (B.attach .fst)) (K.L.P.right-boundary ∘∙ ≃∙map (source .fst))
    B.B.projected B.normal (K.q .fst) K.L.factor B.boundary components (source .snd)
