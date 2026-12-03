{-# OPTIONS --safe --cubical --lossy-unification #-}
module HopfInvariantOne.Geometry.SmashInnerTensorSuccessor where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Data.Nat.Base using (ℕ; suc; _+_)
open import Cubical.Data.Unit using (tt)
open import Cubical.Data.Sum.Base using () renaming (inl to left; inr to right)
open import Cubical.HITs.Pushout.Base using (inl; inr; push)
open import Cubical.HITs.Susp.Base using (suspFun∙)
import HopfInvariantOne.Geometry.SmashExteriorBoundaryTransport as General
import HopfInvariantOne.Geometry.SmashInnerTensorSource as Local
import HopfInvariantOne.Geometry.SmashInnerIncidentSuccessor as Inner
import HopfInvariantOne.Geometry.SmashProjectedBoundaryCells as Cells
import HopfInvariantOne.Geometry.CofiberCounit as Cof
import HopfInvariantOne.Geometry.SmashInnerTensorQuotient as Target

module At {ℓ : Level} (F G : ℕ → Pointed ℓ) (f : (i : ℕ) → F (suc i) →∙ F i)
  (g : (j : ℕ) → G (suc j) →∙ G j) (n i j : ℕ) where
  module K = Local.At (f i) (g (suc (n + j))) using (module K; module N; factor; Form; change; bdy)
  module I = Inner.At F G f g n i j using (module O; module R; projection)
  module T = Target.At (f (suc i)) (g (suc (n + j))) using (a; q; computes)
  module B = Cells.At.Vertex F G f g (suc n) i j (left tt) (right (left tt)) using (attach; normal; module L; module B; restricts; boundary)
  private
    agrees : (x : K.K.O.First.P) → B.attach .fst x ≡ K.K.O.First.attachment x
    agrees (inl x) = refl
    agrees (inr x) = refl
    agrees (push x t) = refl

    same : (x : typ B.L.L) → I.R.collapse x ≡ K.K.collapse x
    same (inl x) = refl
    same (inr x) = refl
    same (push x t) = refl

    components : (x : typ B.L.L) → B.normal x ≡ T.a .fst (T.q .fst (K.factor x))
    components x = sym (B.restricts x) ∙ I.projection x ∙ T.computes (I.R.collapse x)
      ∙ cong (λ z → T.a .fst (T.q .fst (K.N.S.forward .fst z))) (same x)

  source : K.Form (B.attach .fst)
  source = K.change (B.attach .fst) agrees

  boundary : B.B.projected ≡ suspFun∙ ((T.a ∘∙ T.q) .fst) ∘∙ (K.bdy ∘∙ ≃∙map (source .fst))
  boundary = General.combine (Cof.connecting∙ (B.attach .fst)) (K.bdy ∘∙ ≃∙map (source .fst))
    B.B.projected B.normal ((T.a ∘∙ T.q) .fst) K.factor B.boundary components (source .snd)
