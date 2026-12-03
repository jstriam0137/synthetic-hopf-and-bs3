{-# OPTIONS --safe --cubical --lossy-unification #-}
module HopfInvariantOne.Geometry.StaircaseSuccessorSharedTop where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.GroupoidLaws
open import Cubical.Data.Nat.Base using (ℕ; suc; _+_)
open import Cubical.Data.Unit using (tt)
open import Cubical.Data.Sum.Base using () renaming (inl to left; inr to right)
open import Cubical.HITs.Pushout.Base using (push; inr)
import HopfInvariantOne.Geometry.Staircase as Stair
import HopfInvariantOne.Geometry.StaircaseTopTailReadout as Read
import HopfInvariantOne.Geometry.StaircaseFirstTrack as Corr
import HopfInvariantOne.Geometry.StaircaseBasedHeadCone as Cone
import HopfInvariantOne.Geometry.StaircaseLayerProjections as LP
import HopfInvariantOne.Geometry.RelativeVertexNormalization as Rel

module At {ℓ : Level} (grid : Stair.Grid ℓ) (n i j : ℕ) (x : typ (Stair.Grid.D grid (suc i) (suc (suc (n + j))))) where
  module R = Read.At grid (suc n) i j x
  module C = Cone.At.First grid n (suc i) j x
  module T = Corr.At.Successor grid n (suc i) j x
  private
    k = R.N.Q.right-ambient
    p = R.E.path
  opaque
    straight : R.inner ≡ C.p
    straight = cong-∙∙ k (sym (R.G.source (suc (suc n)) i j (left tt) x)) (push x)
         (R.G.target (suc (suc n)) i j (left tt) x)
      ∙ (λ t → doubleCompPath-filler refl T.residual refl (~ t)) ∙ T.simplifies

  module Second where
    module S = R.AtSlot (left tt)
    fixed : PathP (λ t → S.T.l t ≡ S.T.r t) (cong S.T.m R.E.path) C.path
    fixed = S.finish C.p straight C.path C.incident
    computes : S.T.normalized ≡ C.path
    computes = Rel.read S.T.l S.T.r (cong S.T.m R.E.path) C.path fixed

  module Later (s : LP.Slot n) where
    module S = R.AtSlot (right s)
    module K = C.Later s
    fixed : PathP (λ t → S.T.l t ≡ S.T.r t) (cong S.T.m R.E.path) refl
    fixed = S.finish C.p straight refl K.nonincident
    computes : S.T.normalized ≡ refl
    computes = Rel.read S.T.l S.T.r (cong S.T.m R.E.path) refl fixed
