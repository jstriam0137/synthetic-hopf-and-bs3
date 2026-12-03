{-# OPTIONS --safe --cubical --guardedness #-}
module HopfInvariantOne.Geometry.GeometricArmDifference where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Pointed.Fiber using (fiber∙)
open import Cubical.Data.Nat using (ℕ)
open import Cubical.Algebra.AbGroup.Base
open import Cubical.Algebra.Group.Morphisms using (IsGroupHom)
open import Cubical.Homotopy.Connected using (isConnected)
open import Cubical.Homotopy.Loopspace using (Ω→)
import Cubical.HITs.PropositionalTruncation as PT
open import HopfInvariantOne.Geometry.HomotopyLES using (πAb; πAbMap)
open import HopfInvariantOne.Geometry.LoopPointwiseHomotopy using (map-compose; map-compose-path)
import HopfInvariantOne.Geometry.SimplyConnectedPointedComparison as Simple
import HopfInvariantOne.Geometry.FiberNullDifference as Change
import HopfInvariantOne.Geometry.FiberSquareNaturality as F

module At {K P T D E : Pointed₀} (k : K →∙ P) (u : T →∙ K)
  (lp rp : k ∘∙ u ≡ const∙ T P) (upper : E →∙ D) (middle : P →∙ D) (high : K →∙ E)
  (corner : middle ∘∙ k ≡ upper ∘∙ high) (connected : isConnected 3 (typ (fiber∙ upper))) where
  module H = F.Square k upper high middle corner using (on-fiber; boundary-point)
  private module Faces = Change.Construction k u lp rp using (left-lift; right-lift; comparison; formula)
  left = H.on-fiber ∘∙ Faces.left-lift
  right = H.on-fiber ∘∙ Faces.right-lift
  edge = F.boundary upper ∘∙ (Ω→ middle ∘∙ Faces.comparison)
  private
    comparison : PT.∥ H.on-fiber ∘∙ (F.boundary k ∘∙ Faces.comparison) ≡ edge ∥₁
    comparison = PT.map (λ e → sym (∘∙-assoc H.on-fiber (F.boundary k) Faces.comparison)
      ∙ cong (_∘∙ Faces.comparison) e ∙ ∘∙-assoc (F.boundary upper) (Ω→ middle) Faces.comparison)
      (Simple.comparison connected (H.on-fiber ∘∙ F.boundary k) (F.boundary upper ∘∙ Ω→ middle) H.boundary-point)
  module On (n : ℕ) (z : πAb n T .fst) where
    module G = AbGroupStr (πAb n (fiber∙ upper) .snd)
    l = πAbMap n left .fst z
    r = πAbMap n right .fst z
    e = πAbMap n edge .fst z
    private
      h = πAbMap n H.on-fiber
      sum : r ≡ l G.+ e
      sum = map-compose n H.on-fiber Faces.right-lift z ∙ cong (h .fst) (Faces.formula n z)
        ∙ IsGroupHom.pres· (h .snd) (πAbMap n Faces.left-lift .fst z)
            (πAbMap n (F.boundary k) .fst (πAbMap n Faces.comparison .fst z))
        ∙ cong₂ G._+_ (sym (map-compose n H.on-fiber Faces.left-lift z))
          (cong (h .fst) (sym (map-compose n (F.boundary k) Faces.comparison z))
           ∙ PT.rec (G.is-set _ _) (λ j → map-compose-path n H.on-fiber (F.boundary k ∘∙ Faces.comparison) edge j z) comparison)
    abstract
      difference : e ≡ G.- l G.+ r
      difference = sym (G.+IdL e) ∙ cong (λ v → v G.+ e) (sym (G.+InvL l))
        ∙ sym (G.+Assoc (G.- l) l e) ∙ cong ((G.- l) G.+_) (sym sum)
