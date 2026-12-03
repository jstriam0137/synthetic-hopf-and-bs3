{-# OPTIONS --safe --cubical --guardedness #-}
module HopfInvariantOne.Continuation.RelativeRepresentativeLift where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Pointed.Fiber using (fiber∙)
open import Cubical.Foundations.Pointed.Homogeneous using (isHomogeneous; →∙Homogeneous≡)
open import Cubical.Foundations.Equiv using (invEq)
open import Cubical.Data.Nat using (ℕ)
open import Cubical.Data.Sigma
open import Cubical.Algebra.AbGroup.Base
open import Cubical.Algebra.Group.Morphisms using (IsGroupHom)
import Cubical.HITs.PropositionalTruncation as PT
open import HopfInvariantOne.Geometry.HomotopyLES using (πAb; πAbMap)
open import HopfInvariantOne.Geometry.RelativeLoopShift using (homotopy-loop-shift-one)
open import HopfInvariantOne.Geometry.LoopPointwiseHomotopy using (map-compose; map-compose-path)
import HopfInvariantOne.Geometry.FiberSquareNaturality as F
import HopfInvariantOne.Geometry.CanonicalLoopLES as LES
import HopfInvariantOne.Geometry.ShiftedCanonicalLES as Shift
import HopfInvariantOne.Serre.GeometricRelativeExactness as Exact

-- Lift a compatible pair, preserving both its prescribed absolute value
-- and its prescribed short relative class. Only the short fiber needs
-- homogeneity. Single EM stages in the sphere tower have this property.
module At {A B C : Pointed₀} (f : A →∙ B) (g : B →∙ C)
  (hom : isHomogeneous (fiber∙ g)) (n : ℕ) where
  private
    h = g ∘∙ f
    res = F.pre-fiber g f
    module S = LES.Sequence g n
    module L = LES.Sequence h n
    module Fg = AbGroupStr (πAb n (fiber∙ g) .snd)
    module Fh = AbGroupStr (πAb n (fiber∙ h) .snd)
    module Ag = AbGroupStr (πAb n A .snd)
    module Bg = AbGroupStr (πAb n B .snd)
    r = πAbMap n res
    step = πAbMap n f

  module On (x : πAb n (fiber∙ g) .fst) (v : πAb n A .fst)
    (same : step .fst v ≡ S.projection .fst x) where
    CompatibleLift = PT.∥ Σ[ y ∈ πAb n (fiber∙ h) .fst ]
      ((r .fst y ≡ x) × (L.projection .fst y ≡ v)) ∥₁

    lift-pair : CompatibleLift
    lift-pair = PT.rec PT.squash₁ adjust (L.kernel-forward v
      (map-compose n g f v ∙ cong (S.forward .fst) same ∙ S.forward-projection-zero x))
      where
      adjust : Σ[ y ∈ πAb n (fiber∙ h) .fst ] (L.projection .fst y ≡ v) → CompatibleLift
      adjust (y , proj-y) = PT.map add-boundary
        (Exact.Construction.At.kernel-projection g hom n delta killed)
        where
        ry = r .fst y
        delta = x Fg.- ry
        same-proj : S.projection .fst ry ≡ S.projection .fst x
        same-proj = map-compose-path n (F.projection g) res
          (f ∘∙ F.projection h) (F.pre-projection g f) y
          ∙ map-compose n f (F.projection h) y ∙ cong (step .fst) proj-y ∙ same
        killed : S.projection .fst delta ≡ Bg.0g
        killed = IsGroupHom.pres· (S.projection .snd) x (Fg.- ry)
          ∙ cong (Bg._+_ (S.projection .fst x))
               (IsGroupHom.presinv (S.projection .snd) ry ∙ cong (Bg.-_) same-proj)
          ∙ Bg.+InvR (S.projection .fst x)
        add-boundary : Σ[ u ∈ _ ] (Shift.Sequence.boundary g n .fst u ≡ delta)
          → Σ[ z ∈ πAb n (fiber∙ h) .fst ]
            ((r .fst z ≡ x) × (L.projection .fst z ≡ v))
        add-boundary (u , hits) = z , res-z , proj-z
          where
          loop = invEq (homotopy-loop-shift-one n C .fst) u
          dy = L.boundary .fst loop
          z = dy Fh.+ y
          res-z : r .fst z ≡ x
          res-z = IsGroupHom.pres· (r .snd) dy y
            ∙ cong (λ z → z Fg.+ ry) (map-compose-path n res (F.boundary h) (F.boundary g)
                (→∙Homogeneous≡ hom (funExt (F.pre-boundary-point g f))) loop ∙ hits)
            ∙ sym (Fg.+Assoc x (Fg.- ry) ry)
            ∙ cong (Fg._+_ x) (Fg.+InvL ry) ∙ Fg.+IdR x
          proj-z : L.projection .fst z ≡ v
          proj-z = IsGroupHom.pres· (L.projection .snd) dy y
            ∙ cong₂ Ag._+_ (L.projection-boundary-zero loop) proj-y ∙ Ag.+IdL v
