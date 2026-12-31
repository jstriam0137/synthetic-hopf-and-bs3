{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality #-}
module SeventeenEarlyAxes where

-- The first two marked products are separated from the deeper filtration.
-- The κν lift to X₅ has nonzero reading independent of the lift,
-- since the reading vanishes on the boundary.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Data.Unit using (tt)
open import Cubical.Relation.Nullary using (¬_)
import Cubical.Data.Empty as Empty
open import Cubical.HITs.Sn.Base using (S₊∙)
import Cubical.HITs.PropositionalTruncation as T
import Cubical.HITs.SetTruncation as ST
open import Cubical.Homotopy.Group.Base using (π')
open import Cubical.Algebra.Group.Morphisms using (isInIm)
open import StableTower
open import StableProfiles
open import HopfWitnesses using (ν₆₀; nu60; η₆₂)
import StableTimeline
import StableHopfReadings
open import KappaNuSphere using (Y; κν)
open import EtaStarStable using (by-eta)
open import EtaStarChoice using (η*; member)
import FourteenDepth
import EtaStarDetectionAll
import KappaNuAxis
import KappaNuStable as K
import BinaryCoordinate
import DivisibleKernel
import SeventeenTailInjection
open ST using (∣_∣₂)

η*η : fst Y
η*η = fst by-eta η*

module Over (t : T₁₂) where
  open StableTimeline.Over t using
    (module B₀; module B₁; X₂; X₄; o₄; module B₄; X₅; o₅; module B₅; module D₅; X₆)
  open SeventeenTailInjection.Over t using (f₂; f₄; f₅; f₆)
  open KappaNuAxis.Over t using (outside; survives; invisible)
  private
    module A = StableHopfReadings.Over.KappaNu t ν₆₀ using (lifts)
    module R = BinaryCoordinate.On 62 P5 40 X₅ o₅ (o₅ (6 , tt)) (D₅.null (6 , tt)) using (next; r)
    p = B₀.S.projection
    q = B₁.S.projection
    abstract
      square : (v : S₊∙ 62 →∙ X₂) →
        fst f₂ ∣ v ∘∙ η₆₂ ∣₂ ≡ fst by-eta ∣ p ∘∙ (q ∘∙ v) ∣₂
      square v = cong ∣_∣₂ (cong (p ∘∙_) (sym (∘∙-assoc q v η₆₂))
        ∙ sym (∘∙-assoc p (q ∘∙ v) η₆₂))

  abstract
    early : (x : π' 63 X₄) → ¬ (η*η ≡ fst f₄ x)
    early x e = T.rec Empty.isProp⊥ (λ { (v , nz , a) →
      outside v nz x (square v ∙ cong (fst by-eta) a ∙ e) })
      (EtaStarDetectionAll.Over.detect t η* member)

    middle : isInIm f₄ κν
    middle = T.map (λ { (v , _ , e) → v , e }) (K.Over.detected t)

    separate : (x : π' 63 X₆) → ¬ (κν ≡ fst f₆ x)
    separate x h = T.rec Empty.isProp⊥ (λ { (u , nz) → T.rec Empty.isProp⊥
      (λ { (v , live , e) → live (DivisibleKernel.Compare.equal f₅ R.r invisible
        ∣ v ∣₂ (fst (B₅.proj 62) x) (cong (λ w → fst f₄ ∣ w ∣₂) e ∙
          K.Over.read-nu t u (survives u nz) ∙ h) ∙ R.next x) }) (A.lifts nu60 u nz) })
      (FourteenDepth.Over.hit t K.odd)
