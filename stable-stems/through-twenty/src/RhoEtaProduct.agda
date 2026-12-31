{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality #-}
module RhoEtaProduct where

-- The seventh-filtration generator in stem sixteen is a genuine
-- right multiple of η. This statement makes no choice of generator
-- for the long cyclic factor in stem fifteen.
open import Cubical.Foundations.Prelude
import Cubical.HITs.PropositionalTruncation as T
open import Cubical.HITs.Sn.Base using (S₊∙)
open import Cubical.Homotopy.Group.Base using (π')
open import Cubical.Algebra.Group.Morphisms using (isInIm)
open import HopfWitnesses using (η₆₀)
open import StableTower
import StemSeven.EtaPre as P
import StableTimeline
import SixteenEstimate
import RhoEtaReading
import SixteenFiltrationLine as Line

module With = P.With η₆₀
by-eta = With.At.by (S₊∙ 46)
private
  module Over (t : T₁₂) where
    open StableTimeline.Over t using (X₀; module B₀; module B₁; module B₂; X₃)
    open RhoEtaReading.Over t using (pre)
    open SixteenEstimate.Over t using (f₃)
    h = B₂.proj 60
    k = B₁.proj 60
    l = B₀.proj 60
    down : π' 61 X₃ → π' 61 X₀
    down x = fst l (fst k (fst h x))
    abstract
      commute : (x : π' 61 X₃) → fst f₃ (fst pre x) ≡ fst by-eta (down x)
      commute x = cong (fst (B₀.proj 61)) (cong (fst (B₁.proj 61))
        (With.commute B₂.S.projection x) ∙ With.commute B₁.S.projection (fst h x))
        ∙ With.commute B₀.S.projection (fst k (fst h x))

      obtain : isInIm by-eta Line.generator
      obtain = T.map (λ { (x , m) → down x , sym (commute x)
        ∙ Line.unique (fst f₃ (fst pre x)) Line.generator T.∣ t , m ∣₁ Line.late })
        (RhoEtaReading.Over.multiple t)

abstract
  product : isInIm by-eta Line.generator
  product = T.rec T.squash₁ Over.obtain exists₁₂
