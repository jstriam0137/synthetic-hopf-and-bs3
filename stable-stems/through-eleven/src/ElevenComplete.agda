{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module ElevenComplete where

-- Assemble the three primary charts using addition. The diagonal
-- generator has one chosen coordinate at two and one at three.
open import Cubical.Foundations.Prelude
open import Cubical.Data.Nat.Base using (ℕ)
open import Cubical.Data.Unit using (tt)
open import Cubical.HITs.Sn.Base using (S₊∙)
import Cubical.HITs.PropositionalTruncation as T
import Cubical.HITs.SetTruncation as S
open import Cubical.Homotopy.Group.Base using (π'-comm)
open import Cubical.Algebra.Group.Base using (Group₀; GroupStr)
open import Cubical.Algebra.Group.Morphisms using (GroupEquiv)
open import Cubical.Algebra.Group.MorphismProperties using (compGroupEquiv)
open import Cubical.Algebra.Group.Instances.IntMod using (ℤGroup/_)
open import StemSeven.TorsionTransfer using (inverse)
open import StemSeven.CoprimeSplit using (product; module On)
open import StableStems.Range using (module Stem)
open import ElevenStability using (stabilize) renaming (Stable to G)
open import ElevenExponent public using (period)
open import ElevenTwoPrimary public using (Candidate; exists)
open import ElevenThreePrimary public using (Root; roots)
import Cubical.Algebra.Group.DirProd
import SpectrumCharts as Sections
import Cyclic504 as CRT
import ElevenTwoBound
import ElevenTwoPrimary
import ElevenThreePrimary
import SevenPrimary

module Two where
  open ElevenTwoPrimary public
module Three where
  open ElevenThreePrimary public
module Seven where
  open SevenPrimary public

private
  module A = GroupStr (snd G)
  module B (d : Candidate) = ElevenTwoBound.Detected.Complete Two.nonzero d Two.upper
  module C = Three.Stable 0
  module D = Seven.Stable 0
  module K = On G (π'-comm 22 {A = S₊∙ 13})
  module Odd = K.Split 9 7 (inverse 9 7 4 3 refl)
  module All = K.Split 8 63 (inverse 8 63 7 55 refl)

  odd : Root → GroupEquiv (Cubical.Algebra.Group.DirProd.DirProd (ℤGroup/ 9) (ℤGroup/ 7)) (K.L.group 63)
  odd w = compGroupEquiv (product (C.marked w) D.chart) Odd.equivalence

parts : Candidate → Root → GroupEquiv CRT.P G
parts d w = compGroupEquiv (product (B.chart d) (odd w))
  (compGroupEquiv All.equivalence (K.full 504 period))

chart : Candidate → Root → GroupEquiv (ℤGroup/ 504) G
chart d w = compGroupEquiv CRT.chart (parts d w)

generator : Candidate → Root → fst G
generator d w = fst d A.· (fst stabilize (Three.x w) A.· D.element)

abstract
  one : (d : Candidate) (w : Root) → fst (fst (chart d w)) (1 , tt) ≡ generator d w
  one d w = cong (fst (fst (parts d w))) CRT.one
    ∙ cong₂ A._·_ (B.mark d) (cong₂ A._·_ (C.one w) (cong fst D.at-one))

module Along {Y : Group₀} (e : GroupEquiv G Y) where
  marked : Candidate → Root → GroupEquiv (ℤGroup/ 504) Y
  marked d w = compGroupEquiv (chart d w) e

  cyclic : T.∥ GroupEquiv (ℤGroup/ 504) Y ∥₁
  cyclic = T.rec T.squash₁ (λ d → T.map (marked d) roots) exists

  at-one : (d : Candidate) (w : Root) →
    fst (fst (marked d w)) (1 , tt) ≡ fst (fst e) (generator d w)
  at-one d w = cong (fst (fst e)) (one d w)

module Stable (k : ℕ) = Along (Stem.stabilize 11 k)
module Spectrum (k : ℕ) = Along (Sections.from-base 11 k)

abstract
  compare : (k : ℕ) (d : Candidate) (w : Root) (v : fst (ℤGroup/ 504)) →
    fst (fst (Spectrum.marked k d w)) v ≡
      fst (fst (Sections.from-stem 11 k)) (fst (fst (Stable.marked k d w)) v)
  compare k d w v = natural (fst (fst (chart d w)) v)
    where
    natural : (x : fst G) → fst (fst (Sections.from-base 11 k)) x ≡
      fst (fst (Sections.from-stem 11 k)) (fst (fst (Stem.stabilize 11 k)) x)
    natural = S.elim (λ _ → S.isSetPathImplicit) λ f →
      Sections.from-base-on-representative 11 k f
        ∙ cong (fst (fst (Sections.from-stem 11 k))) (sym (Stem.on-representative 11 f k))
