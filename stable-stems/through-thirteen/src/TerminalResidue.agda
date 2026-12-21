{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module TerminalResidue where

-- The full bracket is one coset modulo 3G. In the cyclic group
-- of order 504 its residue is detected exactly by multiplication
-- by 168. No choice of a generator of G enters the readout.
open import Cubical.Foundations.Prelude
import Cubical.Foundations.Univalence
open import Cubical.Foundations.Pointed
open import Cubical.Data.Int.Base using (pos)
open import Cubical.HITs.Sn.Base using (S₊∙)
import Cubical.HITs.PropositionalTruncation as T
import Cubical.HITs.SetTruncation as ST
open import Cubical.Homotopy.Group.Base using (π'-comm; π'∘∙Hom; 1π')
open import Cubical.Algebra.Group.Base using (GroupStr)
open import Cubical.Algebra.Group.Morphisms using (IsGroupHom)
open import Cubical.Algebra.Group.ZAction using (_ℤ[_]·_; rUnitℤ·)
open import StemSeven.TorsionTransfer using (module Torsion)
open import StemSeven.Cyclic120 using (module Chart)
open import StemThree.TwoPrimaryReadout using (multiply)
open import StableStems.Range using (module Stem)
open import HigherStems.ScalarComposition using (degree; source-degree)
open import HigherStems.SuspendedDegree using (suspended-degree-class)
open import ThreeByThree using (Period)
open import TerminalReadout using (G)
import TerminalReadout
import ElevenComplete
import TodaCoset
open ST using (∣_∣₂)

private
  module X = GroupStr (snd G)
  module Test = Torsion G (π'-comm 27 {A = S₊∙ 18}) 168

abstract
  period : (x : fst G) → Period 504 G x
  period x = T.rec (X.is-set _ _) (λ e → Chart.period 503 G e x) (ElevenComplete.Stable.cyclic 5)

module For (f : S₊∙ 21 →∙ S₊∙ 18) (g : S₊∙ 28 →∙ S₊∙ 21)
    (a : Period 3 (Stem.G 3 13) ∣ f ∣₂) (b : Period 3 (Stem.G 7 12) ∣ g ∣₂) where
  open TerminalReadout.For f g a b
  module C = TodaCoset.For f g (degree 27 3)

  private
    abstract
      scalar : (v : fst G) → fst C.pre v ≡ pos 3 ℤ[ G ]· v
      scalar = ST.elim (λ _ → ST.isSetPathImplicit) λ u →
        cong (fst (π'∘∙Hom 28 u)) (suspended-degree-class 27 3) ∙ source-degree 28 3 u

      before : (v : fst G) → Period 168 G (fst C.pre v)
      before v = cong (pos 168 ℤ[ G ]·_) (scalar v) ∙ sym (multiply G v 168 3) ∙ period v

      after : (v : fst C.R) → Period 168 G (fst C.post v)
      after = ST.elim (λ _ → ST.isSetPathImplicit) λ u →
        cong (pos 168 ℤ[ G ]·_) (annihilate u) ∙ rUnitℤ· G (pos 168)

      kernel : (x : fst G) → Period 168 G x → C.Coset X.1g x
      kernel x t = T.map (λ e →
        let v , p = Chart.divide 503 G e 167 3 refl x t in
        v , 1π' 29 , cong₂ X._·_ (scalar v ∙ p)
          (X.·IdL _ ∙ IsGroupHom.pres1 (snd C.post)) ∙ X.·IdR x)
        (ElevenComplete.Stable.cyclic 5)

    module R = C.Read Test.scale before after

  abstract
    invariant : (c d : V.Candidate) → pos 168 ℤ[ G ]· fst c ≡ pos 168 ℤ[ G ]· fst d
    invariant = R.independent

    exact : (c : V.Candidate) (x : fst G) → V.Member x ≡
      (pos 168 ℤ[ G ]· x ≡ pos 168 ℤ[ G ]· fst c)
    exact c = R.exact T.∣ c ∣₁ kernel

    zero : (c : V.Candidate) → V.Member X.1g ≡ Period 168 G (fst c)
    zero c = exact c X.1g ∙ cong (λ z → z ≡ pos 168 ℤ[ G ]· fst c) (rUnitℤ· G (pos 168))
      ∙ symPath
      where
      symPath : (X.1g ≡ pos 168 ℤ[ G ]· fst c) ≡ Period 168 G (fst c)
      symPath = Cubical.Foundations.Univalence.hPropExt (X.is-set _ _) (X.is-set _ _) sym sym
