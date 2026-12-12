{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module UnstableSixImage where

-- The first desuspension into dimension six has at most sixty values.
-- The estimate uses the known sixfold image and not a cardinality
-- assumption on π₁₀(S³).
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Function using (_∘_)
open import Cubical.Data.Int.Base using (pos)
open import Cubical.Algebra.Group.Base using (GroupStr)
open import Cubical.Algebra.Group.Morphisms using (IsGroupHom)
open import Cubical.Algebra.Group.MorphismProperties using (isInjective→isMono)
open import Cubical.Algebra.Group.ZAction using (_ℤ[_]·_; rUnitℤ·)
import Cubical.HITs.PropositionalTruncation as T
open import StemThree.FiniteFamilyBound using (ImageBound; image-via; source-bound; precompose-surjection)
open import StemThree.BoundTransfers using (group-equiv-bound; fin-bound)
open import StemThree.TwoPrimaryReadout using (multiply)
open import StemSeven.PrimaryAssembly using
  (S; E; module Low; low-15; vanishes; ImageSmall; first-onto; james-nonzero)
open import StemSeven.FourthStem using (two-cosets)
open import StemSeven.Projection using (Projection; SphereFibre; G)
import StemSeven.SixKernel as K
import StemSeven.JamesResidual as R
import StemSeven.JamesDescent as J
import StemSeven.JamesBound as B
import StemSeven.Parity as P
import UnstableTen

module Given (h : Projection) (s : SphereFibre h) where
  private
    module A = UnstableTen.Given h s
    module G = GroupStr (snd G)
    q : fst (Low.group 15) → fst G
    q x = fst E (fst x)

    abstract
      odd : (x : fst S) → pos 15 ℤ[ S ]· (pos 16 ℤ[ S ]· x) ≡ GroupStr.1g (snd S)
      odd x = sym (multiply S x 15 16) ∙ multiply S x 8 30
        ∙ cong (pos 8 ℤ[ S ]·_) (A.period x) ∙ rUnitℤ· S (pos 8)

      stable : ImageSmall
      stable = image-via (fst E) q
        (λ x → T.∣ (pos 16 ℤ[ S ]· x , odd x) ,
          IsGroupHom.pres· (snd E) x (pos 15 ℤ[ S ]· x)
            ∙ cong (fst E x G.·_) (vanishes x) ∙ G.·IdR _ ∣₁)
        (source-bound q (group-equiv-bound low-15 (fin-bound 15)))

      four : ImageBound 15 (fst K.four)
      four n f = T.map (λ { (l , p) → l , λ i j r →
        isInjective→isMono P.double (P.On.mono h s) (p i j r) }) (stable n f)

  abstract
    double : ImageBound 30 (fst J.double)
    double = R.from-four (two-cosets james-nonzero)
      (precompose-surjection (fst R.triple) (fst K.first) first-onto four)

    single : ImageBound 60 (fst B.Six.suspension)
    single = J.ToSix.image B.Six.suspension double
