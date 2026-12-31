{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality #-}
module EighteenThirdBottom where

-- Double suspension of the bottom action in π₂₁(S³) is the
-- product α₁(5)E³x. The order-three product vanishes, and
-- exponent 30 on the source deals with the other primes.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Isomorphism using (Iso)
open import Cubical.Foundations.HLevels
open import Cubical.Data.Int.Base using (pos)
open import Cubical.HITs.Sn.Base using (S₊∙)
import Cubical.HITs.PropositionalTruncation as T
open import Cubical.HITs.SetTruncation as S using (∣_∣₂)
open import Cubical.Homotopy.Loopspace using (Ω)
open import Cubical.Homotopy.Group.Base using (π'; π'Gr; π'∘∙Hom; π'-comm; 1π')
open import Cubical.Algebra.Group.Morphisms using (IsGroupHom; isInKer)
open import Cubical.Algebra.Group.MorphismProperties using (compGroupHom)
open import Cubical.Algebra.Group.ZAction using (_ℤ[_]·_; homPresℤ·)
open import StemSeven.Cyclic120 using (module Chart)
open import StemSeven.DoubleThree using (double)
open import StemThree.TwoPrimaryReadout using (multiply)
open import UnstableClient using (six-three)
open import SuspensionComposition using (iterate; raise; module Post)
open import ThreeByThree using (send; Period)
open import ThirdCubicBridge using (Bridge)
open import ThirdCubicInvariant using (James)
open import ThirdCubicLifting using (module A)
open import ThirdCubicTwentieth using (bound; G)
open import ThirdSquare using (Good)
open import PrimitiveDegree using (Primitive)
open import EighteenLeftProduct using (X; post)
open import AlphaFourRise using (G₈)
import AdjoinedSphereAction
import PrimitiveSphereLift
import AlphaFourBracket
import EighteenAlphaProducts
import ModuloImage
import ScalarDivision
import BetaOne as B
open IsGroupHom

W = π'Gr 19 (S₊∙ 5)
E² = iterate 20 2 2
E³ = iterate 19 4 3
read = compGroupHom (A.up 19) E²
comm = π'-comm 21 {A = S₊∙ 5}
module D = ScalarDivision.At X comm 3
R = π'Gr 4 (Ω (S₊∙ 3))

module Bottom (c : Good) where
  open Good c
  open AlphaFourBracket.Given a using (g; indivisible)
  module M = AdjoinedSphereAction.At.On 4 1 g 19
  f = compGroupHom (π'∘∙Hom 19 g) read
  private
    module P = Post 20 5 2 a
    abstract
      replace : (y : fst G₈) → fst (π'∘∙Hom 22 (raise 5 2 2 a)) y ≡ fst post y
      replace = S.elim (λ _ → S.isSetPathImplicit) λ u → cong (S.map (_∘∙ u)) raised

  abstract
    prime : Primitive R ∣ g ∣₂
    prime = indivisible (Chart.period 11 _ six-three) three
      (λ p → B.nonzero 0 (sym raised ∙ cong (fst double) p ∙ pres1 (snd double)))

    zero : (x : fst W) → Period 3 W x → isInKer f x
    zero x p = cong (fst E²) (M.replace a (Iso.sec (fst (A.adj 4)) ∣ a ∣₂) x)
      ∙ P.natural 2 (fst M.E x) ∙ replace (fst E³ x)
      ∙ EighteenAlphaProducts.left-product (fst E³ x) (send {n = 3} E³ x p)

    divide : (x : fst W) → D.Has (fst f x)
    divide x = D.drop 10 1 3 refl _ T.∣ 1π' 23 , pres1 (snd D.P)
      ∙ sym (sym (homPresℤ· f x (pos 10)) ∙ zero _ (sym (multiply W x 3 10) ∙ bound x)) ∣₁

  module At (h : James) (s : Bridge h) where
    open Bridge s hiding (X)
    b = compGroupHom (π'∘∙Hom 4 k) (F.fib→A 4)
    r = compGroupHom (π'∘∙Hom 19 k) (compGroupHom (F.fib→A 19) read)

    private
      module With (u : S₊∙ 5 →∙ Bridge.X s) (eq : fst b ∣ u ∣₂ ≡ ∣ g ∣₂) where
        module N = PrimitiveSphereLift.At.In q k (fst , refl) (to-sphere 1) g prime u eq 16
        abstract
          initial : (x : π' 20 (Bridge.X s)) → D.Has (fst r x)
          initial = ModuloImage.At.Split.divide 3 comm N.b N.Q (to-sphere 16) N.divide r
            10 1 3 refl bound (λ z → subst D.Has (cong (fst read) (sym (N.agrees z))) (divide z))

    abstract
      initial : (x : π' 20 (Bridge.X s)) → D.Has (fst r x)
      initial x = T.rec T.squash₁ (λ { (v , t) → choose v t }) (onto ∣ g ∣₂)
        where
        choose : (v : π' 5 (Bridge.X s)) → fst b v ≡ ∣ g ∣₂ → D.Has (fst r x)
        choose = S.elim (λ _ → isProp→isSet (isPropΠ λ _ → T.squash₁)) λ u eq → With.initial u eq x
