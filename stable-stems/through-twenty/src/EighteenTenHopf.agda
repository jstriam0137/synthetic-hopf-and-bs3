{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module EighteenTenHopf where

-- The short axis outside E₉ has Hopf invariant exactly ν³.
-- Postcomposing the original bracket with the James map kills
-- its first entry. The adjoint therefore lies on the ν² image
-- of π₂₂(S¹⁹), which has only one nonzero class.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Isomorphism using (Iso)
open import Cubical.Relation.Nullary using (¬_)
open import Cubical.HITs.Sn using (S₊∙)
open import Cubical.HITs.Susp using (toSuspPointed)
import Cubical.HITs.PropositionalTruncation as T
import Cubical.HITs.SetTruncation as ST
open import Cubical.Homotopy.Loopspace using (Ω)
open import Cubical.Homotopy.Group.Base using (π'Gr; π'∘∙Hom; 1π')
open import Cubical.Algebra.Group.Base using (GroupStr)
open import Cubical.Algebra.Group.Morphisms
open import StableStems.Third using (third-stem; third-stem-at-one)
open import LowProducts using (η; ν)
open import DyadicScale using (doubles)
open import SuspendedClasses using (normalize)
open import EighteenNineBound using (B; D; X; E₉; module On)
open import EighteenTenLine using (up; two)
open import EighteenTenObstruction using (module Br; module Start; f; G; H; original; transfer)
open import EighteenTenProducts using (g)
open import EighteenNuCubeTest using (k; cube)
open import EighteenTenOutside using (selected; value)
open import EighteenTenCorrection using (shift)
open import EighteenTenBit using (generator; correction; separate)
open import MuProduct using (ν³)
import EighteenNuCubeTest as Cube
import NineLetterFibre as N
import HigherStems.Toda as Toda
import HigherStems.TodaNaturality as Natural
import BinaryMooreHopf
import TodaNullFirst
import CyclicInvolutionImage
open IsGroupHom
open ST using (∣_∣₂)

private
  module A = GroupStr (snd B)
  module Z = GroupStr (snd D)
  test = Cube.D.test
  module Image = CyclicInvolutionImage.Along 23 T.∣ third-stem 14 ∣₁ test
    (λ x → doubles D 1 (fst test x) ∙ two _)
  i = toSuspPointed (S₊∙ 9)
  zero = const∙ (S₊∙ 11) (S₊∙ 19)
  module U = TodaNullFirst.At zero G H
  module S = N.L.Source
  module R = N.L.Target

module At (h : N.James) (a : N.Agreement h) where
  read = N.L.H h 26
  private
    module J = On h a
    module Post = Natural.Post h f g k
    module Q = BinaryMooreHopf.Transfer.On (S₊∙ 18) (h ∘∙ f) g k zero
    p = π'∘∙Hom 26 h
    abstract
      vanishes : fst (R.up 9) ∣ h ∘∙ f ∣₂ ≡ 1π' 11
      vanishes = cong (fst (R.up 9)) (cong ∣_∣₂ (sym (∘∙-assoc h i (η 6))
        ∙ cong (_∘∙ η 6) (fst a) ∙ constantPointed≡ _ refl)) ∙ pres1 (snd (R.up 9))

      factors : (t : fst (π'Gr 26 (Ω (S₊∙ 10)))) → Start.Member t →
        isInIm test (fst read (A.inv (fst (S.up 26) t)))
      factors t m = U.factors refl _
        (subst U.A.Member (sym (presinv (snd read) (fst (S.up 26) t)
          ∙ cong Z.inv (cong (fst (R.up 26)) (cong (fst p) (Iso.ret (fst (S.adj 26)) t)))))
          (subst2 (λ u v → Toda.Bracket.Member zero u v (Z.inv (fst (R.up 26) (fst p t))))
            (normalize 19 g) (normalize 25 k) (Q.send vanishes _ (Post.member t m))))

      plus : (x : fst B) (v : fst X) → fst read (x A.· fst E₉ v) ≡ fst read x
      plus x v = pres· (snd read) _ _ ∙ cong (fst read x Z.·_) (J.Top.annihilate v) ∙ Z.·IdR _

      same : (x : fst B) → Br.Member x → fst read x ≡ fst read generator
      same x m = sym (plus x (fst (shift x))) ∙ cong (fst read) (sym (value x m))
        ∙ sym (plus selected (fst correction)) ∙ cong (fst read) (snd correction)

  abstract
    invariant : fst read generator ≡ fst up ν³
    invariant = T.rec (Z.is-set _ _) (λ { (t , m) → T.rec (Z.is-set _ _) (λ { (u , l) →
      let eq = l ∙ same _ (transfer t m)
      in sym eq ∙ Image.generator (third-stem 14) u (λ z → separate
        (J.Exact.exact generator (sym eq ∙ z)))
        ∙ cong (fst test) (third-stem-at-one 14) ∙ cube }) (factors t m) }) original
