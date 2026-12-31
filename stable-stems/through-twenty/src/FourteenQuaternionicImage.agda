{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module FourteenQuaternionicImage where

-- A double on the quaternionic coordinate comes from S³.
-- First desuspend the inner factor to S⁵, then apply E²ν′ = 2ν₅.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed using (_→∙_)
open import Cubical.Foundations.Equiv using (invEq; secEq)
open import Cubical.Data.Int.Base using (pos)
open import Cubical.HITs.Sn.Base using (S₊∙)
import Cubical.HITs.SetTruncation as S
import Cubical.HITs.PropositionalTruncation as T
open import Cubical.Homotopy.Group.Base using (π'; π'Gr; π'∘∙Hom; π'-comm)
open import Cubical.Algebra.Group.Base using (GroupStr)
open import Cubical.Algebra.Group.Morphisms using (IsGroupHom; isInIm; GroupHom)
open import Cubical.Algebra.Group.MorphismProperties using (compGroupHom; isSetGroupHom)
open import Cubical.Algebra.Group.ZAction using (_ℤ[_]·_; homPresℤ·)
open import ThreeByThree using (Period)
open import SuspensionComposition using (iterate; raise; module Post)
open import PrimaryFactor using (d; equation)
open import StemSeven.FourthStem using (q)
open import StemSeven.TorsionTransfer using (module Torsion)
open import StemThree.TwoPrimaryReadout using (multiply)
open import HopfKernel.Brunerie using (module Quaternionic)
open import UnstableClient using (quaternionic)
open import FourteenCircleImage using (Stable; odd) renaming (E to from-three)
import ElevenStability as Eleven
import StemSeven.EtaPre as Pre
open S using (∣_∣₂)
open IsGroupHom

G = π'Gr 17 (S₊∙ 4)
H = π'Gr 17 (S₊∙ 7)
from-four = iterate 17 3 12
from-seven = iterate 17 6 6
by-ν = compGroupHom (iterate 23 12 6) (π'∘∙Hom 29 (raise 6 3 12 q))

private
  module A = GroupStr (snd Stable)
  module B = GroupStr (snd (π'Gr 16 (S₊∙ 3)))
  twice = Torsion.scale Stable (π'-comm 28 {A = S₊∙ 16}) 2
  C = π'Gr 15 (S₊∙ 5)
  after : π' 6 (S₊∙ 3) → GroupHom C (π'Gr 16 (S₊∙ 3))
  after = S.rec isSetGroupHom λ a → compGroupHom (iterate 15 4 1) (π'∘∙Hom 16 a)
  to-five = iterate 16 2 2
  final = iterate 18 4 11

  module With (g : S₊∙ 16 →∙ S₊∙ 5) where
    pre = Pre.With.At.by (raise 15 4 2 g) (S₊∙ 5)
    abstract
      moves : (a : π' 6 (S₊∙ 3)) → fst to-five (fst (after a) ∣ g ∣₂) ≡
        fst pre (fst (iterate 5 2 2) a)
      moves = S.elim (λ _ → S.isSetPathImplicit) λ u →
        Post.natural 16 5 2 u 2 ∣ raise 15 4 1 g ∣₂

      compare : fst from-three (fst (after d) ∣ g ∣₂) ≡
        fst twice (fst by-ν (fst Eleven.stabilize ∣ g ∣₂))
      compare = cong (fst final) (moves d ∙ cong (fst pre) equation
          ∙ homPresℤ· pre (fst Quaternionic.E ∣ q ∣₂) (pos 2))
        ∙ homPresℤ· final (fst pre (fst Quaternionic.E ∣ q ∣₂)) (pos 2)
        ∙ cong (fst twice) (Post.natural 18 7 4 (raise 6 3 1 q) 11 ∣ raise 15 4 3 g ∣₂)

  abstract
    compare : (y : fst C) → fst from-three (fst (after d) y) ≡
      fst twice (fst by-ν (fst Eleven.stabilize y))
    compare = S.elim (λ _ → S.isSetPathImplicit) With.compare

abstract
  top : (z : fst Eleven.Stable) → isInIm from-three (pos 2 ℤ[ Stable ]· fst by-ν z)
  top z = T.map (λ { (v , t) → fst (after d) v , compare v
    ∙ cong (fst twice) (cong (fst by-ν) t) }) (Eleven.onto z)

  coords : (x : fst H) (y : π' 17 (S₊∙ 3)) →
    fst from-four (fst (fst (quaternionic 16)) (x , y)) ≡
      fst by-ν (fst from-seven x) A.· fst from-three y
  coords x y = pres· (snd from-four) (fst (π'∘∙Hom 17 q) x) (fst (iterate 16 2 1) y)
    ∙ cong (A._· fst from-three y) (Post.natural 17 6 3 q 12 x)

  double : (v : fst G) → isInIm from-three (pos 2 ℤ[ Stable ]· fst from-four v)
  double v = T.map (λ { (u , t) → u B.· (pos 2 ℤ[ π'Gr 16 (S₊∙ 3) ]· y) ,
    pres· (snd from-three) u (pos 2 ℤ[ π'Gr 16 (S₊∙ 3) ]· y) ∙ cong₂ A._·_ t (homPresℤ· from-three y (pos 2))
    ∙ sym (pres· (snd twice) (fst by-ν (fst from-seven x)) (fst from-three y))
    ∙ cong (fst twice) (sym (coords x y) ∙ cong (fst from-four) (secEq (fst (quaternionic 16)) v)) })
    (top (fst from-seven x))
    where x : fst H
          x = fst (invEq (fst (quaternionic 16)) v)
          y : π' 17 (S₊∙ 3)
          y = snd (invEq (fst (quaternionic 16)) v)

  exponent : (v : fst G) → Period 90 Stable (fst from-four v)
  exponent v = T.rec (S.squash₂ _ _) (λ { (x , t) → multiply Stable (fst from-four v) 45 2
    ∙ cong (pos 45 ℤ[ Stable ]·_) (sym t) ∙ odd x }) (double v)
