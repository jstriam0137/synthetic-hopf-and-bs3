{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality #-}
module SeventeenEightKernel where

-- The involution E(σ′μ η) accounts for the binary part of the
-- boundary from π₂₇(S¹⁷). The octonionic coordinate of a class
-- killed by suspension is therefore annihilated by 3.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Equiv using (retEq)
open import Cubical.Data.Int.Base using (pos)
open import Cubical.HITs.Sn.Base using (S₊∙)
import Cubical.HITs.SetTruncation as S
import Cubical.HITs.PropositionalTruncation as T
open import Cubical.Relation.Nullary using (¬_)
open import Cubical.Homotopy.Group.Base using (π'Gr; π'∘∙Hom; 1π'; π'-comm)
open import Cubical.Algebra.Group.Base using (GroupStr)
open import Cubical.Algebra.Group.Morphisms
open import Cubical.Algebra.Group.MorphismProperties
open import Cubical.Algebra.Group.ZAction using (_ℤ[_]·_)
open import BS3OctonionicProjection using (projection)
open import ThreeByThree using (send; Period)
open import StemSeven.TorsionTransfer using (inverse)
open import StemSeven.Cyclic120 using (module Chart)
open import EightLetterComparison using (James; Agreement; extension)
open import MuProduct using (Eleven; μη²; μη²-twice)
open import SeventeenEighthPassage using (A₇; A₈; E₇; E₈; module On)
open import SeventeenSevenAxis using (H₇; v; period; killed; read; upper)
import OctonionicSplitting as Oct
import TenthComplete as Ten
import ElevenOrderEight
import BinaryBoundaryTest
open IsGroupHom

U = π'Gr 24 (S₊∙ 15)
e = Oct.splitting 23
back = GroupEquiv→GroupHom (invGroupEquiv e)
r : GroupHom A₈ A₇
r = compGroupHom back (snd , makeIsGroupHom (λ _ _ → refl))
H₈ : GroupHom A₈ U
H₈ = compGroupHom back (fst , makeIsGroupHom (λ _ _ → refl))
w : fst A₈
w = fst E₇ v

private
  module A = GroupStr (snd A₈)
  module B = GroupStr (snd Eleven)

abstract
  inclusion : (x : fst A₇) → fst (fst e) (1π' 25 , x) ≡ fst E₇ x
  inclusion x = Oct.formula 23 (1π' 25) x
    ∙ cong (A._· fst E₇ x) (pres1 (snd (π'∘∙Hom 24 projection))) ∙ A.·IdL _

abstract
  pair : (x : fst A₇) → fst back (fst E₇ x) ≡ (1π' 25 , x)
  pair x = cong (fst back) (sym (inclusion x)) ∙ retEq (fst e) _

  ret : (x : fst A₇) → fst r (fst E₇ x) ≡ x
  ret x = cong snd (pair x)

  off : (x : fst A₇) → isInKer H₈ (fst E₇ x)
  off x = cong fst (pair x)

module At (h : James) (p : Agreement h) where
  module J = On h p
  module K = BinaryBoundaryTest.At J.i J.Half.divide
  private
    module V = K.Read (π'-comm 22 {A = S₊∙ 13}) (compGroupHom r H₇) 63 3 upper using (kernel)
    abstract
      live : ¬ isInKer J.i w
      live t = ElevenOrderEight.nonzero
        (sym (snd (inverse 2 63 1 31 refl) Eleven μη² μη²-twice) ∙ B.·IdR _
          ∙ cong (pos 63 ℤ[ Eleven ]·_) (sym (cong (fst H₇) (ret v) ∙ read))
          ∙ V.kernel w t)

  module Axis = K.Cyclic (Ten.stable 5) J.d w (send {n = 2} E₇ v period) (J.previous w killed) live

  module Detect (f : GroupHom A₈ U) (t : isInKer f w) where
    private module L = Axis.View (π'-comm 23 {A = S₊∙ 15}) f (Chart.period 5 U (Ten.stable 3)) t
    abstract
      triple : (x : fst A₈) → isInKer E₈ x → Period 3 U (fst f x)
      triple x q = L.triple x (J.previous x q)

abstract
  even-for : (f : GroupHom A₈ U) → isInKer f w → (x : fst A₈) → isInKer E₈ x → Period 3 U (fst f x)
  even-for f t x q = T.rec (S.squash₂ _ _) (λ { (h , p) → At.Detect.triple h p f t x q }) extension

  even : (x : fst A₈) → isInKer E₈ x → Period 3 U (fst H₈ x)
  even = even-for H₈ (off v)
