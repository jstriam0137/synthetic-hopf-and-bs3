{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module StemSeven.RimRunFive where

-- The degree-five rim test follows from the degree-four one.
-- In fact it only needs nonvanishing of the square of η.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Data.Empty using (isProp⊥)
open import Cubical.Relation.Nullary using (¬_)
open import Cubical.HITs.Sn using (S₊∙)
import Cubical.HITs.SetTruncation as ST
import Cubical.HITs.PropositionalTruncation as T
open import Cubical.Homotopy.Group.Base
open import Cubical.Algebra.Group.Morphisms
open import Cubical.Algebra.Group.ZAction using (_ℤ[_]·_; homPresℤ·; rUnitℤ·)
open import HopfLiftDesuspension using (suspend-composite-at)
open import StemSeven.SquareTests using (η²; η₈; η₉; Four; Five)
open import StemSeven.LowerRims using (module A; module B; module C)
open import StemSeven.JamesEta using (η₇; module W₅)
open import StemSeven.JamesFibre using (Map; Chart)
open import StemSeven.RimRunSquare using (by; five-square)
import StemSeven.JamesEta as Eta
import StemSeven.RimRunQuaternion as R
import StemSeven.JamesFourth as F

Nonzero : Type₀
Nonzero = ¬ ST.∣ η² ∣₂ ≡ 1π' 9

abstract
  necessary : Four → Nonzero
  necessary nz p = nz (cong (fst B.column) p ∙ IsGroupHom.pres1 (snd B.column))

module On (q : Map) (s : Chart q) where
  module M = R.On q s
  module Test = Eta.On q
  private
    t : π' 9 (S₊∙ 5)
    t = fst F.E₄ ST.∣ q ∘∙ η₇ ∣₂
    abstract
      track : fst M.composite ST.∣ η² ∣₂ ≡ fst by t
      track = cong (fst A.E) (cong ST.∣_∣₂ (sym (∘∙-assoc q η₇ η₈)))
        ∙ cong ST.∣_∣₂ (suspend-composite-at 7 8 (q ∘∙ η₇) η₈)
  abstract
    detects : Test.CompositionTest → Nonzero → Five
    detects relation nz null = T.rec isProp⊥ (λ { (k , p) → nz (M.survives ST.∣ η² ∣₂
      (track ∙ cong (fst by) (sym p) ∙ homPresℤ· by W₅.square k
        ∙ cong (k ℤ[ π'Gr 9 (S₊∙ 5) ]·_) (sym five-square ∙ null)
        ∙ rUnitℤ· (π'Gr 9 (S₊∙ 5)) k)) }) relation

    five : Test.BoundaryTest → Four → Five
    five h a = detects (M.M.composition h) (necessary a)
