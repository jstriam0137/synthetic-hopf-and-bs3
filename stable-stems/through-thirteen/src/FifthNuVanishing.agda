{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module FifthNuVanishing where

-- The exceptional James boundary contains an element whose quaternionic
-- Hopf coefficient is odd. Together with the doubles, this removes the
-- entire binary image of E(z ∘ ν₁₄) for z : π₁₄(S⁴).
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed using (_∘∙_; _→∙_)
open import Cubical.Foundations.Equiv using (invEq; secEq)
open import Cubical.Data.Int.Base using (ℤ; pos)

open import Cubical.HITs.Sn.Base using (S₊∙)
import Cubical.HITs.PropositionalTruncation as T
open import Cubical.HITs.SetTruncation as ST using (∣_∣₂)
open import Cubical.Homotopy.Group.Base using (π'; π'Gr; π'-comm; 1π')
open import Cubical.Homotopy.Group.SuspensionMap using (suspMap; suspMapπ'Hom)
open import Cubical.Algebra.Group.Base using (GroupStr; Group₀)
open import Cubical.Algebra.Group.Morphisms using (IsGroupHom; isInKer; GroupHom)
open import Cubical.Algebra.Group.MorphismProperties using (compGroupHom)
open import Cubical.Algebra.Group.ZAction using (_ℤ[_]·_; homPresℤ·; rUnitℤ·)
open import ThreeByThree using (Period)
open import StemSeven.TorsionTransfer using (module Torsion)
open import QuaternionicImage using (B; D; G; F; E₃; desuspend) renaming (E₄ to up)
open import UnstableClient using (fourteen-seven)
open import ThirteenFive using (A)
open import HopfLiftDesuspension using (suspend-composite-at)
open import LowProducts using (ν)
import StemSeven.EtaPre as P
import OddFourthReduction
import OctonionicSquare
import FourthHopfOdd
import FifthDoubleImage
import RimSeventeen as R
open IsGroupHom

E₄ = suspMapπ'Hom {A = S₊∙ 4} 16

-- Every homomorphism out of π₁₅(S⁵) vanishing on double
-- suspensions from S³ already vanishes on suspensions from S⁴.
module Image (Y : Group₀) (f : GroupHom F Y)
  (tail : (d : fst D) → isInKer (compGroupHom up f) (fst E₃ d)) where
  module O = OddFourthReduction.Coordinates
  open O using (top; bottom; e; module C; module V)
  module X = GroupStr (snd Y)
  g = compGroupHom up f
  h = compGroupHom O.A.post g

  abstract
    two : (b : fst B) → Period 2 Y (fst h b)
    two b = sym (homPresℤ· h b (pos 2)) ∙ T.rec (X.is-set _ _)
      (λ { (d , t) → cong (fst f) (sym t) ∙ tail d }) (desuspend b)

    projects : (z : fst G) → fst g z ≡ fst h (fst top z)
    projects z = cong (fst g) (sym (secEq e z) ∙ O.A.formula (fst top z) (fst bottom z))
      ∙ pres· (snd g) (fst O.A.post (fst top z)) (fst E₃ (fst bottom z))
      ∙ cong (fst h (fst top z) X.·_) (tail (fst bottom z)) ∙ X.·IdR (fst h (fst top z))

  module Test = OctonionicSquare.OddImage (π'-comm 12 {A = S₊∙ 7}) C.generator h (two C.generator)

  abstract
    generator : isInKer h C.generator
    generator = T.rec (X.is-set _ _) (λ { (a , killed , odd) →
      sym (Test.read (fst top a) (fst (invEq (fst fourteen-seven) (fst top a)))
        (C.generates (fst top a)) odd)
        ∙ sym (projects a) ∙ cong (fst f) killed ∙ pres1 (snd f) }) FourthHopfOdd.exists

    all : (b : fst B) → isInKer h b
    all b = cong (fst h) (sym (C.generates b)) ∙ homPresℤ· h C.generator n
      ∙ cong (n ℤ[ Y ]·_) generator ∙ rUnitℤ· Y n
      where
      n : ℤ
      n = pos (fst (invEq (fst fourteen-seven) b))

  abstract
    vanishes : (z : fst G) → isInKer g z
    vanishes z = projects z ∙ all (fst top z)

module By (β : S₊∙ 16 →∙ S₊∙ 13) where
  pre = P.With.At.by β (S₊∙ 4)
  next = P.With.At.by (suspMap 15 β) (S₊∙ 5)
  f = compGroupHom next (Torsion.scale A (π'-comm 16 {A = S₊∙ 5}) 3)
  g = compGroupHom up f

  abstract
    align : (z : fst G) → fst E₄ (fst pre z) ≡ fst next (fst up z)
    align = ST.elim (λ _ → ST.isSetPathImplicit) λ u →
      cong ∣_∣₂ (suspend-composite-at 13 16 u (suspMap 15 β))

    commute : (d : fst D) → fst pre (fst E₃ d) ≡ fst R.E₃ (ST.map (_∘∙ β) d)
    commute = ST.elim (λ _ → ST.isSetPathImplicit) λ u →
      cong ∣_∣₂ (sym (suspend-composite-at 12 15 u β))

    tail : (d : fst D) → isInKer g (fst E₃ d)
    tail d = cong (pos 3 ℤ[ A ]·_) (sym (align (fst E₃ d)) ∙ cong (fst E₄) (commute d))
      ∙ FifthDoubleImage.third (ST.map (_∘∙ β) d)

  abstract
    zero : (z : π' 14 (S₊∙ 4)) → Period 3 A (fst E₄ (fst pre z))
    zero z = cong (pos 3 ℤ[ A ]·_) (align z) ∙ Image.vanishes A f tail z

open By (ν 8) public using (pre; zero)
