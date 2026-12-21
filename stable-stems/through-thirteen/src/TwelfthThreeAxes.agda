{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module TwelfthThreeAxes where

-- Composites through S⁶ already realize the four elements of interest.
-- The suspended Hopf composites are the corresponding James values.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Isomorphism using (Iso)
open import Cubical.Foundations.HLevels using (isPropΠ)
open import Cubical.Foundations.Pointed using (_→∙_; _∘∙_)
open import Cubical.Data.Nat using (ℕ; zero; suc; _^_)
open import Cubical.Data.Int.Base using (pos)
open import Cubical.HITs.Sn.Base using (S₊∙)
import Cubical.HITs.PropositionalTruncation as T
import Cubical.HITs.SetTruncation as S
open import Cubical.Homotopy.Group.Base using (π'; π'Gr; π'∘∙Hom; π'-comm; 1π')
open import Cubical.Homotopy.HopfInvariant.HopfMap using (HopfMap)
open import Cubical.Algebra.Group.Base using (GroupStr)
open import Cubical.Algebra.Group.Morphisms using (IsGroupHom; isInIm; isInKer; isMono; GroupHom)
open import Cubical.Algebra.Group.MorphismProperties using (compGroupHom; isSetGroupHom)
open import Cubical.Algebra.Group.ZAction using (_ℤ[_]·_; homPresℤ·; rUnitℤ·)
open import StemSeven.TorsionTransfer using (module Torsion)
open import StemThree.TwoPrimaryReadout using (multiply)
open import ThreeByThree using (send; Period)
open import TenthSuspensions using (A)
open import ThreeImage using (bottom)
open import EtaTwoFibre using (rise)
open import SevenFibreHopf using (module Adj)
open import SuspensionComposition using (iterate; raise; module Post)
open import ThirdJamesMark using (module L)
open import PrimaryFactor using (d; equation)
open import MuProduct using (module Right)
open import TwelfthBinary using (D; module Composites)
import TwelfthBinary
import SeventhDetection as Low
import ThirdJamesMark
import EtaTwoFibre
import JamesTest
import JamesOddLower
import BinaryExponent
import MuClassification as Mu
import NineJamesFour
import NineGeometricKernel
open IsGroupHom
open S using (∣_∣₂)

import TwelfthJamesImage as I
import StemSeven.RimRunJames as Pairs

-- The class d need not be represented by a specified pointed map.
private
  after : π' 6 (S₊∙ 3) → GroupHom Low.B D
  after = S.rec isSetGroupHom λ a → compGroupHom (iterate 11 2 3) (π'∘∙Hom 14 a)

axes : GroupHom Low.B D
axes = after d

module At (h : JamesTest.James) (p : JamesTest.Agreement h) where
  module J = TwelfthBinary.On h p
  private
    abstract
      formula : (a : S₊∙ 6 →∙ S₊∙ 3) (q : ∣ a ∣₂ ≡ d) (g : S₊∙ 12 →∙ S₊∙ 3) →
        fst J.H (fst axes ∣ g ∣₂) ≡ fst I.image ∣ g ∣₂
      formula a q g = cong (λ z → fst J.H (fst (after z) ∣ g ∣₂)) (sym q)
        ∙ L.Right.natural 13 4 (raise 11 2 2 g) h ∣ a ∣₂
        ∙ cong (S.map (_∘∙ raise 11 2 3 g)) (cong (fst (L.H h 4)) q
          ∙ ThirdJamesMark.On.mark h p d equation)
        ∙ sym (Post.natural 11 2 1 HopfMap 3 ∣ g ∣₂)

  abstract
    reads : (x : fst Low.B) → fst J.H (fst axes x) ≡ fst I.image x
    reads = S.elim (λ _ → S.isSetPathImplicit) λ g →
      S.elim {B = λ v → v ≡ d → fst J.H (fst axes ∣ g ∣₂) ≡ fst I.image ∣ g ∣₂}
        (λ _ → isProp→isSet (isPropΠ λ _ → S.squash₂ _ _))
        (λ a q → formula a q g) d refl

    mono : isMono axes
    mono {x} {y} q = I.mono {x} {y} (sym (reads x) ∙ cong (fst J.H) q ∙ reads y)

abstract
  mono : isMono axes
  mono {x} {y} q = T.rec (S.squash₂ _ _) (λ { (h , p) → At.mono h p {x} {y} q }) Pairs.extension

  two : (x : fst Low.B) → Period 2 D (fst axes x)
  two x = send {n = 2} axes x (T.rec (S.squash₂ _ _) (λ t → NineJamesFour.Mark.exponent Low.B NineGeometricKernel.b
    (Mu.Charts.twelve-three t , Mu.Charts.mark t) x) Mu.simultaneous)
