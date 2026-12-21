{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality #-}
module FourteenthHopfAxis where

-- The James invariant of σ′σ₁₄ is the ση coordinate on S¹³.
-- Stabilization kills the composite because σ′ stabilizes to an
-- even multiple of σ and the marked square has order two.

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Equiv using (invEq; secEq; retEq)
open import Cubical.Data.Unit using (tt)
open import Cubical.Data.Int.Base using (pos)
open import Cubical.Data.Sigma using (_×_; ≡-×)
open import Cubical.HITs.Sn.Base using (S₊∙)
import Cubical.HITs.PropositionalTruncation as T
import Cubical.HITs.SetTruncation as ST
open import Cubical.Homotopy.Group.Base using (π'; π'Gr; π'-comm; 1π')
open import Cubical.Homotopy.Group.SuspensionMap using (suspMapπ'Hom)
open import Cubical.Algebra.Group.Base using (GroupStr; Group₀)
open import Cubical.Algebra.Group.Morphisms using (IsGroupHom; isInIm; isInKer; GroupHom; GroupEquiv)
open import Cubical.Algebra.Group.MorphismProperties using (compGroupHom; GroupEquiv→GroupHom; invGroupEquiv)
open import Cubical.Algebra.Group.ZAction using (_ℤ[_]·_; homPresℤ·; rUnitℤ·)
open import FourteenthDescent using (Stable)
open import FourteenthOctonion using (A₇; from-seven)
open import SevenRestriction using (encode; u; one; letter)
open import SevenFibreHopf using (H)
open import SuspensionComposition using (iterate; module Post)
open import EighthClassification using (C₂; Klein; eighth-stem)
import JamesCupLift
private module Cup = JamesCupLift.At 4
open IsGroupHom
open ST using (∣_∣₂)

open import StableStems.Range using (module Stem)
open import StableStems.SeventhRange using () renaming (projection to σ)
open import StemSeven.Cyclic120 using (module Chart)
import StemSeven.TorsionTransfer
open import StemSeven.Projection using (D₇)
open import UnstableClient using (fourteen-seven)
open import MarkedSeventh using (seventh-stem; seventh-stem-at-one)
open import MarkedSigmaSquare using (twice-σ²; marked-product)
open import LowProducts using (η; module StableRight)
open import EighthClassification using (eighth-stem-at-second)
open import SevenLiftClass using (σ′)
open import ThreeByThree using (send; Period)
import SevenLift
import SevenColumns
import SixthFibre
import EtaSigma
import LoopHopf

axis : fst A₇
axis = ST.map (_∘∙ σ 5) σ′

private
  module X = Chart 119 D₇ fourteen-seven
  module Y = Chart 239 (Stem.G 7 7) (seventh-stem 7)
  module J = LoopHopf.Between (S₊∙ 6) (S₊∙ 12)
  up = iterate 13 6 9
  right = StableRight.precompose 7 14 (σ 14) (S₊∙ 16)
  double = StemSeven.TorsionTransfer.Torsion.scale Stable (π'-comm 28 {A = S₊∙ 16}) 2

  abstract
    natural : (x : fst D₇) → fst from-seven (ST.map (_∘∙ σ 5) x) ≡ fst right (fst up x)
    natural = ST.elim (λ _ → ST.isSetPathImplicit) λ g → Post.natural 20 13 6 g 9 ∣ σ 5 ∣₂

    generator : isInKer (compGroupHom right double) Y.generator
    generator = cong (fst double) (cong (fst right) (seventh-stem-at-one 7) ∙ marked-product) ∙ twice-σ²

    twice : (x : fst (Stem.G 7 7)) → Period 2 Stable (fst right x)
    twice x = let f = compGroupHom right double
                  n = pos (fst (invEq (fst (seventh-stem 7)) x)) in
      cong (fst f) (sym (Y.generates x)) ∙ homPresℤ· f Y.generator n
        ∙ cong (n ℤ[ Stable ]·_) generator ∙ rUnitℤ· Stable n

    commute : ∣ η 10 ∘∙ σ 5 ∣₂ ≡ fst (fst (eighth-stem 3)) ((0 , tt) , (1 , tt))
    commute = sym (Post.natural 17 10 9 (η 7) 3 ∣ σ 2 ∣₂)
      ∙ cong (fst (iterate 17 9 3)) EtaSigma.commute ∙ sym (eighth-stem-at-second 3)

abstract
  product : (a : fst D₇) → isInKer from-seven (ST.map (_∘∙ σ 5) a)
  product a = let x , e = Y.divide 119 2 refl (fst up a) (send {n = 120} up a (X.period a)) in
    natural a ∙ cong (fst right) (sym e) ∙ homPresℤ· right x (pos 2) ∙ twice x

  killed : isInKer from-seven axis
  killed = product σ′

  detected : (h : Cup.James) (p : Cup.Agreement encode u h) →
    fst (H h 19) axis ≡ fst (fst (eighth-stem 3)) ((0 , tt) , (1 , tt))
  detected h p = J.Right.natural 19 12 (σ 4) h σ′
    ∙ cong (ST.map (_∘∙ σ 5)) (SevenLift.On.lower-value h (fst p)
      (SevenColumns.On.embedding h (SixthFibre.On.pulls h p))) ∙ commute
