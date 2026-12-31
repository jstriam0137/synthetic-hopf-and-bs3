{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality #-}
module EighteenNinthCubic where

-- Modulo three, π₂₇(S⁹) is spanned by the fourfold suspension
-- from S⁵ and one chosen lift from the cubic comparison fibre.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Equiv using (invEq; secEq)
open import Cubical.Data.Nat.Base using (ℕ)
open import Cubical.Homotopy.Group.Base using (π'-comm)
open import Cubical.Algebra.Group.Base using (Group₀)
open import Cubical.Algebra.Group.MorphismProperties using (GroupEquiv→GroupHom)
open import Cubical.Algebra.Group.Morphisms using (GroupHom; isSurjective)
open import StemSeven.TorsionTransfer using (Comm)
open import Cubical.Foundations.Pointed using (_∘∙_; ∘∙-assoc)
open import Cubical.Data.Int.Base using (pos)
open import Cubical.HITs.Sn.Base using (S₊∙)
import Cubical.HITs.SetTruncation as ST
import Cubical.HITs.PropositionalTruncation as T
open import Cubical.Homotopy.Group.Base using (π'; π'Gr; π'∘∙Hom; 1π')
open import Cubical.Algebra.Group.Morphisms using (IsGroupHom; isInKer; isInjective)
open import Cubical.Algebra.Group.ZAction using (_ℤ[_]·_; homPresℤ·; rUnitℤ·)
open import StableStems.Third using (third-stem; third-stem-at-one)
open import StableStems.SeventhRange using () renaming (projection to σ)
open import MarkedSeventh using (seventh-stem; seventh-stem-at-one)
open import LowProducts using (module StableRight; ν)
open import StableStems.Range using (module Stem)
open import StableStems.ClassicalLow using (first)
open import StableSecond using (second-stem)
open import StemSeven.Cyclic120 using (module Chart)
open import BS3OctonionicProjection using (projection)
open import OctonionicSplitting using (splitting; formula)
open import EightLetterComparison using (James; Agreement)
open import EighteenNinthEntrance as Entry using (Y; E)
import OctonionicSignedColumn as Column
import SuspendedProductBottom
import EighteenNinthLift
import ScalarDivision
open import Cubical.Algebra.Group.Base using (GroupStr)
open import Cubical.Relation.Nullary using (¬_)
import EighteenSeventhDouble
import EighteenNinthImage
import TenthComplete
import FifteenNinth
import SeventeenUnstableOdd
open import SuspensionComposition using (iterate; module Post)
import NineKernel
import CyclicComposition
import MarkedNullHopf
open ST using (∣_∣₂)
open IsGroupHom

private
  module A = Column.At 23
  module B = Column.At 24
  module S = SuspendedProductBottom.At 6 20 23 projection
  module Product = CyclicComposition.At 3 17 (S₊∙ 15) 238 22
    (seventh-stem 6) (third-stem 17) (σ 6) (ν 17)
    (seventh-stem-at-one 6) (third-stem-at-one 17)

  abstract
    null : ∣ σ 6 ∘∙ ν 17 ∣₂ ≡ 1π' 25
    null = sym (Post.natural 21 18 11 (σ 3) 3 ∣ ν 14 ∣₂)
      ∙ cong (fst (iterate 21 11 3)) MarkedNullHopf.full ∙ pres1 (snd (iterate 21 11 3))

    onto : (s k : ℕ) → isSurjective (GroupEquiv→GroupHom (Stem.step s k))
    onto s k z = let e = fst (Stem.step s k) in T.∣ invEq e z , secEq e z ∣₁

    bottom : Entry.Bottom
    bottom = S.Given.all (splitting 20) (formula 20) (Product.vanishes null) (onto 3 16)

module Div = ScalarDivision.At Y (π'-comm 25 {A = S₊∙ 9}) 3
private module Op = GroupStr (snd Y)
First = (x : fst EighteenNinthLift.D₈) → Div.Has (fst E x)
Spans : fst Y → Type₀
Spans u = (x : fst Y) → T.∥ Σ[ n ∈ ℕ ] Div.Has (x Op.· Op.inv (pos n ℤ[ Y ]· u)) ∥₁

module At (h : James) (a : Agreement h) where
  private
    module J = Entry.At (Chart.period 1 _ (first 19)) (Chart.period 1 _ (second-stem 18))
      (TenthComplete.stable 3) (TenthComplete.stable 5) A.P.attaching A.P.killed
      (A.Via.kernel (onto 10 2)) bottom h a
    t = FifteenNinth.correction h a
    module L = EighteenNinthLift.At h a
    module M = L.Given (third-stem 17) (onto 3 16) SeventeenUnstableOdd.Three.seven
      A.mono t (J.Top.covers t) (J.doubles t) (J.into-seven t)
  open L public using (D; project; boundary)
  open M public using (Mark; marked; triples; lifts)

  abstract
    generate : First → (u : fst Y) → ¬ Div.Has u → Spans u
    generate first = M.Quotient.span first

  module To {U : Group₀} (c : Comm U) (r : GroupHom Y U) where
    module X = M.To c r
    module Seven = EighteenSeventhDouble.To c r
    open X public using (module P; f; All)
    open Seven public using (Bottom)

    abstract
      from-eight : Bottom → X.First
      from-eight low y = P.drop 2 2 1 refl _ (T.rec T.squash₁ (λ { (v , t) →
        subst P.Has (cong (fst r) t ∙ homPresℤ· r (fst E y) (pos 2)) (Seven.divide low v) })
        (B.Via.image (onto 11 1) y))

      detect : Bottom → (x : fst D) → Mark x → P.Has (fst f x) → All
      detect low = X.detect (from-eight low)

  module Stable = To (π'-comm 27 {A = S₊∙ 11}) EighteenNinthImage.E²
