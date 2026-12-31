{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module EpsilonSigma where

-- Right composition by σ₁₁ kills π₁₁(S⁵) by ν₅²σ₁₁ = 0.
-- The first James invariant detects the two-torsion on S³
-- in degree 18. The Hopf fibration then gives the same
-- vanishing on S², and suspension gives bσ₁₂ = 0.

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Equiv using (invEq; secEq)
open import Cubical.HITs.Sn.Base using (S₊∙)
import Cubical.HITs.SetTruncation as S
open import Cubical.Algebra.Group.Morphisms using (IsGroupHom; isInKer)
open import SuspensionComposition using (iterate; module Post)

private module NuSquareSigma where
  -- In the tenth stem the stabilization kernel on S⁷ is generated
  -- by 3δν. Under ν₅E the class δν becomes (ν₅Eδ)ν. The factor
  -- ν₅Eδ has even double suspension, so its right ν-product has
  -- odd order. This kills the whole kernel under ν₅E.
  open import Cubical.Foundations.Pointed using (_∘∙_; ∘∙-assoc)
  open import Cubical.Data.Int.Base using (pos)
  import Cubical.HITs.PropositionalTruncation as T
  open import Cubical.Homotopy.Group.Base using (π'∘∙Hom; π'-comm; 1π')
  open import Cubical.Algebra.Group.Base using (GroupStr)
  open import Cubical.Algebra.Group.MorphismProperties using (compGroupHom)
  open import Cubical.Algebra.Group.Properties using (module GroupTheory)
  open import Cubical.Algebra.Group.ZAction using (_ℤ[_]·_; homPresℤ·; rUnitℤ·)
  open import StemSeven.TorsionTransfer using (module Torsion; inverse)
  open import StemThree.TwoPrimaryReadout using (multiply)
  open import StemSeven.Projection using (D₇)
  open import Cubical.Homotopy.Group.SuspensionMap using (suspMap)
  open import BS3OctonionicProjection using (projection; spherical)
  open import StableStems.SeventhRange using (projection-stabilizes) renaming (projection to σ)
  open import StableStems.Range using (module Stem)
  open import LowProducts using (ν)
  open import HopfLiftDesuspension using (suspend-composite-at)
  open import OctonionicSquare using (δ; module Tenth)
  open import ThreeByThree using (send; Period)
  open import TenthSuspensions using (A)
  open import TenthDescent using (to-seven; onto-seven)
  open import JamesOddLower using (triple-kernel)
  open import OddTenth using (stable)
  open import ThirteenFive using () renaming (A to G)
  open import ThirteenRightNu using (pre)
  open import ThirteenBottomComplete using (eighteen)
  import TenthOddCriterion
  import StemSeven.NormalForm
  import TenthCyclic
  import NullHopf
  import MarkedNullHopf
  open S using (∣_∣₂)
  open IsGroupHom

  post = compGroupHom (iterate 16 6 1) (π'∘∙Hom 17 (ν 0))

  private
    module Carry = StemSeven.NormalForm.On projection spherical using (read-carry)
    module U = GroupStr (snd (A 5))
    module V = GroupStr (snd (A 7))
    module W = GroupStr (snd G)
    triple = Torsion.scale (A 5) (π'-comm 13 {A = S₊∙ 5}) 3
    x = ∣ ν 2 ∘∙ σ 1 ∣₂
    z = fst (π'∘∙Hom 14 (ν 0)) (fst (iterate 13 6 1) δ)
    a = Tenth.X.bottom
    g = pos 3 ℤ[ A 7 ]· a

    abstract
      carry : fst (iterate 13 6 3) δ ≡ pos 2 ℤ[ Stem.G 7 1 ]· ∣ σ 1 ∣₂
      carry = cong (fst (iterate 15 8 1)) Carry.read-carry
        ∙ homPresℤ· (iterate 15 8 1) ∣ σ 0 ∣₂ (pos 2)
        ∙ cong (pos 2 ℤ[ Stem.G 7 1 ]·_) (projection-stabilizes 1)

      even : fst to-seven z ≡ pos 2 ℤ[ A 7 ]· x
      even = Post.natural 14 7 4 (ν 0) 2 (fst (iterate 13 6 1) δ)
        ∙ cong (fst (π'∘∙Hom 16 (ν 2))) carry ∙ homPresℤ· (π'∘∙Hom 16 (ν 2)) ∣ σ 1 ∣₂ (pos 2)

      compare : (y : fst (A 5)) → fst to-seven z ≡ fst to-seven y → fst triple z ≡ fst triple y
      compare y p = GroupTheory.·CancelR (A 5) (U.inv (fst triple y))
        (cong (fst triple z U.·_) (sym (presinv (snd triple) y))
          ∙ sym (pres· (snd triple) z (U.inv y))
          ∙ triple-kernel _ (pres· (snd to-seven) z (U.inv y)
            ∙ cong₂ V._·_ p (presinv (snd to-seven) y) ∙ V.·InvR _)
          ∙ sym (U.·InvR _))

      triple-lift : (w : fst (A 5)) → fst to-seven w ≡ x → fst triple z ≡ pos 6 ℤ[ A 5 ]· w
      triple-lift w p = compare (pos 2 ℤ[ A 5 ]· w) (even ∙ cong (pos 2 ℤ[ A 7 ]·_) (sym p)
        ∙ sym (homPresℤ· to-seven w (pos 2))) ∙ sym (multiply (A 5) w 3 2)

      slide : fst post a ≡ fst pre z
      slide = on-map δ
        where
        on-map : (d : fst D₇) → fst post (S.map (_∘∙ ν 9) d) ≡
          fst pre (fst (π'∘∙Hom 14 (ν 0)) (fst (iterate 13 6 1) d))
        on-map = S.elim (λ _ → S.isSetPathImplicit) λ f →
          cong (fst (π'∘∙Hom 17 (ν 0))) (cong ∣_∣₂ (suspend-composite-at 13 16 f (ν 9)))
            ∙ cong ∣_∣₂ (sym (∘∙-assoc (ν 0) (suspMap 13 f) (ν 10)))

      three : Period 3 G (fst post g)
      three = T.rec (W.is-set _ _) (λ { (w , p) → cong (pos 3 ℤ[ G ]·_)
        (homPresℤ· post a (pos 3) ∙ cong (pos 3 ℤ[ G ]·_) slide
          ∙ sym (homPresℤ· pre z (pos 3)) ∙ cong (fst pre) (triple-lift w p)
          ∙ homPresℤ· pre w (pos 6)) ∙ sym (multiply G (fst pre w) 3 6) ∙ eighteen w })
        (onto-seven x)

      eight : Period 8 (A 7) g
      eight = sym (multiply (A 7) a 8 3) ∙ TenthOddCriterion.period a

      zero : isInKer post g
      zero = sym (snd (inverse 8 3 3 1 refl) G (fst post g) (send {n = 8} post g eight))
        ∙ cong (pos 3 ℤ[ G ]·_) three ∙ rUnitℤ· G (pos 3)

      stable-zero : isInKer stable x
      stable-zero = Post.natural 16 9 6 (ν 2) 5 ∣ σ 1 ∣₂ ∙ NullHopf.other-order MarkedNullHopf.full

  abstract
    kills-kernel : (v : fst (A 7)) → isInKer stable v → isInKer post v
    kills-kernel v t = let e = fst TenthCyclic.Seven.kernel
                           n = pos (fst (invEq e (v , t)))
      in cong (fst post) (sym (cong fst (secEq e (v , t))))
         ∙ homPresℤ· post g n ∙ cong (n ℤ[ G ]·_) zero ∙ rUnitℤ· G n

    product : ∣ (ν 0 ∘∙ ν 3) ∘∙ σ 2 ∣₂ ≡ 1π' 18
    product = cong ∣_∣₂ (∘∙-assoc (ν 0) (ν 3) (σ 2))
      ∙ cong (fst (π'∘∙Hom 17 (ν 0))) (sym (Post.natural 16 9 6 (ν 2) 1 ∣ σ 1 ∣₂))
      ∙ kills-kernel x stable-zero

open import Cubical.Foundations.Pointed using (_∘∙_)
open import Cubical.Data.Fin.Base using (fone)
open import Cubical.Relation.Nullary using (¬_)
import Cubical.Data.Empty as Empty
open import Cubical.Homotopy.Group.Base using (π'; π'∘∙Hom; 1π')
open import Cubical.Homotopy.HopfInvariant.HopfMap using (HopfMap)
open import StableStems.SeventhRange using () renaming (projection to σ)
open import StemSeven.Cyclic120 using (module Chart)
open import LowProducts using (ν; ν·ν; module StableRight)
open import HopfLiftDesuspension using (lift-over-sphere; suspend-composite-at)
open import UnstableClient using (eleven-five)
open import LowClassification using (eleven-three; eleven-two)
open import ThreeByThree using (send)
open import NineGeometricKernel using (b; B; E)
open import ThirdJamesMark using (module L)
open import ReflectingJamesReadout using (james)
import MarkedSixth
import StemSeven.EtaPre as Pre
import FifteenJamesKernel

open S using (∣_∣₂)
open IsGroupHom

right = StableRight.precompose 7 2 (σ 2)
next = StableRight.precompose 7 3 (σ 3) (S₊∙ 3)

private
  v = ∣ ν 0 ∘∙ ν 3 ∣₂
  up = iterate 10 4 3
  five = right (S₊∙ 5)
  three = right (S₊∙ 3)
  two = right (S₊∙ 2)
  E′ = iterate 17 1 1

  abstract
    active : ¬ (v ≡ 1π' 11)
    active p = MarkedSixth.nonzero (sym (ν·ν 0)
      ∙ sym (Post.natural 10 7 4 (ν 0) 3 ∣ ν 3 ∣₂)
      ∙ cong (fst up) p ∙ pres1 (snd up))

    mark : fst (fst eleven-five) fone ≡ v
    mark = choose (invEq (fst eleven-five) v) (secEq (fst eleven-five) v)
      where
      choose : (i : _) → fst (fst eleven-five) i ≡ v → fst (fst eleven-five) fone ≡ v
      choose (0 , _) p = Empty.rec (active (sym p ∙ pres1 (snd eleven-five)))
      choose (1 , _) p = p
      choose (2 , ())

    at-five : (z : π' 11 (S₊∙ 5)) → isInKer five z
    at-five z = cong (fst five) (sym (secEq (fst eleven-five) z)) ∙ cases (invEq (fst eleven-five) z)
      where
      cases : (i : _) → isInKer five (fst (fst eleven-five) i)
      cases (0 , _) = cong (fst five) (pres1 (snd eleven-five)) ∙ pres1 (snd five)
      cases (1 , _) = cong (fst five) mark ∙ NuSquareSigma.product
      cases (2 , ())

abstract
  at-three : (z : π' 11 (S₊∙ 3)) → isInKer three z
  at-three z = FifteenJamesKernel.cancel (fst three z)
    (L.Right.natural 16 9 (σ 1) james z ∙ at-five (fst (L.H james 9) z))
    (send {n = 2} three z (Chart.period 1 _ eleven-three z))

  at-two : (z : fst B) → isInKer two z
  at-two = S.elim (λ _ → S.isSetPathImplicit) λ u →
    let (a , p) = lift-over-sphere 8 u
        h = π'∘∙Hom 17 HopfMap
    in cong (fst two) (sym (cong ∣_∣₂ p))
      ∙ sym (Pre.With.commute (σ 1) HopfMap ∣ a ∣₂)
      ∙ cong (fst h) (at-three ∣ a ∣₂) ∙ pres1 (snd h)

  suspended : (z : fst B) → isInKer next (fst E z)
  suspended z = sym (natural z) ∙ cong (fst E′) (at-two z) ∙ pres1 (snd E′)
    where
    natural : (t : fst B) → fst E′ (fst two t) ≡ fst next (fst E t)
    natural = S.elim (λ _ → S.isSetPathImplicit) λ f →
      cong ∣_∣₂ (suspend-composite-at 10 17 f (σ 2))

  bottom : isInKer next b
  bottom = suspended (fst (fst eleven-two) fone)
