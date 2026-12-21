{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module ThirteenKernel where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Equiv using (invEq; secEq)
open import Cubical.Data.Nat using (ℕ; suc; _+_)
open import Cubical.Data.Int.Base using (pos)
open import Cubical.Data.Unit using (tt)
open import Cubical.HITs.Sn.Base using (S₊∙)
import Cubical.HITs.PropositionalTruncation as T
import Cubical.HITs.SetTruncation as S
open import Cubical.Homotopy.Group.Base using (π'; π'Gr; π'∘∙Hom; 1π')
open import Cubical.Homotopy.Group.SuspensionMap using (suspMapπ'Hom)
open import Cubical.Algebra.Group.Base using (GroupStr)
open import Cubical.Algebra.Group.ZAction using (_ℤ[_]·_; homPresℤ·; rUnitℤ·)
open import Cubical.Algebra.Group.Morphisms using (IsGroupHom; GroupHom; GroupEquiv; isInIm; isInKer; isSurjective; isInjective)
open import Cubical.Algebra.Group.MorphismProperties using (compGroupHom; compSurjective)
open import StableStems.Range using (module Stem)
open import SuspensionComposition using (iterate)
open import StemSeven.Cyclic120 using (module Chart)
open import StableStems.ClassicalLow using (first; first-at-one)
open import StableStems.Third using (third-stem; third-stem-at-one)
open import StableStems.Vanishing using (fourth-stem; fifth-stem)
open import StableSecond using (second-stem; second-stem-at-one)
open IsGroupHom
open import Cubical.Algebra.Group.Base using (Group₀)
open import Cubical.Algebra.Group.Instances.IntMod using (ℤGroup/_)
open import Cubical.Algebra.Group.Properties using (module GroupTheory)
open import Cubical.Data.Sum.Base as Sum using (_⊎_)
open import Cubical.Data.Nat using (snotz)
open import Cubical.Relation.Nullary using (¬_)
import Cubical.Data.Empty as Empty
open import LowProducts using (module StableRight)
open import StemThree.TwoPrimaryReadout using (multiply)
open import MarkedSixth using (sixth-stem)
open import ThirteenJames
open import ThirteenColumns renaming (zero to zero-low)
import FourteenParity
import FourteenHopf
import SquareOrder
import ThirteenDescent as D
import NineKernel as K
import WhiteheadReadout as W
import ZetaTail

-- If all differences between lifts are invisible to h and h(c) is
-- nonzero, no h-trivial class can map to the nonzero binary column.
module Cancel {A B C Y Z : Group₀}
    (f : GroupHom A B) (g : GroupHom B C) (h : GroupHom A Y)
    (w : GroupHom Z B) (e : GroupEquiv (ℤGroup/ 2) Z)
    (exact : (x : fst B) → isInKer g x → isInIm w x)
    (zero-h : (x : fst A) → isInKer f x → isInKer h x)
    (c : fst A) (mark : fst w (fst (fst e) (1 , tt)) ≡ fst f c)
    (live : ¬ isInKer h c) where
  private
    module A = GroupStr (snd A)
    module B = GroupStr (snd B)
    module Y = GroupStr (snd Y)
    module Two = W.TwoCases e
    abstract
      impossible : (x : fst A) → isInKer h x → fst f c ≡ fst f x → Empty.⊥
      impossible x z p = live (sym (Y.·IdR _) ∙ cong (fst h c Y.·_)
        (sym (presinv (snd h) x ∙ cong Y.inv z ∙ GroupTheory.inv1g Y))
        ∙ sym (pres· (snd h) _ _) ∙ zero-h (c A.· A.inv x)
          (pres· (snd f) _ _ ∙ cong₂ B._·_ p (presinv (snd f) x) ∙ B.·InvR _))
  abstract
    cancel : (x : fst A) → isInKer h x → isInKer g (fst f x) → isInKer f x
    cancel x z p = T.rec (B.is-set _ _) (λ { (v , t) → Sum.rec
      (λ a → sym t ∙ cong (fst w) a ∙ pres1 (snd w))
      (λ a → Empty.rec (impossible x z (sym mark ∙ cong (fst w) (sym a) ∙ t))) (Two.cases v) })
      (exact _ p)

private
  module A = Chart 23 Ten.Z (third-stem 14)
  module U = GroupStr (snd Ten.Z)
  module Z = ZetaTail.Column (compGroupHom D₁₂.attaching H₁₂) 1 (second-stem 19)

  abstract
    top-zero : (x : fst A₁₂) → isInKer E₁₂ x → isInKer H₁₂ x
    top-zero x p = T.rec (S.squash₂ _ _) (λ { (v , q) → cong (fst H₁₂) (sym q)
      ∙ Z.zero (cong (fst H₁₂) low-column ∙ Eleven.suspends c₁₁) v })
      (D₁₂.preimage (9 , refl) (8 , refl) x p)

    high-live : ¬ isInKer H₁₂ c₁₂
    high-live p = W.TwoCases.live (second-stem 17) (sym high ∙ p)

    low-live : ¬ isInKer H₁₁ c₁₁
    low-live p = snotz (A.detect 12 (sym low ∙ p))

  module First = Cancel E₁₂ E₁₃ H₁₂ D₁₃.attaching (first 22)
    (D₁₃.preimage (11 , refl) (10 , refl)) top-zero c₁₂ high-column high-live
  module Second = Cancel E₁₁ E₁₂ H₁₁ D₁₂.attaching (second-stem 19)
    (D₁₂.preimage (9 , refl) (8 , refl)) zero-low c₁₁ low-column low-live

rise = iterate 21 8 6
to-twelve = iterate 21 8 3

abstract
  onto : isSurjective (iterate 20 7 7)
  onto = D.stabilize FourteenHopf.double

  from-nine : isSurjective rise
  from-nine y = T.map (λ { (x , p) → fst E₈ x , p }) (onto y)

  -- The only possible kernel from S⁹ onwards occurs at S¹¹.
  kernel : (x : fst A₉) → isInKer rise x → isInKer to-twelve x
  kernel x p = Second.cancel u (Ten.suspends y)
    (First.cancel v (Eleven.suspends u) (FourteenParity.cancel (fst E₁₂ v) p))
    where
    y : fst A₁₀
    y = fst E₉ x
    u : fst A₁₁
    u = fst E₁₀ y
    v : fst A₁₂
    v = fst E₁₁ u

private
  module D₈ = K.James.Degree 6 19
  abstract
    binary : (v : fst (Stem.G 3 16)) →
      pos 2 ℤ[ A₁₁ ]· fst D₁₁.attaching v ≡ 1π' 24
    binary = S.elim (λ _ → S.isSetPathImplicit) λ u →
      let f = StableRight.precompose 3 16 u (S₊∙ 11)
      in sym (homPresℤ· f S.∣ W₁₁.W.w ∣₂ (pos 2))
         ∙ cong (fst f) (SquareOrder.OddSquare.On.twice 8 50 refl) ∙ pres1 (snd f)

    eleven : (x : fst A₁₁) → isInKer E₁₁ x → pos 2 ℤ[ A₁₁ ]· x ≡ 1π' 24
    eleven x p = T.rec (S.squash₂ _ _) (λ { (v , t) → cong (pos 2 ℤ[ A₁₁ ]·_) (sym t)
      ∙ binary v }) (D₁₁.preimage (7 , refl) (6 , refl) x p)

    eight : (x : fst A₈) → isInKer E₈ x → pos 2 ℤ[ A₈ ]· x ≡ 1π' 21
    eight x p = T.rec (S.squash₂ _ _) (λ { (v , t) → cong (pos 2 ℤ[ A₈ ]·_) (sym t)
      ∙ sym (homPresℤ· D₈.attaching v (pos 2))
      ∙ cong (fst D₈.attaching) (Chart.period 1 _ (sixth-stem 7) v)
      ∙ pres1 (snd D₈.attaching) }) (D₈.preimage (1 , refl) (0 , refl) x p)

abstract
  two : (x : fst A₉) → isInKer rise x → pos 2 ℤ[ A₉ ]· x ≡ 1π' 22
  two x p = D.nine-mono _ (D.ten-mono _
    (homPresℤ· (iterate 21 8 2) x (pos 2) ∙ eleven _ (kernel x p)))

  four : (x : fst A₈) → isInKer (iterate 20 7 7) x → pos 4 ℤ[ A₈ ]· x ≡ 1π' 21
  four x p = multiply A₈ x 2 2 ∙ eight _
    (homPresℤ· E₈ x (pos 2) ∙ two (fst E₈ x) p)
