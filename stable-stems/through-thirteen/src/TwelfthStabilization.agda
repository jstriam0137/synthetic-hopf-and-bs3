{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module TwelfthStabilization where

-- The seven suspensions out of S⁷ are injective. The only possible
-- obstruction to surjectivity is the upper Whitehead product.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Equiv using (invEq; retEq; secEq)
open import Cubical.Data.Nat using (ℕ; _^_)
open import Cubical.Data.Fin.Base using (Fin)
open import Cubical.Data.Int.Base using (pos)
import Cubical.Data.Empty as Empty
open import Cubical.HITs.Sn.Base using (S₊∙)
import Cubical.HITs.SetTruncation as S
import Cubical.HITs.PropositionalTruncation as T
open import Cubical.Homotopy.Group.Base using (π'-comm; 1π')
open import Cubical.Algebra.Group.Base using (GroupStr)
open import Cubical.Algebra.Group.Morphisms using
  (IsGroupHom; isInIm; isInKer; isInjective; isSurjective; GroupEquiv; bijIso)
open import Cubical.Algebra.Group.MorphismProperties using
  (BijectionIsoToGroupEquiv; compGroupHom)
open import Cubical.Algebra.Group.Properties using (module GroupTheory)
open import Cubical.Algebra.Group.ZAction using (_ℤ[_]·_; homPresℤ·; rUnitℤ·)
open import StemSeven.TorsionTransfer using (module Torsion)
open import StemSeven.Cyclic120 using (module Chart)
open import StemThree.TwoPrimaryReadout using (multiply)
open import StableStems.ClassicalLow using (first)
open import StableStems.Range using (module Stem)
open import StableSecond using (second-stem)
open import SuspensionComposition using (iterate)
open import ThreeByThree using (send; Period)
open import TwelfthAtSeven using (image)
import BinaryExponent
import Cubical.Algebra.Group.Instances.IntMod
import SquareOrder
import TwelfthLower
import TwelfthUpper
import TwelfthTen
open TwelfthLower.Middle using (A₇; double)
open TwelfthUpper.Diagram
open TwelfthUpper.Obstructions
open TwelfthTen.Columns using (eleven-mono)
open import Cubical.Relation.Nullary using (¬_)
Nonzero = ¬ (W₁₂η ≡ 1π' 24)
open IsGroupHom

rise = iterate 18 6 7
private
  module A = GroupStr (snd A₁₁)
  module B = GroupStr (snd A₁₃)
  module J = GroupStr (snd Ten.Z)
  module C = Chart 1 (Stem.G 1 20) (first 20)
  high = iterate 22 10 3
  step = iterate 22 10 2
  twice = Torsion.scale A₁₃ (π'-comm 23 {A = S₊∙ 13}) 2
  scale = Torsion.scale A₁₁ (π'-comm 21 {A = S₊∙ 11})

  abstract
    square : Period 2 A₁₃ W₁₃
    square = SquareOrder.OddSquare.On.twice 10 72 refl

    last : (x : fst A₁₃) → isInKer E₁₃ x → Period 2 A₁₃ x
    last x p = T.rec (S.squash₂ _ _) (λ { (z , t) → cong (fst twice) (sym t)
      ∙ homPresℤ· twice W₁₃ z ∙ cong (z ℤ[ A₁₃ ]·_) square ∙ rUnitℤ· A₁₃ z })
      (Thirteen.kernel→multiple x p)

    penultimate : (x : fst A₁₂) → isInKer E₁₂ x → Period 2 A₁₂ x
    penultimate x p = T.rec (S.squash₂ _ _) (λ { (v , t) → cong (pos 2 ℤ[ A₁₂ ]·_) (sym t)
      ∙ send {n = 2} Twelve.Current.attaching v (C.period v) })
      (Twelve.Current.preimage (10 , refl) (9 , refl) x p)

    small : (x : fst A₁₁) → isInKer high x → Period 4 A₁₁ x
    small x q = multiply A₁₁ x 2 2 ∙ eleven-mono _
      (homPresℤ· E₁₁ _ (pos 2) ∙ penultimate _
        (homPresℤ· step x (pos 2) ∙ last _ q))

    reflect : (k : ℕ) (x : fst A₁₁) → Period (2 ^ k) A₁₁ x → isInKer H₁₁ x → x ≡ A.1g
    reflect k x t p = T.rec (S.squash₂ _ _) (λ { (y , q) → sym q ∙ image k y
      (cong (pos (2 ^ k) ℤ[ A₁₁ ]·_) q ∙ t) }) (Ten.exact x p)

abstract
  -- Descend to S⁹, then use the known two-step equivalence from S⁷.
  lift-ten : (x : fst A₁₀) → isInIm (iterate 18 6 4) (fst E₁₀ x)
  lift-ten x = T.map (λ { (v , t) → invEq (fst double) v ,
    cong (fst (compGroupHom E₉ E₁₀)) (secEq (fst double) v) ∙ t })
    (TwelfthTen.EvenImage.descend x)

  descend : (x : fst Stable) → isInIm (iterate 21 9 4) x → isInIm rise x
  descend x = T.rec T.squash₁ (λ { (v , q) → T.map
    (λ { (a , p) → a , cong (fst high) p ∙ q }) (lift-ten v) })

  injective : isInjective rise
  injective x q = sym (retEq (fst double) x) ∙ cong (invEq (fst double))
    (TwelfthTen.Decomposition.double-mono (fst (fst double) x)
      (image 2 y (small (fst E₁₀ y) q)) ∙ sym (pres1 (snd double)))
    ∙ retEq (fst double) _
    where
    y : fst A₁₀
    y = fst E₉ (fst (fst double) x)

  -- The James invariant distinguishes all two-primary elements on S¹¹.
  distinguish : (k : ℕ) (x y : fst A₁₁) → Period (2 ^ k) A₁₁ x → Period (2 ^ k) A₁₁ y →
    fst H₁₁ x ≡ fst H₁₁ y → x ≡ y
  distinguish k x y t u p = GroupTheory.·CancelR A₁₁ (A.inv y)
    (reflect k (x A.· A.inv y)
      (pres· (snd s) x (A.inv y) ∙ cong₂ A._·_ t (presinv (snd s) y ∙ cong A.inv u) ∙ A.·InvR _)
      (pres· (snd H₁₁) x (A.inv y) ∙ cong₂ J._·_ p (presinv (snd H₁₁) y) ∙ J.·InvR _)
    ∙ sym (A.·InvR _))
    where
    s : Cubical.Algebra.Group.Morphisms.GroupHom A₁₁ A₁₁
    s = scale (2 ^ k)

  exponent : (k : ℕ) (x : fst A₁₁) → Period (2 ^ k) A₁₁ x → Period 2 A₁₁ x
  exponent k x t = reflect k _ (BinaryExponent.times A₁₁ 2 (2 ^ k) x t)
    (homPresℤ· H₁₁ x (pos 2) ∙ Next.Chart₂.period _)

module With (nz : Nonzero) where
  abstract
    separate : Separate₁₂
    separate = T.rec Empty.isProp⊥ (λ { (x , q) → nz (sym q
      ∙ cong (fst E₁₁) (image 1 x (eleven-mono _ (homPresℤ· E₁₁ _ (pos 2)
        ∙ penultimate _ (cong (fst E₁₂) q ∙ Twelve.Current.killed η₂₃))))
      ∙ pres1 (snd E₁₁)) })

    read : Mark₁₂
    read = TwelfthUpper.EtaLift.separated-mark separate

    killed : (x : fst A₁₁) → Period 2 A₁₁ x → isInKer step x
    killed x t = T.rec (S.squash₂ _ _) (λ { (z , q , h) →
      cases z q h (invEq (fst chart) (fst H₁₁ x)) (secEq (fst chart) _) }) read
      where
      chart : GroupEquiv (Cubical.Algebra.Group.Instances.IntMod.ℤGroup/ 2) Ten.Z
      chart = second-stem 15
      cases : (z : fst A₁₁) → fst E₁₁ z ≡ W₁₂η → fst H₁₁ z ≡ Next.one →
        (i : Fin 2) → fst (fst chart) i ≡ fst H₁₁ x → isInKer step x
      cases z q h (0 , _) p = cong (fst step) (reflect 1 x t (sym p ∙ pres1 (snd chart))) ∙ pres1 (snd step)
      cases z q h (1 , _) p = cong (fst step) (distinguish 1 x z t
        (eleven-mono _ (homPresℤ· E₁₁ z (pos 2)
          ∙ penultimate _ (cong (fst E₁₂) q ∙ Twelve.Current.killed η₂₃))) (sym p ∙ sym h))
        ∙ cong (fst E₁₂) q ∙ Twelve.Current.killed η₂₃
      cases z q h (2 , ())

    separate-top : Separate₁₃
    separate-top = T.rec Empty.isProp⊥ (λ { (x , q) → TwelfthUpper.CriticalSquare.nonzero
      (sym q ∙ killed x (exponent 2 x (small x (cong (fst E₁₃) q ∙ Thirteen.square-suspends-to-zero)))) })

    onto : isSurjective rise
    onto x = descend x (onto-ten (mark-thirteen separate-top) read x)

  equivalence : GroupEquiv A₇ Stable
  equivalence = BijectionIsoToGroupEquiv (bijIso rise injective onto)
