{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module SeventeenBetaProduct where

-- Every value of the companion on S⁵ remains primitive after
-- four suspensions by detection of the third multiple on S⁵.
-- As a consequence every class in π₁₂(S⁵) annihilates E⁵β.

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Data.Int.Base using (pos)
open import Cubical.Relation.Nullary using (¬_)
open import Cubical.HITs.Sn.Base using (S₊∙)
import Cubical.HITs.PropositionalTruncation as T
import Cubical.HITs.SetTruncation as ST

private module SeventeenCompanion where
  -- A primitive companion value suffices because every product with
  -- the chosen suspension of β has order dividing three.
  open import Cubical.Foundations.Equiv using (invEq)
  open import Cubical.Homotopy.Group.Base using (π'Gr; π'-comm; π'∘∙Hom; 1π')
  open import Cubical.Homotopy.Group.SuspensionMap using (suspMap; suspMapπ'Hom)
  open import Cubical.Algebra.Group.Morphisms using (IsGroupHom; isInKer; GroupEquiv)
  open import Cubical.Algebra.Group.ZAction using (_ℤ[_]·_; homPresℤ·; rUnitℤ·)
  open import Cubical.Algebra.Group.Instances.IntMod using (ℤGroup/_)
  open import StemSeven.Cyclic120 using (module Chart)
  open import ThreeByThree using (send; Period)
  import ThirdPrimitive
  import SeventeenShuffle
  open ST using (∣_∣₂)
  open IsGroupHom

  G = π'Gr 11 (S₊∙ 5)
  H = π'Gr 21 (S₊∙ 5)
  Primitive : fst G → Type₀
  Primitive x = (z : fst G) → ¬ (x ≡ pos 3 ℤ[ G ]· z)

  module At (a₅ : S₊∙ 8 →∙ S₊∙ 5) (a₆ : S₊∙ 9 →∙ S₊∙ 6)
    (a₇ : S₊∙ 10 →∙ S₊∙ 7) (a₈ : S₊∙ 11 →∙ S₊∙ 8)
    (b : S₊∙ 17 →∙ S₊∙ 7) where
    open SeventeenShuffle.At a₅ a₆ a₇ a₈ b hiding (module Given)

    module Given (p : ∣ suspMap 7 a₅ ∣₂ ≡ ∣ a₆ ∣₂)
      (q : ∣ suspMap 8 a₆ ∣₂ ≡ ∣ a₇ ∣₂) (r : ∣ suspMap 9 a₇ ∣₂ ≡ ∣ a₈ ∣₂)
      (u : Period 3 (π'Gr 7 (S₊∙ 5)) ∣ a₅ ∣₂)
      (v : Period 3 (π'Gr 16 (S₊∙ 7)) ∣ b ∣₂)
      (small : SeventeenShuffle.Small) (zero : ∣ a₅ ∘∙ a₈ ∣₂ ≡ 1π' 11)
      (e : GroupEquiv (ℤGroup/ 30) G) (prim : (x : fst G) → L.Member x → Primitive x) where
      private
        module J = SeventeenShuffle.At.Given a₅ a₆ a₇ a₈ b p q r u v small
        module C = Chart 29 G e

        abstract
          beta : Period 3 (π'Gr 21 (S₊∙ 12)) ∣ b₁₂ ∣₂
          beta = send {n = 3} (suspMapπ'Hom {A = S₊∙ 11} 20) ∣ b₁₁ ∣₂
            (send {n = 3} (suspMapπ'Hom {A = S₊∙ 10} 19) ∣ b₁₀ ∣₂
            (send {n = 3} (suspMapπ'Hom {A = S₊∙ 9} 18) ∣ b₉ ∣₂
            (send {n = 3} (suspMapπ'Hom {A = S₊∙ 8} 17) ∣ b₈ ∣₂
            (send {n = 3} (suspMapπ'Hom {A = S₊∙ 7} 16) ∣ b ∣₂ v))))

          products : (x : fst G) → Period 3 H (fst pre x)
          products = ST.elim (λ _ → ST.isSetPathImplicit) λ f →
            send {n = 3} (π'∘∙Hom 21 f) ∣ b₁₂ ∣₂ beta

        module D = ThirdPrimitive.Action (π'-comm 10 {A = S₊∙ 5}) pre C.generator (products C.generator)

        abstract
          base : isInKer pre C.generator
          base = T.rec (ST.squash₂ _ _) (λ { ((x , t) , k) →
            D.detect x (prim x t) k (pos (fst (invEq (fst e) x))) (sym (C.generates x)) }) (J.outer zero)

      abstract
        vanishes : (x : fst G) → isInKer pre x
        vanishes x = cong (fst pre) (sym (C.generates x))
          ∙ homPresℤ· pre C.generator (pos (fst (invEq (fst e) x)))
          ∙ cong (pos (fst (invEq (fst e) x)) ℤ[ H ]·_) base ∙ rUnitℤ· H (pos (fst (invEq (fst e) x)))

open import Cubical.Data.Nat using (ℕ; suc)
import Cubical.Data.Empty as Empty
open import Cubical.HITs.Susp using (suspFun∙)
open import Cubical.Homotopy.Group.Base using (π'Gr)
open import Cubical.Homotopy.Group.SuspensionMap using (suspMapπ'Hom)
open import Cubical.Algebra.Group.Base using (GroupStr)
open import Cubical.Algebra.Group.Morphisms using (IsGroupHom; isInKer)
open import Cubical.Algebra.Group.ZAction using (_ℤ[_]·_; homPresℤ·)
open import Cubical.Algebra.Group.Properties using (module GroupTheory)
open import HigherStems.HopfPrimary using (module Three)
open import HigherStems.ScalarComposition using (degree)
open import HigherStems.SuspendedDegree using (ordinary-degree-class)
open import StemThree.TwoPrimaryReadout using (multiply)
open import ThreeByThree using (Period)
open import UnstableClient using (twelve-five)
open import SuspendedClasses using (normalize)
open import BetaOne as B using (α₁)
open import SeventeenShuffle using (E₅; E₆; X; Small)
open SeventeenCompanion using (G; Primitive)
import SeventeenShuffle

import FourteenFifthComplete
import FourteenFifthBounds
import TenthComplete
import BetaFive as Five
import BetaTriple as BT
import HigherStems.Toda as Toda
import TodaSuspension as Suspension
open IsGroupHom
open ST using (∣_∣₂)

private
  module A = Toda.Bracket (α₁ 0) (α₁ 3) (degree 10 3)
  module C = Toda.Bracket (α₁ 2) (α₁ 5) (degree 12 3)
  H = π'Gr 13 (S₊∙ 7)
  K = π'Gr 15 (S₊∙ 9)
  e₅ = suspMapπ'Hom {A = S₊∙ 5} 11
  e₆ = suspMapπ'Hom {A = S₊∙ 6} 12
  e₇ = suspMapπ'Hom {A = S₊∙ 7} 13
  e₈ = suspMapπ'Hom {A = S₊∙ 8} 14

  abstract
    small : Small
    small x = sym (homPresℤ· E₆ (fst E₅ x) (pos 2))
      ∙ cong (fst E₆) (sym (homPresℤ· E₅ x (pos 2)))
      ∙ FourteenFifthComplete.double-five (pos 2 ℤ[ X ]· x)
        (sym (multiply X x 3 2) ∙ FourteenFifthBounds.five x)

    step : (k : ℕ) → ∣ suspFun∙ (fst (α₁ k)) ∣₂ ≡ ∣ α₁ (suc k) ∣₂
    step k = cong ∣_∣₂ (normalize (Three.index k) (α₁ k)) ∙ B.step k

    two : (x : fst G) → A.Member x → C.Member (fst e₆ (fst e₅ x))
    two x t = subst C.Member (cong (GroupStr.inv (snd H)) (presinv (snd e₆) _)
      ∙ GroupTheory.invInv H _)
      (Suspension.Between.member-at (α₁ 1) (α₁ 4) (degree 11 3) (α₁ 2) (α₁ 5) (degree 12 3)
        (step 1) (step 4) (ordinary-degree-class 11 3) _
        (Suspension.Between.member-at (α₁ 0) (α₁ 3) (degree 10 3) (α₁ 1) (α₁ 4) (degree 11 3)
          (step 0) (step 3) (ordinary-degree-class 10 3) x t))

    four : (x : fst H) → C.Member x → BT.Member (fst e₈ (fst e₇ x))
    four x t = subst BT.Member (cong (GroupStr.inv (snd K)) (presinv (snd e₈) _)
      ∙ GroupTheory.invInv K _)
      (Suspension.Between.member-at (α₁ 3) (α₁ 6) (degree 13 3) (α₁ 4) (α₁ 7) (degree 14 3)
        (step 3) (step 6) (ordinary-degree-class 13 3) _
        (Suspension.Between.member-at (α₁ 2) (α₁ 5) (degree 12 3) (α₁ 3) (α₁ 6) (degree 13 3)
          (step 2) (step 5) (ordinary-degree-class 12 3) x t))

    high : (v : BT.Candidate) (w : fst K) → ¬ (fst v ≡ pos 3 ℤ[ K ]· w)
    high v w e = T.rec Empty.isProp⊥ (λ { (z , p) →
      TenthComplete.Lower.order-nine z p (transport (sym (BT.criterion z p v))
        (cong (fst BT.post) e ∙ homPresℤ· BT.post w (pos 3) ∙ BT.post-three w)) }) Five.exists

  open import Cubical.Algebra.Group.MorphismProperties using (compGroupHom)
  E = compGroupHom (compGroupHom e₅ e₆) (compGroupHom e₇ e₈)

abstract
  small-image : Small
  small-image = small

  companion : (x : fst G) → A.Member x → Primitive x
  companion x t y p = high (_ , four _ (two x t)) (fst E y)
    (cong (fst E) p ∙ homPresℤ· E y (pos 3))

module At (b : S₊∙ 17 →∙ S₊∙ 7) where
  open SeventeenShuffle.At (α₁ 0) (α₁ 1) (α₁ 2) (α₁ 3) b public using (b₈; b₉; b₁₀; b₁₁; b₁₂; pre)

  abstract
    annihilates : Period 3 (π'Gr 16 (S₊∙ 7)) ∣ b ∣₂ → (x : fst G) → isInKer pre x
    annihilates v = SeventeenCompanion.At.Given.vanishes (α₁ 0) (α₁ 1) (α₁ 2) (α₁ 3) b
      (B.step 0) (B.step 1) (B.step 2) (B.three 0) v small Five.left-zero twelve-five companion
