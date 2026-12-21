{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module FourteenthKernel where

-- The suspension from S⁹ in stem fourteen is an equivalence on all
-- odd torsion. Its kernel is killed by 32. The only column with
-- possible odd torsion, W₁₂ν, is restricted to its order-two
-- subgroup by the James invariant of the incoming suspension.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Equiv using (invEq)
open import Cubical.Data.Int.Base using (pos)
open import Cubical.Data.Nat.Base using (ℕ; suc; _·_)
open import Cubical.HITs.Sn.Base using (S₊∙)
import Cubical.HITs.PropositionalTruncation as T
import Cubical.HITs.SetTruncation as S
open import Cubical.Homotopy.Group.Base using (π'Gr; π'-comm; 1π')
open import Cubical.Algebra.Group.Base using (Group₀; GroupStr)
open import Cubical.Algebra.Group.Morphisms using (IsGroupHom; GroupHom; GroupEquiv; isInIm; isInKer; isInjective)
open import Cubical.Algebra.Group.MorphismProperties using (compGroupHom)
open import Cubical.Algebra.Group.ZAction using (_ℤ[_]·_; homPresℤ·; rUnitℤ·)
open import StableStems.ClassicalLow using (first)
open import StableStems.Third using (third-stem; third-stem-at-one)
open import StableStems.Vanishing using (fourth-stem; fifth-stem)
open import StableSecond using (second-stem)
open import MarkedSixth using (sixth-stem)
open import SuspensionComposition using (iterate)
open import StemSeven.Cyclic120 using (module Chart)
open import StemThree.TwoPrimaryReadout using (multiply)
open import FourteenthDescent using (A₉; Stable; rise; onto; module Nine; module Ten)
open import FourteenthLifts using (module Thirteen; module Fourteen; module Fifteen)
open import FourteenthCorrection using (A₁₂; A₁₃; E₁₁; E₁₂; H₁₂; wν; module D₁₂; module J)
import FourteenthCorrection as C
import NineKernel as K
import SquareOrder
import StemSeven.TorsionTransfer as Transfer
open IsGroupHom

private
  module D₉ = K.James.Degree 7 21
  module D₁₀ = K.James.Degree 8 22
  module D₁₁ = K.James.Degree 9 23
  module D₁₃ = Thirteen.Current
  module D₁₄ = Fourteen.Current
  module Generator = Chart 23 (π'Gr 25 (S₊∙ 23)) (third-stem 18)
  module X = GroupStr (snd A₁₂)
  module Z = GroupStr (snd J.Z)
  column = compGroupHom (iterate 23 20 2) D₁₂.attaching

  abstract
    spans : (x : fst A₁₂) → isInKer E₁₂ x →
      T.∥ Σ[ n ∈ ℕ ] pos n ℤ[ A₁₂ ]· wν ≡ x ∥₁
    spans x p = T.map (λ { (v , t) →
      let n = fst (invEq (fst (third-stem 18)) v)
      in n , cong (pos n ℤ[ A₁₂ ]·_) (sym (cong (fst D₁₂.attaching) (third-stem-at-one 18)))
        ∙ sym (homPresℤ· D₁₂.attaching Generator.generator (pos n))
        ∙ cong (fst D₁₂.attaching) (Generator.generates v) ∙ t })
      (D₁₂.preimage (8 , refl) (7 , refl) x p)

    transfer : (n : ℕ) → isInKer H₁₂ (pos n ℤ[ A₁₂ ]· wν) →
      pos 2 ℤ[ A₁₂ ]· (pos n ℤ[ A₁₂ ]· wν) ≡ X.1g
    transfer n p = sym (cong (pos 2 ℤ[ A₁₂ ]·_) (homPresℤ· column C.C.generator (pos n)
        ∙ cong (pos n ℤ[ A₁₂ ]·_) (cong (fst column) (third-stem-at-one 16))))
      ∙ sym (homPresℤ· column _ (pos 2)) ∙ cong (fst column) twice-zero ∙ pres1 (snd column)
      where
      power : GroupHom J.Z J.Z
      power = Transfer.Torsion.scale J.Z (π'-comm 22 {A = S₊∙ 21}) n
      twice-zero : pos 2 ℤ[ J.Z ]· fst power C.C.generator ≡ Z.1g
      twice-zero = T.rec (Z.is-set _ _) (λ { (k , t) →
        sym (homPresℤ· power C.C.generator (pos 2)) ∙ cong (fst power) (sym t)
        ∙ homPresℤ· power (fst H₁₂ wν) k
        ∙ cong (k ℤ[ J.Z ]·_) (sym (homPresℤ· H₁₂ wν (pos n)) ∙ p)
        ∙ rUnitℤ· J.Z k }) C.twice

    twelve : (x : fst A₁₂) → isInKer E₁₂ x → isInKer H₁₂ x → pos 2 ℤ[ A₁₂ ]· x ≡ X.1g
    twelve x p h = T.rec (X.is-set _ _) (λ { (n , t) →
      cong (pos 2 ℤ[ A₁₂ ]·_) (sym t) ∙ transfer n (cong (fst H₁₂) t ∙ h) }) (spans x p)

    ten : isInjective D₁₀.E
    ten x p = T.rec (S.squash₂ _ _) (λ { (v , t) → sym t
      ∙ cong (fst D₁₀.attaching) (isContr→isProp (fifth-stem 12) v (1π' 24))
      ∙ pres1 (snd D₁₀.attaching) }) (D₁₀.preimage (4 , refl) (3 , refl) x p)

    eleven : isInjective D₁₁.E
    eleven x p = T.rec (S.squash₂ _ _) (λ { (v , t) → sym t
      ∙ cong (fst D₁₁.attaching) (isContr→isProp (fourth-stem 15) v (1π' 25))
      ∙ pres1 (snd D₁₁.attaching) }) (D₁₁.preimage (6 , refl) (5 , refl) x p)

  Killed : {A B : Group₀} → ℕ → GroupHom A B → Type₀
  Killed {A} n f = (x : fst A) → isInKer f x → pos n ℤ[ A ]· x ≡ GroupStr.1g (snd A)

  abstract
    combine : {A B D : Group₀} (f : GroupHom A B) (g : GroupHom B D) (n : ℕ) →
      Killed 2 f → Killed n g → Killed (2 · n) (compGroupHom f g)
    combine {A} f g n a b x p = multiply A x 2 n ∙ a _
      (homPresℤ· f x (pos n) ∙ b (fst f x) p)

    nine : Killed 2 Nine.E
    nine x p = T.rec (S.squash₂ _ _) (λ { (v , t) → cong (pos 2 ℤ[ A₉ ]·_) (sym t)
      ∙ sym (homPresℤ· D₉.attaching v (pos 2))
      ∙ cong (fst D₉.attaching) (Chart.period 1 _ (sixth-stem 9) v)
      ∙ pres1 (snd D₉.attaching) }) (D₉.preimage (2 , refl) (1 , refl) x p)

    middle : Killed 2 (iterate 23 9 3)
    middle x p = ten _ (eleven _ (homPresℤ· (iterate 23 9 2) x (pos 2)
      ∙ twelve _ p (J.suspends (fst Ten.E x))))

    thirteen : Killed 2 D₁₃.E
    thirteen x p = T.rec (S.squash₂ _ _) (λ { (v , t) → cong (pos 2 ℤ[ A₁₃ ]·_) (sym t)
      ∙ sym (homPresℤ· D₁₃.attaching v (pos 2))
      ∙ cong (fst D₁₃.attaching) (Chart.period 1 _ (second-stem 21) v)
      ∙ pres1 (snd D₁₃.attaching) }) (D₁₃.preimage (10 , refl) (9 , refl) x p)

    fourteen : Killed 2 D₁₄.E
    fourteen x p = T.rec (S.squash₂ _ _) (λ { (v , t) → cong (pos 2 ℤ[ π'Gr 27 (S₊∙ 14) ]·_) (sym t)
      ∙ sym (homPresℤ· D₁₄.attaching v (pos 2))
      ∙ cong (fst D₁₄.attaching) (Chart.period 1 _ (first 24) v)
      ∙ pres1 (snd D₁₄.attaching) }) (D₁₄.preimage (12 , refl) (11 , refl) x p)

    fifteen : Killed 2 Fifteen.E
    fifteen x p = T.rec (S.squash₂ _ _) (λ { (k , t) →
      cong (fst double) (sym t) ∙ homPresℤ· double Fifteen.square k
      ∙ cong (k ℤ[ Fifteen.G ]·_) (SquareOrder.OddSquare.On.twice 12 98 refl)
      ∙ rUnitℤ· Fifteen.G k }) (Fifteen.kernel→multiple x p)
      where
      double : GroupHom Fifteen.G Fifteen.G
      double = Transfer.Torsion.scale Fifteen.G (π'-comm 27 {A = S₊∙ 15}) 2

abstract
  kernel : (x : fst A₉) → isInKer rise x → pos 32 ℤ[ A₉ ]· x ≡ 1π' 23
  kernel = combine Nine.E (iterate 23 9 6) 16 nine
    (combine (iterate 23 9 3) (iterate 26 12 3) 8 middle
      (combine D₁₃.E (iterate 27 13 2) 4 thirteen
        (combine D₁₄.E Fifteen.E 2 fourteen fifteen)))

module Odd (r : ℕ) where
  module A = Transfer.At (π'-comm 21 {A = S₊∙ 9}) (π'-comm 28 {A = S₊∙ 16})
    rise (suc (2 · r))
  private
    module Fibre = A.Kernel 32
      (Transfer.compose {m = 2} {n = 16} (Transfer.two r) (Transfer.sixteen r)) kernel
  equivalence : GroupEquiv A.X.group A.Y.group
  equivalence = Fibre.Cover.equivalence 2 (Transfer.two r) (λ x → onto (pos 2 ℤ[ Stable ]· x))
