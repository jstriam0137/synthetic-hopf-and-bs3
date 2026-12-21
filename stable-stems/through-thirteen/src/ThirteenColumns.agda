{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module ThirteenColumns where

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
open import Cubical.Homotopy.Group.SuspensionMap using (suspMapπ'Hom; suspMap)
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
open import LowProducts using (η)
open import MuProduct using (module Right)
open import HopfLiftDesuspension using (suspend-composite-at)
import TwelfthUpper as U
import TwelfthStable
import TwelfthUpperCharts
import TwelfthTenChart
import EtaSuspensionMarks
import JamesInvariant as J
import CyclicCorrection as C

open import ThirteenJames
open import LowProducts using (ν; η²; η·η; module ηη; module StableRight)
open import IndexedSuspension using (same)
open import HopfStable.PositiveHopf using (degree-basis)
open import Cubical.Algebra.Group.MorphismProperties using (invGroupEquiv; GroupEquiv→GroupHom)
open import StemThree.CyclicPower using (module Generated)
import SquareOrder
import NineKernel as K
import ZetaTail
import EvenHopfSplitting

module W₁₁ = K.James 9
module W₁₂ = K.James 10
module W₁₃ = K.James 11
module D₁₁ = W₁₁.Degree 22
module D₁₂ = W₁₂.Degree 23
module D₁₃ = W₁₃.Degree 24

private
  module Marks = TwelfthUpperCharts.At TwelfthStable.nonzero
  module Law = J.With 8 17 (8 , refl) (7 , refl) {20} (ν 13) (5 , refl) (4 , refl)
  module Previous = U.Diagram
  module Whitehead = U.Obstructions

  abstract
    commute : (m n : ℕ) (u : S₊∙ (suc (suc n)) →∙ S₊∙ (suc n)) (x : π' (suc n) (S₊∙ (suc m))) →
      S.map (suspMap {A = S₊∙ (suc m)} (suc n)) (S.map (_∘∙ u) x) ≡
      S.map (_∘∙ suspMap (suc n) u) (S.map (suspMap {A = S₊∙ (suc m)} n) x)
    commute m n u = S.elim (λ _ → S.isSetPathImplicit) λ f →
      cong S.∣_∣₂ (suspend-composite-at n (suc n) f u)


  open S using (∣_∣₂)

  abstract
    two : fst (fst (second-stem 19)) (1 , tt) ≡ ∣ η 20 ∘∙ η 21 ∣₂
    two = second-stem-at-one 19
      ∙ cong ∣_∣₂ (same 24 22 (η² 19) (Stem.suspend 2 (η² 0) 19) (EtaSuspensionMarks.square 19))
      ∙ sym (η·η 19)
      ∙ cong ∣_∣₂ (cong₂ _∘∙_ (same 23 22 (ηη.left 19) (η 20) (EtaSuspensionMarks.left 19))
        (same 24 23 (ηη.right 19) (η 21) (EtaSuspensionMarks.right 19)))

  twice = SquareOrder.OddSquare.On.twice 8 50 refl
  module Q = Generated (π'Gr 20 (S₊∙ 11)) W₁₁.W.square 1 twice
  module J₀ = J.James 8 17 (8 , refl) (7 , refl)
  e = degree-basis 18
  d = GroupEquiv→GroupHom (invGroupEquiv e)
  down = compGroupHom Q.hom (compGroupHom J₀.H d)
  by-ν = StableRight.precompose 3 14 (ν 14) (S₊∙ 19)
  module K₁₁ = ZetaTail.Column (compGroupHom D₁₁.attaching H₁₁) 23 (third-stem 16)

  abstract
    bottom : isInKer J₀.H W₁₁.W.square
    bottom = cong (fst J₀.H) (sym (GroupStr.·IdR (snd (π'Gr 20 (S₊∙ 11))) W₁₁.W.square))
      ∙ sym (secEq (fst e) _) ∙ cong (fst (fst e)) (EvenHopfSplitting.period-zero down 1
        (Chart.period 1 _ (Cubical.Algebra.Group.MorphismProperties.idGroupEquiv)) (1 , tt))
      ∙ pres1 (snd e)

    image : isInKer (compGroupHom D₁₁.attaching H₁₁) K₁₁.X.generator
    image = cong (fst (compGroupHom D₁₁.attaching H₁₁)) (third-stem-at-one 16)
      ∙ Law.natural W₁₁.W.square ∙ cong (fst by-ν) bottom ∙ pres1 (snd by-ν)

abstract
  high-column : fst D₁₃.attaching (fst (fst (first 22)) (1 , tt)) ≡ fst E₁₂ c₁₂
  high-column = cong (fst D₁₃.attaching) (first-at-one 22) ∙ sym
    (commute 11 23 (η 21) Marks.second-generator
      ∙ cong (fst (Right.by-η (S₊∙ 13) 22)) Marks.second-suspension)

  low-column : fst D₁₂.attaching (fst (fst (second-stem 19)) (1 , tt)) ≡ fst E₁₁ c₁₁
  low-column = cong (fst D₁₂.attaching) two ∙ cong ∣_∣₂ (sym (∘∙-assoc W₁₂.W.w (η 20) (η 21)))
    ∙ sym (commute 10 22 (η 20) Marks.generator
       ∙ cong (fst (Right.by-η (S₊∙ 12) 21))
         (Marks.suspension ∙ cong (fst Previous.Twelve.Current.attaching) (first-at-one 20)))

  zero : (x : fst A₁₁) → isInKer E₁₁ x → isInKer H₁₁ x
  zero x p = T.rec (S.squash₂ _ _) (λ { (v , t) → cong (fst H₁₁) (sym t)
    ∙ K₁₁.zero image v }) (D₁₁.preimage (7 , refl) (6 , refl) x p)
