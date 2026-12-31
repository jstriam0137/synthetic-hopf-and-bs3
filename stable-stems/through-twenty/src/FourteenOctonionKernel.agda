{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module FourteenOctonionKernel where

-- The extra James term in the kernel of E² : π₂₁S⁷ → π₂₃S⁹
-- is killed by 3. In the Whitehead image the first octonionic
-- coordinate is multiplication by two (up to sign). Its kernel
-- already annihilates the second coordinate.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Equiv using (invEq; retEq)
open import Cubical.Data.Int.Base using (pos)
open import Cubical.HITs.Sn using (S₊∙)
import Cubical.HITs.PropositionalTruncation as T
import Cubical.HITs.SetTruncation as S
open import Cubical.Homotopy.Group.Base using (π'; π'-comm)
open import Cubical.Homotopy.Group.SuspensionMap using (suspMapπ'Hom)
open import Cubical.Algebra.Group.Base using (GroupStr)
open import Cubical.Algebra.Group.Morphisms
open import Cubical.Algebra.Group.MorphismProperties
open import Cubical.Algebra.Group.ZAction using (_ℤ[_]·_; homPresℤ·; rUnitℤ·)
open import Cubical.Algebra.Group.Properties using (module GroupTheory)
open import StableStems.SeventhRange using () renaming (projection to σ)
open import MarkedSeventh using (seventh-stem; seventh-stem-at-one)
open import StemSeven.Cyclic120 using (module Chart)
open import UnstableClient using (fourteen-seven)
open import StemSeven.Projection using (D₇)
open import FourteenthOctonion using (A₇; post; upper; module C)
open import FourteenthDescent using (A₈; A₉; E₈)
open import ThreeByThree using (send; Period)
open import EightLetterKernel using (P; triples)
import StemSeven.EtaPre as Pre
import StemSeven.Signs as Signs
import StemSeven.TorsionTransfer as TT
import OctonionicSquare as O
import OctonionicSplitting as Oct
open IsGroupHom

E₇ = suspMapπ'Hom {A = S₊∙ 7} 20
E² = compGroupHom E₇ E₈
module X = O.On 20 (σ 5)
module F = GroupStr (snd upper)
module G = GroupStr (snd A₇)
module H = GroupStr (snd A₈)
module B = GroupStr (snd A₉)
module U = Chart 119 D₇ fourteen-seven

e = Oct.splitting 20
project : GroupHom A₈ upper
project = compGroupHom (GroupEquiv→GroupHom (invGroupEquiv e))
  (fst , makeIsGroupHom (λ _ _ → refl))

private
  module Axis = Signs.At upper
  module Ticks = Axis.Abelian (π'-comm 20 {A = S₊∙ 15})
  module Up = Signs.At A₉
  by-σ = Pre.With.At.by (σ 4) (S₊∙ 7)

abstract
  top : C.generator ≡ X.top
  top = seventh-stem-at-one 6

  value : fst P C.generator ≡ X.square
  value = cong (fst P) top

  tail : (x : fst A₇) → fst (fst e) (F.1g , x) ≡ fst E₇ x
  tail x = Oct.formula 20 F.1g x ∙ cong (H._· fst E₇ x) (pres1 (snd post)) ∙ H.·IdL _

  injective : isInjective E₇
  injective x t = cong snd (sym (retEq (fst e) (F.1g , x))
    ∙ cong (invEq (fst e)) (tail x ∙ t ∙ sym (pres1 (snd e)))
    ∙ retEq (fst e) (F.1g , G.1g))

  forget : (x : fst A₇) → isInKer project (fst E₇ x)
  forget x = cong (fst project) (sym (tail x)) ∙ cong fst (retEq (fst e) (F.1g , x))

  period : Period 120 A₇ X.bottom
  period = send {n = 120} by-σ O.δ (U.period O.δ)

  whitehead : Period 120 A₈ X.square
  whitehead = X.sufficient 120 (C.period X.top) period

  all : (y : fst upper) → Period 120 A₈ (fst P y)
  all y = let n = fst (invEq (fst (seventh-stem 6)) y)
              a = cong (pos n ℤ[ upper ]·_) (sym top) ∙ C.generates y
          in subst (Period 120 A₈)
            (sym (homPresℤ· P X.top (pos n)) ∙ cong (fst P) a)
            (send {n = 120} (TT.Torsion.scale A₈ (π'-comm 20 {A = S₊∙ 8}) n) X.square whitehead)

  signed : Axis.Signed (pos 2 ℤ[ upper ]· C.generator) (fst project (fst P C.generator))
  signed = subst2 Axis.Signed
    (cong fst (retEq (fst e) (pos 2 ℤ[ upper ]· X.top , G.inv X.bottom)) ∙ cong (pos 2 ℤ[ upper ]·_) (sym top))
    (cong (fst project) (sym value)) (Axis.map project X.coordinates)
  reflects : (y : fst upper) → isInKer project (fst P y) → Period 2 upper y
  reflects y r = let
    f = compGroupHom P project
    n = fst (invEq (fst (seventh-stem 6)) y)
    in cong (pos 2 ℤ[ upper ]·_) (sym (C.generates y))
      ∙ sym (homPresℤ· (TT.Torsion.scale upper (π'-comm 20 {A = S₊∙ 15}) n) C.generator (pos 2))
      ∙ Axis.zero (Ticks.scale (pos n) signed)
        (sym (homPresℤ· f C.generator (pos n)) ∙ cong (fst f) (C.generates y) ∙ r)

  only : (y : fst upper) → isInKer project (fst P y) → isInKer P y
  only y r = let v , t = C.divide 1 120 refl y (reflects y r)
    in cong (fst P) (sym t) ∙ homPresℤ· P v (pos 120) ∙ all v

  kernel : (x : fst A₇) → isInKer E² x → Period 3 A₇ x
  kernel x r = T.rec (G.is-set _ _) (λ { (v , t) → injective _
    (homPresℤ· E₇ x (pos 3) ∙ sym t ∙ only v (cong (fst project) t
      ∙ homPresℤ· project (fst E₇ x) (pos 3) ∙ cong (pos 3 ℤ[ upper ]·_) (forget x)
      ∙ rUnitℤ· upper (pos 3))) }) (triples (fst E₇ x) r)

import NineKernel
open import StemThree.TwoPrimaryReadout using (multiply)
σ²₉ = fst E₈ (fst post C.generator)

abstract
  doubled : pos 2 ℤ[ A₉ ]· σ²₉ ≡ fst E² X.bottom
  doubled = GroupTheory.·CancelR A₉ (B.inv (fst E² X.bottom))
    (sym formula ∙ zero ∙ sym (B.·InvR _))
    where
    b : fst upper
    b = pos 2 ℤ[ upper ]· X.top
    r : fst A₈
    r = fst (fst e) (b , G.inv X.bottom)
    zero : isInKer E₈ r
    zero = Up.zero (Up.map E₈ X.coordinates) (NineKernel.James.Degree.killed 6 20 X.top)
    formula : fst E₈ r ≡ ((pos 2 ℤ[ A₉ ]· σ²₉) B.· B.inv (fst E² X.bottom))
    formula = cong (fst E₈) (Oct.formula 20 b (G.inv X.bottom))
      ∙ pres· (snd E₈) _ _ ∙ cong₂ B._·_
        (homPresℤ· (compGroupHom post E₈) X.top (pos 2)
          ∙ cong (pos 2 ℤ[ A₉ ]·_) (cong (fst (compGroupHom post E₈)) (sym top)))
        (presinv (snd E²) X.bottom)

  eighth : pos 8 ℤ[ A₉ ]· σ²₉ ≡ fst E² (pos 4 ℤ[ A₇ ]· X.bottom)
  eighth = multiply A₉ σ²₉ 4 2 ∙ cong (pos 4 ℤ[ A₉ ]·_) doubled
    ∙ sym (homPresℤ· E² X.bottom (pos 4))

abstract
  lower-test : Period 8 A₉ σ²₉ → Period 12 A₇ X.bottom
  lower-test p = multiply A₇ X.bottom 3 4 ∙ kernel _ (sym eighth ∙ p)

  binary-injective : (x : fst A₇) → Period 16 A₇ x → isInKer E² x → x ≡ G.1g
  binary-injective x p u = sym (snd (TT.inverse 3 16 1 5 refl) A₇ x (kernel x u))
    ∙ cong (pos 1 ℤ[ A₇ ]·_) p ∙ rUnitℤ· A₇ (pos 1)
