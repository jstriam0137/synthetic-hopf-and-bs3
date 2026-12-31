{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module FifteenFourthKernel where

-- The two-primary kernel of E₄ on π₁₈(S⁴) has exponent four and
-- contains eight distinct elements. In quaternionic coordinates they
-- come from the doubles on S⁷ and the involution on S³.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Equiv using (invEq; secEq; retEq)
open import Cubical.Foundations.Isomorphism using (Iso; invIso; isoFunInjective)
open import Cubical.Data.Int.Base using (pos)
open import Cubical.Data.Fin.Base using (Fin)
open import Cubical.Data.Fin.Arithmetic using (+ₘ-comm)
open import Cubical.Data.Fin.Properties using (Iso-Fin×Fin-Fin·)
open import Cubical.Data.Sigma using (≡-×; _×_)
open import Cubical.HITs.Sn.Base using (S₊∙)
open import Cubical.Homotopy.Group.Base using (π'Gr; π'∘∙Hom; π'-comm)
open import Cubical.Algebra.Group.Base using (GroupStr)
open import Cubical.Algebra.Group.Morphisms
open import Cubical.Algebra.Group.MorphismProperties
open import Cubical.Algebra.Group.Subgroup using (kerGroup≡)
open import Cubical.Algebra.Group.ZAction using (_ℤ[_]·_; homPresℤ·; rUnitℤ·)
open import StemSeven.TorsionTransfer using (module Torsion; inverse)
open import StemSeven.Cyclic120 using (module Chart)
open import StemThree.TwoPrimaryReadout using (multiply)
open import StemSeven.FourthStem using (q)
open import ThreeByThree using (send; Period)
open import PrimeTransfer using (Reduced)
open import ChosenCharts using (C; _⊕_; module All)
open import RimProjection using (complete)
open import UnstableClient using (quaternionic)
open import FourteenOddDouble public using (A₃; A₄; A₅; E₄; E²)
open import FourteenFifthComplete using (image-four; double-three)
import SuspensionComposition
import FourteenThirdBinary as B
import FourteenThirdIntegral as I
import FourteenFifthBinary as Five
import TwoByEight
import EightBoundaryLine as Line
import CyclicSubgroupChart
open IsGroupHom

comm = π'-comm 16 {A = S₊∙ 4}
private
  A₇ = π'Gr 17 (S₊∙ 7)
  c₇ = π'-comm 16 {A = S₊∙ 7}
  c₃ = π'-comm 15 {A = S₊∙ 3}
  module X = GroupStr (snd A₄)
  module Y = GroupStr (snd A₅)
  module Z = GroupStr (snd A₇)
  module V = GroupStr (snd A₃)

  module Q = TwoByEight.On c₇ 62 503 refl (All.eighteen-seven complete) using (distinct; exponent; line)
  module R = Line.Reduction c₇ 63 (inverse 8 63 7 55 refl) (inverse 63 2 32 1 refl) Q.exponent
    using (reduced)
  module T = Torsion A₃ c₃ 2 using (scale)
  g = GroupEquiv→GroupHom (quaternionic 16)
  k = GroupEquiv→GroupHom (invGroupEquiv (quaternionic 16))
  u = GroupEquiv→GroupHom (All.eighteen-seven complete)
  f = π'∘∙Hom 17 q
  scale = Torsion.scale A₅ (π'-comm 17 {A = S₊∙ 5}) 15

  abstract
    odd : (x : fst A₃) → Period 120 A₃ x
    odd x = multiply A₃ x 4 30 ∙ cong (pos 4 ℤ[ A₃ ]·_) (I.exponent x) ∙ rUnitℤ· A₃ (pos 4)

  module S = Line.Reduction c₃ 15 (inverse 8 15 7 13 refl) (inverse 15 2 8 1 refl) odd using (reduced)

  read = compGroupHom u (Torsion.scale A₇ c₇ 252)
  abstract
    twice : (v : fst Five.P.Whole) → Period 2 A₇ (fst read v)
    twice v = sym (multiply A₇ (fst u v) 2 252) ∙ Q.exponent (fst u v)
  module T₇ = Torsion A₇ c₇ 2 using (group; scale)
  bits : GroupHom Five.P.Whole T₇.group
  fst bits v = fst read v , twice v
  snd bits = makeIsGroupHom λ i j → kerGroup≡ T₇.scale (pres· (snd read) i j)
  module Par = Five.P.For bits (λ z → kerGroup≡ T₇.scale (snd z)) using (formula; induced)

  abstract
    even : (v : fst Five.P.Whole) → isInKer E₄ (fst f (fst u v)) → isInKer Five.P.reduce v
    even v t = sym (retEq (fst Five.binary) (fst Five.P.reduce v))
      ∙ cong (invEq (fst Five.binary)) (sym (Five.Mark.formula v)
        ∙ kerGroup≡ Five.Bit.scale (cong (fst scale) t ∙ pres1 (snd scale))
        ∙ sym (pres1 (snd Five.binary)))
      ∙ retEq (fst Five.binary) (GroupStr.1g (snd Five.P.Reduced))

    first : (x : fst A₇) → isInKer E₄ (fst f x) → Period 252 A₇ x
    first x t = let v = invEq (fst (All.eighteen-seven complete)) x
                    l = secEq (fst (All.eighteen-seven complete)) x
      in cong (pos 252 ℤ[ A₇ ]·_) (sym l) ∙ cong fst (Par.formula v
        ∙ cong (fst Par.induced) (even v (cong (fst (compGroupHom f E₄)) l ∙ t))
        ∙ pres1 (snd Par.induced))

    project : (x : fst A₇) (y : fst A₃) → fst E₄ (fst g (x , y)) ≡ fst E₄ (fst f x)
    project x y = pres· (snd E₄) (fst f x) (fst (SuspensionComposition.iterate 16 2 1) y)
      ∙ cong (fst E₄ (fst f x) Y.·_) (double-three y) ∙ Y.·IdR _

    high : (x : fst A₇) → Period 8 A₇ x → isInKer E₄ (fst f x) → Period 4 A₇ x
    high x t p = sym (snd (inverse 8 63 7 55 refl) A₇ (pos 4 ℤ[ A₇ ]· x)
      (send {n = 8} (Torsion.scale A₇ c₇ 4) x t)) ∙ cong (pos 7 ℤ[ A₇ ]·_)
      (sym (multiply A₇ x 63 4) ∙ first x p) ∙ rUnitℤ· A₇ (pos 7)

    low : (y : fst A₃) → Period 8 A₃ y → Period 4 A₃ y
    low y t = sym (snd (inverse 8 15 7 13 refl) A₃ (pos 4 ℤ[ A₃ ]· y)
      (send {n = 8} (Torsion.scale A₃ c₃ 4) y t)) ∙ cong (pos 7 ℤ[ A₃ ]·_)
      (sym (multiply A₃ y 15 4) ∙ multiply A₃ y 2 30
        ∙ cong (pos 2 ℤ[ A₃ ]·_) (I.exponent y) ∙ rUnitℤ· A₃ (pos 2)) ∙ rUnitℤ· A₃ (pos 7)

abstract
  reduced : Reduced 8 A₄
  reduced x p = let y = fst k x
                    r = cong (pos 8 ℤ[ A₇ ⊕ A₃ ]·_) (sym (homPresℤ· k x (pos 8)))
                      ∙ send {n = 8} k _ p
    in subst (Period 8 A₄) (secEq (fst (quaternionic 16)) x)
      (send {n = 8} g y (≡-× (R.reduced (fst y) (cong fst r)) (S.reduced (snd y) (cong snd r))))

  four : (x : fst A₄) → Period 8 A₄ x → isInKer E₄ x → Period 4 A₄ x
  four x p t = let y = fst k x
                   r = send {n = 8} k x p
                   s = secEq (fst (quaternionic 16)) x
    in subst (Period 4 A₄) s (send {n = 4} g y (≡-×
      (high (fst y) (cong fst r) (sym (project (fst y) (snd y)) ∙ cong (fst E₄) s ∙ t))
      (low (snd y) (cong snd r))))

private
  module O = CyclicSubgroupChart.At {G = C 8} +ₘ-comm 2 1 7 refl idGroupEquiv using (module B; chart)
  code : Iso (Fin 8) (Fin 4 × Fin 2)
  code = invIso Iso-Fin×Fin-Fin·
  left : Fin 4 → fst A₇
  left i = fst Q.line (fst (fst (fst O.chart) i))
  right : Fin 2 → fst A₃
  right j = fst (fst (fst B.torsion) j)
  point : Fin 4 × Fin 2 → fst (A₇ ⊕ A₃)
  point (i , j) = left i , right j

  abstract
    faithful : (v w : Fin 4 × Fin 2) → point v ≡ point w → v ≡ w
    faithful (i , j) (i′ , j′) p = ≡-×
      (sym (retEq (fst O.chart) i) ∙ cong (invEq (fst O.chart)) (kerGroup≡ O.B.scale
        (Q.distinct {fst (fst (fst O.chart) i)} {fst (fst (fst O.chart) i′)} (cong fst p)))
        ∙ retEq (fst O.chart) i′)
      (sym (retEq (fst B.torsion) j) ∙ cong (invEq (fst B.torsion)) (kerGroup≡ T.scale (cong snd p))
        ∙ retEq (fst B.torsion) j′)
    dies : (i : Fin 4) → isInKer E₄ (fst f (left i))
    dies i = let x = fst (fst O.chart) i
                 (z , p) = Chart.divide 7 (C 8) idGroupEquiv 3 2 refl (fst x) (snd x)
                 a = compGroupHom Q.line (compGroupHom f E₄)
      in cong (fst a) (sym p) ∙ homPresℤ· a z (pos 2) ∙ image-four (fst f (fst Q.line z))

    bounded : (v : Fin 4 × Fin 2) → Period 8 (A₇ ⊕ A₃) (point v)
    bounded (i , j) = ≡-×
      (send {n = 8} Q.line _ (Chart.period 7 (C 8) idGroupEquiv _))
      (multiply A₃ (right j) 4 2 ∙ cong (pos 4 ℤ[ A₃ ]·_) (snd (fst (fst B.torsion) j))
        ∙ rUnitℤ· A₃ (pos 4))

line : Fin 8 → fst A₄
line i = fst g (point (Iso.fun code i))

abstract
  distinct : {i j : Fin 8} → line i ≡ line j → i ≡ j
  distinct {i} {j} p = isoFunInjective code i j (faithful (Iso.fun code i) (Iso.fun code j)
    (sym (retEq (fst (quaternionic 16)) _) ∙ cong (fst k) p ∙ retEq (fst (quaternionic 16)) _))

  period : (i : Fin 8) → Period 8 A₄ (line i)
  period i = send {n = 8} g _ (bounded (Iso.fun code i))

  killed : (i : Fin 8) → isInKer E₄ (line i)
  killed i = let j , k = Iso.fun code i in project (left j) (right k) ∙ dies j
