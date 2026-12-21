{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module TenthLow where

-- The two-primary part on S³ is the subgroup of the tenth stem on
-- S⁷ killed by four. In particular its order-four axis is specified,
-- even before the second generator of π₁₂(S³) has been chosen.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Equiv using (invEq; retEq; secEq; isEquiv; _≃_; compEquiv)
open import Cubical.Foundations.Isomorphism using (iso; invIso; isoToEquiv)
open import Cubical.Data.Int.Base using (pos)
open import Cubical.Data.Fin.Base using (Fin)
open import Cubical.Data.Fin.Properties using (Iso-Fin×Fin-Fin·)
open import Cubical.Data.Sigma using (≡-×)
open import Cubical.Data.Unit using (tt)
open import Cubical.Relation.Nullary using (¬_)
open import Cubical.HITs.Sn.Base using (S₊∙)
import Cubical.HITs.PropositionalTruncation as T
open import Cubical.Homotopy.Group.Base using (π'-comm; 1π'; π'Gr)
open import Cubical.Algebra.Group.Base using (Group₀; GroupStr)
open import Cubical.Algebra.Group.DirProd using (DirProd)
open import Cubical.Algebra.Group.Morphisms using (IsGroupHom; GroupEquiv; GroupHom; isMono; isInKer)
open import Cubical.Algebra.Group.MorphismProperties using
  (makeIsGroupHom; idGroupEquiv; GroupEquiv→GroupHom; invGroupEquiv; GroupIso→GroupEquiv;
  compGroupHom; compGroupEquiv; isInjective→isMono)
open import Cubical.Algebra.Group.Subgroup using (kerGroup≡)
open import Cubical.Algebra.Group.ZAction using (_ℤ[_]·_; homPresℤ·; rUnitℤ·)
open import StemSeven.TorsionTransfer using (module At; module Torsion; inverse)
open import StemSeven.Cyclic120 using (module Chart)
open import StemSeven.CoprimeSplit using (product; module On)
open import StemThree.FiniteFamilyBound using (Bound)
open import StemThree.TwoPrimaryReadout using (multiply)
open import StemThree.CyclicPower using (module Generated)
open import ThreeByThree using (send; Period)
open import CyclicTests using (module Test)
open import UnstableClient using (hopf)
open import TenthRestrictions using (C; Binary; Full; module Restrict; complete)
open import TenthSuspensions using (A)
import TenthComplete
open TenthComplete.Lower using (P; R; seventeen-seven)
open import TenthDescent using (to-seven)
open import SeventhDetection using (B; lifted)
open import NineGeometricKernel using (b; survives)
open import ThreeImage using (bottom)
open import NineDetector using (Choice)
open import ThirteenThree using (thirteen-three)
import BinaryExponent
import NextTargets
import TenthChoices
import TenthDetection
import ThreeImage
import JamesOddLower
import MarkedThirdProduct as Product
import ThirdDoubleSuspension as Suspension
import NineSquareEta as N
import OctonionicSquare as O
import SeventhDetection as S
import MuClassification as Mu
open IsGroupHom

up = compGroupHom Suspension.double to-seven
module Four = At (π'-comm 11 {A = S₊∙ 3}) (π'-comm 15 {A = S₊∙ 7}) up 4
module Two = Torsion (A 7) (π'-comm 15 {A = S₊∙ 7}) 2

private
  module G = GroupStr (snd (A 3))
  module Y = GroupStr (snd (A 7))

  two : (x : Fin 2) → Period 2 (C 2) x
  two = Chart.period 1 (C 2) idGroupEquiv

  four : (x : Fin 2) → Period 4 (C 2) x
  four x = multiply (C 2) x 2 2 ∙ cong (pos 2 ℤ[ C 2 ]·_) (two x) ∙ rUnitℤ· (C 2) _

  module AtThree (e : GroupEquiv R (A 3)) = Restrict 2 0 2 refl four (inverse 3 4 1 1 refl)
    (π'-comm 11 {A = S₊∙ 3}) e
  module AtSeven (e : GroupEquiv P (A 7)) = Restrict 2 1 6 refl four (inverse 3 4 1 1 refl)
    (π'-comm 15 {A = S₊∙ 7}) e
  module Involutions (e : GroupEquiv P (A 7)) = Restrict 0 3 6 refl two (inverse 3 2 2 1 refl)
    (π'-comm 15 {A = S₊∙ 7}) e

  code : Fin 8 ≃ fst (Binary 4)
  code = isoToEquiv (invIso (Iso-Fin×Fin-Fin· {4} {2}))

  abstract
    triple : (x : fst (A 3)) → isInKer up x → Period 3 (A 3) x
    triple x p = Suspension.injective _ (homPresℤ· Suspension.double x (pos 3)
      ∙ JamesOddLower.triple-kernel _ p)

    bij : isEquiv (fst Four.restriction)
    bij = complete Four.restriction
      (isInjective→isMono Four.restriction (Four.Kernel.injective 3 (inverse 4 3 3 2 refl) triple))
      (T.map (λ e → compEquiv code (fst (AtThree.chart e))) thirteen-three)
      (T.map (λ e → compEquiv code (fst (AtSeven.chart e))) seventeen-seven)

fourfold : GroupEquiv Four.X.group Four.Y.group
fourfold = (fst Four.restriction , bij) , snd Four.restriction

-- E⁵ after the Hopf fibration identifies the full group π₁₂(S³)
-- with the involutions on S⁷.
private
  include : GroupHom B Two.group
  fst include x = fst lifted x , S.two x
  snd include = makeIsGroupHom λ x y → kerGroup≡ Two.scale (pres· (snd lifted) x y)
  pair : Fin 4 ≃ fst (Binary 2)
  pair = isoToEquiv (invIso (Iso-Fin×Fin-Fin· {2} {2}))

  abstract
    all-two : isEquiv (fst include)
    all-two = complete include (λ {x} {y} p → S.mono {x} {y} (cong fst p))
      (T.map (λ e → compEquiv pair (fst e)) Mu.twelve-three)
      (T.map (λ e → compEquiv pair (fst (Involutions.chart e))) seventeen-seven)

involutions : GroupEquiv B Two.group
involutions = (fst include , all-two) , snd include

private
  abstract
    six-double : pos 2 ℤ[ A 7 ]· N.six ≡ fst lifted b
    six-double = sym (multiply (A 7) O.Tenth.X.bottom 2 6) ∙ sym TenthDetection.first-axis

    period-six : Period 4 (A 7) N.six
    period-six = multiply (A 7) N.six 2 2 ∙ cong (pos 2 ℤ[ A 7 ]·_) six-double ∙ S.two b

  point : fst Four.X.group
  point = invEq (fst fourfold) (N.six , period-six)

γ : fst (A 3)
γ = fst point

abstract
  period : Period 4 (A 3) γ
  period = snd point

  image : fst up γ ≡ N.six
  image = cong fst (secEq (fst fourfold) (N.six , period-six))

  double : pos 2 ℤ[ A 3 ]· γ ≡ fst bottom b
  double = cong fst (sym (retEq (fst fourfold) left) ∙ cong (invEq (fst fourfold))
    (kerGroup≡ Four.Y.scale (homPresℤ· up γ (pos 2) ∙ cong (pos 2 ℤ[ A 7 ]·_) image ∙ six-double))
    ∙ retEq (fst fourfold) right)
    where
    left : fst Four.X.group
    left = pos 2 ℤ[ A 3 ]· γ , BinaryExponent.times (A 3) 2 4 γ period
    right : fst Four.X.group
    right = fst bottom b , multiply (A 3) _ 2 2
      ∙ cong (pos 2 ℤ[ A 3 ]·_) (send {n = 2} bottom b (NineGeometricKernel.twice))
      ∙ rUnitℤ· (A 3) _

  order-four : ¬ Period 2 (A 3) γ
  order-four p = S.first (cong (fst up) (sym double ∙ p) ∙ pres1 (snd up))

-- These classes generate the whole group with one new axis in the
-- Klein group π₁₂(S³). A representative of the James lift or a
-- choice of the order-nine element in π₁₅(S⁵) is unnecessary.
open import Cubical.Algebra.Group.Properties using (module GroupTheory)
open import CyclicStabilization using (combine)
open import Cubical.Data.Sigma using (prodIso; _×_)
import NineJamesFour
import Cubical.Data.Nat
open import Cubical.Foundations.Isomorphism using (idIso; compIso)
open import Cubical.Data.Fin.Base using (fzero≠fone)
open import Cubical.Algebra.Group.Instances.IntMod using (ℤ/2-elim)
import Cubical.Data.Empty as Empty

private
  module Axis = Generated (A 3) γ 3 period
  module Odd = Generated (A 3) Product.mark 2 Product.three
  module Test4 = Test.For 3 (2 , tt) (2 , tt) tt Axis.hom order-four order-four

  odd-live : ¬ (Odd.map (1 , tt) ≡ G.1g)
  odd-live p = Product.nonzero (sym (G.·IdR _) ∙ p)
  module Test3 = Test.For 2 (1 , tt) (1 , tt) tt Odd.hom odd-live odd-live

  ab : (a b : fst (A 3)) → a G.· b ≡ b G.· a
  ab = π'-comm 11 {A = S₊∙ 3}
  scale = Torsion.scale (A 3) ab
  bottom-two : (x : fst B) → Period 2 (A 3) (fst bottom x)
  bottom-two x = send {n = 2} bottom x
    (T.rec (GroupStr.is-set (snd B) _ _) (λ e →
      NineJamesFour.Mark.exponent B (fst (fst e) ((1 , tt) , (0 , tt))) (e , refl) x)
      Mu.twelve-three)

  encoding : Fin 24 ≃ fst R
  encoding = isoToEquiv (invIso (compIso (prodIso idIso (Iso-Fin×Fin-Fin· {2} {3}))
    (Iso-Fin×Fin-Fin· {4} {6})))

  abstract
    bottom-mono : isMono bottom
    bottom-mono {x} {y} p = S.mono {x} {y} (cong (fst up) p)

    index-two : (i : Fin 4) → Period 2 (C 4) i →
      (x : fst B) → ¬ (x ≡ 1π' 12) → ¬ (x ≡ b) → Axis.map i ≡ fst bottom x → Empty.⊥
    index-two (0 , _) t x nz other p = nz (bottom-mono {x} {1π' 12} (sym p ∙ sym (pres1 (snd bottom))))
    index-two (1 , _) t x nz other p = Cubical.Data.Nat.snotz (cong fst t)
    index-two (2 , _) t x nz other p = other (bottom-mono {x} {b} (sym p ∙ double))
    index-two (3 , _) t x nz other p = Cubical.Data.Nat.snotz (cong fst t)

module With (x : fst B) (nz : ¬ (x ≡ 1π' 12)) (other : ¬ (x ≡ b)) where
  private
    y = fst bottom x
    module Middle = Generated (A 3) y 1 (bottom-two x)
    pair-map = combine ab Middle.hom Odd.hom
    f = combine ab Axis.hom pair-map

    abstract
      no-middle : (i : Fin 4) → Axis.map i G.· Middle.map (1 , tt) ≡ G.1g → Empty.⊥
      no-middle i p = index-two i t x nz other same
        where
        same : Axis.map i ≡ y
        same = GroupTheory.·CancelR (A 3) y
          (cong (Axis.map i G.·_) (sym (G.·IdR y)) ∙ p ∙ sym (cong (y G.·_) (sym (G.·IdR y)) ∙ bottom-two x))
        t : Period 2 (C 4) i
        t = Test4.mono {pos 2 ℤ[ C 4 ]· i} {(0 , tt)}
          (homPresℤ· Axis.hom i (pos 2) ∙ cong (pos 2 ℤ[ A 3 ]·_) same ∙ bottom-two x)

      first : (i : Fin 4) (j : Fin 2) → Axis.map i G.· Middle.map j ≡ G.1g →
        (i ≡ (0 , tt)) × (j ≡ (0 , tt))
      first i = ℤ/2-elim {A = λ j → Axis.map i G.· Middle.map j ≡ G.1g →
          (i ≡ (0 , tt)) × (j ≡ (0 , tt))}
        (λ p → Test4.mono {i} {(0 , tt)} (sym (G.·IdR _) ∙ p) , refl)
        (λ p → Empty.rec (no-middle i p))

      four-odd : (k : Fin 3) → Odd.map k ≡ pos 4 ℤ[ A 3 ]· Odd.map k
      four-odd k = sym (cong (Odd.map k G.·_) (send {n = 3} Odd.hom k (Chart.period 2 (C 3) idGroupEquiv k)) ∙ G.·IdR _)

      inj : (a : fst R) → isInKer f a → a ≡ GroupStr.1g (snd R)
      inj (i , j , k) p = ≡-× (fst t) (≡-× (snd t) q)
        where
        q : k ≡ (0 , tt)
        q = Test3.mono {k} {(0 , tt)}
          (four-odd k ∙ sym (G.·IdL _)
            ∙ sym (cong₂ G._·_ (send {n = 4} Axis.hom i (Chart.period 3 (C 4) idGroupEquiv i))
              (cong (G._· _) (send {n = 4} Middle.hom j (four j)) ∙ G.·IdL _))
            ∙ cong (G._·_ _) (sym (pres· (snd (scale 4)) (Middle.map j) (Odd.map k)))
            ∙ sym (pres· (snd (scale 4)) _ _) ∙ cong (fst (scale 4)) p ∙ pres1 (snd (scale 4)))
        t : (i ≡ (0 , tt)) × (j ≡ (0 , tt))
        t = first i j (cong (Axis.map i G.·_) (sym (cong (Middle.map j G.·_) (cong Odd.map q)
          ∙ G.·IdR _)) ∙ p)

      full : isEquiv (fst f)
      full = complete f (isInjective→isMono f inj) T.∣ encoding ∣₁
        (T.map (λ e → compEquiv encoding (fst e)) thirteen-three)

  on-three : GroupEquiv R (A 3)
  on-three = (fst f , full) , snd f

  thirteen-two : GroupEquiv R (π'Gr 12 (S₊∙ 2))
  thirteen-two = compGroupEquiv on-three (hopf 10)

  fourteen-four : GroupEquiv (DirProd (C 120) R) (A 4)
  fourteen-four = compGroupEquiv (product idGroupEquiv on-three) NextTargets.fourteen-four

  formula : (i : Fin 4) (j : Fin 2) (k : Fin 3) →
    fst (fst on-three) (i , j , k) ≡
      (pos (fst i) ℤ[ A 3 ]· γ) G.· ((pos (fst j) ℤ[ A 3 ]· fst bottom x) G.·
        (pos (fst k) ℤ[ A 3 ]· Product.mark))
  formula i j k = refl
