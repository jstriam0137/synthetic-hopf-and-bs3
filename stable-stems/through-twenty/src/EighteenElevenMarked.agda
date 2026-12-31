{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module EighteenElevenMarked where

-- The two Toda generators and the η-product give an actual
-- integral basis. The cyclic factor of order four is the second
-- generator, adjusted by the first if necessary.

open import Cubical.Foundations.Prelude
open import Cubical.Data.Int.Base using (pos)
open import Cubical.Data.Fin.Base using (fzero; fone)
open import Cubical.Relation.Nullary using (¬_)
import Cubical.HITs.PropositionalTruncation as T
open import Cubical.Algebra.Group.Morphisms
open import Cubical.Algebra.Group.MorphismProperties
open import Cubical.Algebra.Group.ZAction using (_ℤ[_]·_; homPresℤ·)

private module TwoStepDetectedBasis where
  -- A complementary generator of order four can be determined
  -- without deciding the full extension in advance. Read doubles
  -- by their halves upstairs, then adjust one generator by the
  -- long generator if their fourth powers agree.
  open import Cubical.Data.Sum.Base using (inl; inr)
  open import Cubical.Data.Sigma using (_×_)
  import Cubical.Data.Empty as Empty
  open import Cubical.Algebra.Group.Base using (GroupStr; Group₀)
  import Cubical.Algebra.Group.Properties
  open import StemSeven.TorsionTransfer using (Comm; module Torsion)
  open import StemThree.FiniteFamilyBound using (Bound)
  open import StemThree.TwoPrimaryReadout using (multiply)
  open import ThreeByThree using (send; Period)
  open import ChosenCharts using (C; _⊕_)
  open import PeriodCharts using (period; along; both)
  open import FourthPowerDetection using (Model)
  import FourthPowerDetection as Test
  import FourthPowerLine as Line
  import TwoStepKernelBases as Bases
  open IsGroupHom

  module At {G B F : Group₀} (c : Comm G) (d : Comm B)
      (E : GroupHom G B) (e : GroupEquiv Model B)
      (r : GroupHom B (C 2)) (h : GroupHom B F) (two : (z : fst F) → Period 2 F z)
      (w : fst G) (tw : Period 2 G w) (last : ¬ isInKer r (fst E w)) (low : isInKer h (fst E w))
      (bound : Bound 64 (fst (Torsion.group G c 8)))
      (line : Line.In.Unique G)
      (x y : fst G) (tx : Period 8 G x) (live : ¬ Period 4 G x)
      (let D = compGroupHom (Torsion.scale G c 2) E)
      (a : T.∥ Σ[ u ∈ fst B ] (fst D x ≡ pos 4 ℤ[ B ]· u) × isInKer h u ∥₁)
      (b : T.∥ Σ[ v ∈ fst B ] (fst D y ≡ pos 4 ℤ[ B ]· v) × (¬ isInKer h v) ∥₁)
      where
    private
      module A = GroupStr (snd G)
      module V = GroupStr (snd B)
      module Z = GroupStr (snd F)
      m = pos 4 ℤ[ G ]· x
      P = Torsion.scale G c 4
      Q = Torsion.scale B d 4
      abstract
        eight : (u : fst B) → Period 8 B u
        eight = along 8 e (both {C 8} {C 8 ⊕ C 2} 8 (period 7 1)
          (both {C 8} {C 2} 8 (period 7 1) (period 1 4)))

        small : Period 4 B (fst E w)
        small = send {n = 4} E w (multiply G w 2 2 ∙ cong (pos 2 ℤ[ G ]·_) tw
          ∙ pres1 (snd (Torsion.scale G c 2)))

        order : Period 2 G m
        order = sym (multiply G x 2 4) ∙ tx

      module K = Test.With e r h two (fst E w) small last low using (vanishes)

      abstract
        zero : isInKer E m
        zero = T.rec (V.is-set _ _) (λ { (u , p , _) →
          cong (fst E) (multiply G x 2 2) ∙ homPresℤ· E _ (pos 2)
            ∙ cong (pos 2 ℤ[ B ]·_) p ∙ sym (multiply B u 2 4) ∙ eight u }) a

        nz : ¬ isInKer D y
        nz t = T.rec Empty.isProp⊥ (λ { (v , q , j) → j (K.vanishes v (sym q ∙ t)) }) b

        apart : ¬ (fst D y ≡ fst D x)
        apart t = T.rec2 Empty.isProp⊥ (λ { (u , p , i) (v , q , j) →
          let p₁ = pres· (snd Q) v (V.inv u)
                ∙ cong₂ V._·_ (sym q ∙ t ∙ p) (presinv (snd Q) u) ∙ V.·InvR _
          in j (sym (Z.·IdR _) ∙ cong (fst h v Z.·_)
            (sym (presinv (snd h) u ∙ cong Z.inv i ∙ Cubical.Algebra.Group.Properties.GroupTheory.inv1g F))
            ∙ sym (pres· (snd h) v (V.inv u)) ∙ K.vanishes _ p₁) }) a b

        choose : Σ[ v ∈ fst G ] Period 4 G v × (¬ isInKer D v)
        choose with line x y live
        ... | inl p = y , p , nz
        ... | inr p = (y A.· A.inv x) ,
          (pres· (snd P) y (A.inv x) ∙ cong₂ A._·_ p (presinv (snd P) x) ∙ A.·InvR _) ,
          λ t → apart (sym (V.·IdR _) ∙ cong (fst D y V.·_) (sym (V.·InvL (fst D x)))
            ∙ V.·Assoc _ _ _ ∙ cong (V._· fst D x)
              (cong (fst D y V.·_) (sym (presinv (snd D) x)) ∙ sym (pres· (snd D) y (A.inv x)) ∙ t)
            ∙ V.·IdL _)

    v = fst choose
    private
      module Basis = Bases.At {Z = B} c E r w tw last m order live zero bound using (module Tall)
      module Tall = Basis.Tall idGroupHom x v refl (fst (snd choose)) (snd (snd choose)) using (chart)

    chart : GroupEquiv Bases.Long (Torsion.group G c 8)
    chart = Tall.chart

    abstract
      first : fst (fst (fst chart) (fone , fzero , fzero)) ≡ w
      first = cong ((w A.· A.1g) A.·_) (A.·IdL A.1g) ∙ A.·IdR _ ∙ A.·IdR _

      second : fst (fst (fst chart) (fzero , fone , fzero)) ≡ v
      second = A.·IdL _ ∙ A.·IdR _ ∙ A.·IdR _

      third : fst (fst (fst chart) (fzero , fzero , fone)) ≡ x
      third = A.·IdL _ ∙ A.·IdL _ ∙ A.·IdR _

open import Cubical.Data.Sigma using (Σ≡Prop)
import Cubical.HITs.SetTruncation as ST
open import StemSeven.Cyclic120 using (module Chart)
open import MarkedSixth using (sixth-stem)
open import ThreeByThree using (Period)
open import EighteenBinaryBounds using (A; c)
open import EighteenMiddleColumns using (H₁₃; module Twelve)
open import EighteenTwelveDouble using (E₁₁; E₁₂; module J)
open import EighteenTwelveEta using (double)
open import EighteenTwelveBelow using (below)
open import EighteenElevenChoices using (Long; Binary)
open import EighteenElevenMono using (injective)
open import EighteenTenBound using (eleven)
import EighteenElevenSelection as X
import EighteenElevenSecond as Y
import EighteenTwelveLast as W
import EighteenRimIntegral as Rim
import EighteenTenElevenIntegral as Integral
import EighteenElevenXi as Xi
import EighteenElevenLambda as Lambda
import FourthPowerLine

open IsGroupHom

private
  abstract
    lift-product : Σ[ x ∈ fst (A 11) ] fst E₁₁ x ≡ W.w
    lift-product = T.rec (λ u v → Σ≡Prop (λ _ → ST.squash₂ _ _)
      (isInjective→isMono E₁₁ injective {fst u} {fst v} (snd u ∙ sym (snd v)))) (λ v → v)
      (J.exact W.w below)

product : fst (A 11)
product = fst lift-product

abstract
  suspends : fst E₁₁ product ≡ W.w
  suspends = snd lift-product

private
  abstract
    small : Period 2 (A 11) product
    small = injective _ (homPresℤ· E₁₁ product (pos 2)
      ∙ cong (pos 2 ℤ[ A 12 ]·_) suspends ∙ W.two)

    final : ¬ isInKer W.r (fst double product)
    final t = W.last (cong (fst (compGroupHom E₁₂ W.r)) (sym suspends) ∙ t)

    low : isInKer H₁₃ (fst double product)
    low = Twelve.suspends _

    line : FourthPowerLine.In.Unique (A 11)
    line = FourthPowerLine.from-second Integral.twenty-nine-eleven

module With (witness : Lambda.Marked) where
  private
    module Basis = TwoStepDetectedBasis.At (c 11) (c 13)
      double Rim.thirty-one-thirteen W.r H₁₃ (Chart.period 1 _ (sixth-stem 15))
      product small final low (eleven 3) line
      X.generator Y.generator (fst X.long) (snd X.long) Xi.half (Lambda.half witness)
      using (chart; first; second; third; v)

  second : fst (A 11)
  second = Basis.v

  binary : GroupEquiv Long Binary
  binary = Basis.chart

  twenty-nine-eleven : GroupEquiv Long (A 11)
  twenty-nine-eleven = compGroupEquiv binary Integral.eleven

  abstract
    on-two : fst (fst twenty-nine-eleven) (fone , fzero , fzero) ≡ product
    on-two = Basis.first

    on-four : fst (fst twenty-nine-eleven) (fzero , fone , fzero) ≡ second
    on-four = Basis.second

    on-eight : fst (fst twenty-nine-eleven) (fzero , fzero , fone) ≡ X.generator
    on-eight = Basis.third
