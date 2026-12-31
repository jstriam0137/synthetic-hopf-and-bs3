{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module EighteenTenMarked where

-- The first axis is detected by stable η, and the last by H₁₀.
-- The two tests separate all involutions from the midpoint of
-- the chosen order-eight Toda axis.

open import Cubical.Foundations.Prelude
import Cubical.HITs.PropositionalTruncation as T

private module EighteenTenCoordinates where
  -- Split C₂ ⊕ C₈ ⊕ C₂ by two tests on the involutions. The
  -- second test may be supplied merely, keeping the resulting
  -- equivalence independent of the choice of Hopf invariant.
  open import Cubical.Foundations.Equiv using (_≃_; compEquiv; idEquiv; invEquiv)
  open import Cubical.Data.Int.Base using (pos)
  open import Cubical.Data.Fin using (Fin; factorEquiv; fzero; fone)
  open import Cubical.Data.Sigma using (≃-×; _×_)
  open import Cubical.Relation.Nullary using (¬_)
  open import Cubical.Algebra.Group.Base using (GroupStr; Group₀)
  open import Cubical.Algebra.Group.Morphisms
  open import Cubical.Algebra.Group.MorphismProperties
  open import Cubical.Algebra.Group.ZAction using (_ℤ[_]·_)
  open import StemSeven.TorsionTransfer using (Comm; module Torsion)
  open import StemThree.FiniteFamilyBound using (Bound)
  open import ThreeByThree using (Period)
  open import PeriodCharts using (period; both)
  open import BinaryQuotientTest using (exchange)
  open import LongAxisComplement using (Model; K)
  open import ChosenCharts using (C; _⊕_)
  open import DetectedDyadicAxis using (module Axis; module Full; Faithful)
  open IsGroupHom

  private
    Base = C 2 ⊕ K
    e : Fin 32 ≃ fst Base
    e = compEquiv (invEquiv (factorEquiv {2} {16}))
      (≃-× (idEquiv _) (invEquiv (factorEquiv {2} {8})))

    abstract
      exponent : (x : fst Base) → Period 8 Base x
      exponent = both {C 2} {K} 8 (period 1 4)
        (both {C 2} {C 8} 8 (period 1 4) (period 7 1))

  module At {G Y Z : Group₀} (c : Comm G)
      (bound : Bound 32 (fst (Torsion.group G c 8)))
      (x b w : fst G) (eight : Period 8 G x) (long : ¬ Period 4 G x)
      (pair : Period 2 G b) (bit : Period 2 G w)
      (r : GroupHom G Y) (seen : ¬ isInKer r b) (low : isInKer r (pos 4 ℤ[ G ]· x))
      (detector : T.∥ Σ[ h ∈ GroupHom G Z ]
        isInKer h b × isInKer h (pos 4 ℤ[ G ]· x) × (¬ isInKer h w) ∥₁) where
    private
      module A = GroupStr (snd G)
      module V = GroupStr (snd Base)
      module X = Axis 4 6 refl {G} x eight
      module B = Axis 1 0 refl {G} b pair
      module W = Axis 1 0 refl {G} w bit
      module F = B.Add c X.f
      module D = W.Add c F.sum
      abstract
        left : Faithful F.sum
        left = F.detect r (λ p → seen (cong (fst r) (sym (A.·IdR b)) ∙ p))
          (X.invisible r low) (X.base long)

        all : Faithful D.sum
        all u p q = T.rec (V.is-set _ _) (λ { (h , i , j , k) →
          D.detect h (λ t → k (cong (fst h) (sym (A.·IdR w)) ∙ t))
            (F.vanishes h (cong (fst h) (A.·IdR b) ∙ i) (X.invisible h j)) left u p q }) detector

      module Result = Full {G} {Base} c 3 32 e exponent D.sum all bound

    chart : GroupEquiv Model (Torsion.group G c 8)
    chart = compGroupEquiv (exchange {K} {C 2}) Result.chart

    abstract
      first : fst (fst (fst chart) ((fone , fzero) , fzero)) ≡ b
      first = cong₂ A._·_ (pres1 (snd W.f))
        (cong₂ A._·_ (A.·IdR b) (pres1 (snd X.f)) ∙ A.·IdR _) ∙ A.·IdL _

      second : fst (fst (fst chart) ((fzero , fone) , fzero)) ≡ x
      second = cong₂ A._·_ (pres1 (snd W.f))
        (cong₂ A._·_ (pres1 (snd B.f)) (A.·IdR x) ∙ A.·IdL _) ∙ A.·IdL _

      third : fst (fst (fst chart) ((fzero , fzero) , fone)) ≡ w
      third = cong₂ A._·_ (A.·IdR w) (pres1 (snd F.sum)) ∙ A.·IdR _

private module EighteenTenEight where
  -- Suspend the bracket, with its sign, and multiply by two.
  -- The same ζ test used for ⟨σ₁₁,6ν₁₈,σ₂₁⟩ at its fourth
  -- multiple now detects the double. The right η reading then
  -- forces order eight one sphere below.
  open import Cubical.Foundations.Pointed
  open import Cubical.Data.Int.Base using (pos)
  open import Cubical.Data.Sigma using (_×_)
  open import Cubical.Relation.Nullary using (¬_)
  import Cubical.Data.Empty as Empty
  open import Cubical.HITs.Sn.Base using (S₊∙)
  import Cubical.HITs.SetTruncation as ST
  open import Cubical.Homotopy.Group.Base using (π'Gr; π'∘∙Hom)
  open import Cubical.Homotopy.Group.SuspensionMap using (suspMap)
  open import Cubical.Algebra.Group.Base using (GroupStr)
  open import Cubical.Algebra.Group.Properties using (module GroupTheory)
  open import Cubical.Algebra.Group.Morphisms
  open import Cubical.Algebra.Group.ZAction using (_ℤ[_]·_; homPresℤ·; rUnitℤ·)
  open import HigherStems.ScalarComposition using (degree; source-degree; target-degree)
  open import HigherStems.SuspendedDegree using (suspended-degree-class)
  open import HopfLiftDesuspension using (suspend-composite-at)
  open import SuspendedClasses using (normalize)
  open import StableStems.SeventhRange using () renaming (projection to σ)
  open import LowProducts using (η; η²; ν; η·η²)
  open import StemThree.TwoPrimaryReadout using (multiply)
  open import ThreeByThree using (send; Period)
  open import EighteenTenReading using (f; h; scale)
  open import EighteenTenSelection using (g; module Br; generator; marked)
  open import EighteenTenPeriod using (B; p)
  open import EighteenTenBinary using (large)
  open import EighteenTenFibre using (E₁₀)
  open import EighteenTenImage using (plane)
  import EighteenTenImage as Top
  open import Cubical.Foundations.Equiv using (invEq; retEq)
  open import Cubical.Data.Fin.Base using (fzero; fone; fzero≠fone)
  import Cubical.Data.Sum.Base
  open import Cubical.Data.Sigma using (Σ≡Prop)
  import EighteenElevenReading as R
  import EighteenZetaTest as Z
  import TodaOuterDegrees
  import TodaSuspension
  open ST using (∣_∣₂)
  open IsGroupHom

  private
    u = ν 13 ∘∙ degree 20 12
    module M = TodaOuterDegrees.At (σ 2) u (σ 12) (η 15) (η² 15) 2 1
    open M using (module Q)
    module X = GroupStr (snd Q.G)
    module W = GroupStr (snd (π'Gr 20 (S₊∙ 18)))

    abstract
      middle : ∣ u ∘∙ degree 20 1 ∣₂ ≡ ∣ η 15 ∘∙ η² 15 ∣₂
      middle = source-degree 20 1 u ∙ W.·IdR _
        ∙ source-degree 20 12 (ν 13) ∙ sym (η·η² 13)

      raised : (x : fst B) → Br.Member x → M.A.Member (X.inv (fst E₁₀ x))
      raised = TodaSuspension.Between.member-at f g h (σ 2) u (σ 12)
        (cong ∣_∣₂ (normalize 16 f))
        (cong ∣_∣₂ (normalize 19 g ∙ suspend-composite-at 19 19 (ν 12) (degree 19 12))
          ∙ cong (fst (π'∘∙Hom 20 (ν 13))) (suspended-degree-class 19 12))
        (cong ∣_∣₂ (normalize 26 h))

    module Test = M.With (target-degree (σ 1) 2 ∙ sym (source-degree 17 2 (σ 2)))
      (source-degree 27 1 (σ 12) ∙ sym (target-degree (σ 11) 1)) middle

    abstract
      separate : ¬ R.Test.Short R.long
      separate = T.rec Empty.isProp⊥ (Cubical.Data.Sum.Base.rec
        (λ p → fzero≠fone {k = 0} (cong fst (sym (retEq (fst plane) (fzero , fzero))
          ∙ cong (invEq (fst plane)) (pres1 (snd plane) ∙ sym
            (Σ≡Prop (λ _ → T.squash₁) (Top.first ∙ p))) ∙ retEq (fst plane) (fone , fzero))))
        (λ p → fzero≠fone {k = 0} (cong fst (sym (retEq (fst plane) (fzero , fone))
          ∙ cong (invEq (fst plane)) (Σ≡Prop (λ _ → T.squash₁) (Top.second ∙ sym p ∙ sym Top.first))
          ∙ retEq (fst plane) (fone , fzero)))))

      impossible : (y : fst Q.G) → isInKer R.Test.scale y → (t : fst Q.R) → ¬ Period 252 Q.R t →
        ¬ Q.Coset y (fst M.post t)
      impossible y h t r e = T.rec Empty.isProp⊥ (λ { (v , w , l) → separate
        (subst R.Test.Short (sym (cong (fst R.Test.scale) (sym l ∙ refl)
          ∙ pres· (snd R.Test.scale) _ _
          ∙ cong (fst R.Test.scale (fst Q.pre v) X.·_)
            (pres· (snd R.Test.scale) _ _ ∙ cong₂ X._·_ h (R.after w) ∙ X.·IdL _)
          ∙ X.·IdR _) ∙ R.read t r) (R.before v)) }) e

      live : (x : fst B) → Br.Member x → ¬ isInKer E₁₀ (fst p (fst scale x))
      live x m h = T.rec Empty.isProp⊥ (λ { (t , q , r) → impossible _
        (homPresℤ· R.Test.scale (X.inv (fst E₁₀ x)) (pos 2)
          ∙ cong (fst R.Test.twice) (presinv (snd R.Test.scale) (fst E₁₀ x))
          ∙ presinv (snd R.Test.twice) (fst R.Test.scale (fst E₁₀ x))
          ∙ cong X.inv (cong (fst R.Test.twice) (sym (homPresℤ· E₁₀ x (pos 63)))
            ∙ sym (homPresℤ· E₁₀ (fst scale x) (pos 2)) ∙ h)
          ∙ GroupTheory.inv1g Q.G) t r (Test.compare _ (raised x m)
            T.∣ GroupStr.inv (snd B) x , presinv (snd E₁₀) x ∙ sym (X.·IdR _) ∣₁ t q) }) Z.exists

  abstract
    order : ((x : fst B) → Period 24 B x) → Period 8 B generator
    order t = T.rec (ST.squash₂ _ _) (λ { (x , m , p) → subst (Period 8 B) p (sym (multiply B x 8 63) ∙ multiply B x 21 24 ∙ cong (pos 21 ℤ[ B ]·_) (t x) ∙ rUnitℤ· B (pos 21)) }) marked

    long : ((x : fst B) → Period 24 B x) → ¬ Period 4 B generator
    long a = large generator (order a) (λ k → T.rec Empty.isProp⊥
      (λ { (x , m , t) → live x m (cong (fst E₁₀) (cong (fst p) t) ∙ k) }) marked)

private module EighteenTenIntegral where
  -- The two short axes and the order-eight lift are complemented by
  -- the order-three triple Whitehead product.
  open import Cubical.Algebra.Group.Morphisms using (GroupEquiv)
  open import Cubical.Algebra.Group.MorphismProperties using (compGroupEquiv; idGroupEquiv)
  open import ChosenCharts using (C; _⊕_)
  open import EighteenTenElevenIntegral using (ten; Ten)
  open import EighteenBinaryBounds using (A)
  import EighteenTenBinary as B
  import StemSeven.CoprimeSplit as CRT

  Model = B.Model ⊕ C 3

  chart : GroupEquiv B.Model Ten → GroupEquiv Model (A 10)
  chart b = compGroupEquiv (CRT.product b idGroupEquiv) ten

  abstract
    twenty-eight-ten : T.∥ GroupEquiv Model (A 10) ∥₁
    twenty-eight-ten = T.map chart B.chart

open import Cubical.Data.Int.Base using (pos)
open import Cubical.Data.Sigma using (_×_)
open import Cubical.Relation.Nullary using (¬_)
open import Cubical.Algebra.Group.Morphisms
open import Cubical.Algebra.Group.ZAction using (_ℤ[_]·_)
open import StemThree.TwoPrimaryReadout using (multiply)
open import DyadicScale using (doubles)
open import EighteenNineBound using (B; D; d; E₉; module On)
open import EighteenNineImage using (b)
open import EighteenOctonionicCharts using (v)
open import EighteenTenBound using (upper)
open import EighteenTenBinary using (pair)
open import EighteenTenEta using (read; off; seen)
open import EighteenTenElevenIntegral using (twenty-four)
open import EighteenElevenFourth using (from-nine)
open import EighteenTenSelection using (generator)
open EighteenTenEight using (order; long)
import EighteenTenBit as Bit
module Integral = EighteenTenIntegral

import NineLetterFibre as N

private
  x = generator
  w = Bit.generator
  u = pos 2 ℤ[ B ]· x
  t = pos 4 ℤ[ B ]· x

  abstract
    low : isInKer read t
    low = cong (fst read) (multiply B x 2 2 ∙ sym (doubles B 1 u)) ∙ off u

    test : T.∥ Σ[ h ∈ GroupHom B D ] isInKer h b × isInKer h t × (¬ isInKer h w) ∥₁
    test = T.map2 (λ { (h , p) (a , l) → N.L.H h 26 ,
      On.Top.annihilate h p v ,
      cong (fst (N.L.H h 26)) (multiply B x 2 2 ∙ sym l) ∙ On.Top.annihilate h p a ,
      (λ e → Bit.separate (On.Exact.exact h p w e)) }) N.extension (from-nine u)

  module Result = EighteenTenCoordinates.At {G = B} {Z = D} d (upper 3)
    x b w (order twenty-four) (long twenty-four) pair Bit.order read seen low test

open Result public using (chart; first; second; third)

twenty-eight-ten : GroupEquiv Integral.Model B
twenty-eight-ten = Integral.chart chart
