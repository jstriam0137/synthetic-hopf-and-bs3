{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module EighteenElevenChoices where

-- The remaining extension is decided by the fourth multiples
-- of lifts of the two doubled order-eight generators on S¹³.
-- The central involution is the unique lift of W₁₂(120σ).

open import Cubical.Foundations.Prelude
open import Cubical.Data.Sum.Base using (_⊎_; inl; inr)
open import Cubical.Data.Int.Base using (pos)
open import Cubical.Relation.Nullary using (¬_)
import Cubical.HITs.PropositionalTruncation as T
open import Cubical.Algebra.Group.Morphisms
open import Cubical.Algebra.Group.MorphismProperties
open import Cubical.Algebra.Group.ZAction using (_ℤ[_]·_; homPresℤ·)
open import ChosenCharts using (C; _⊕_)
import TwoStepKernelCoordinates as Coordinates

private module TwoStepKernelLift where
  -- Transfer the binary chart test down an injective first step.
  open import Cubical.Algebra.Group.Base using (GroupStr; Group₀)
  open import StemSeven.TorsionTransfer using (Comm; module Torsion)
  open import ThreeByThree using (Period)
  open import StemThree.FiniteFamilyBound using (Bound)
  open import TwoStepKernelBases using (Long; Flat)
  open IsGroupHom

  Result : (G : Group₀) → Comm G → Type₀
  Result G c = GroupEquiv Flat (Torsion.group G c 8) ⊎ GroupEquiv Long (Torsion.group G c 8)

  module At {G B Z F L : Group₀} (c : Comm G) (f : GroupHom G B) (E : GroupHom B Z) (H : GroupHom B F)
      (injective : isInjective f)
      (suspends : (x : fst G) → isInKer H (fst f x))
      (exact : (x : fst B) → isInKer H x → isInIm f x)
      (joint : (x : fst B) → isInKer E x → isInKer H x → Period 2 B x)
      (r : GroupHom Z (C 2)) (v : fst B) (tv : Period 2 B v)
      (mark : ¬ isInKer r (fst E v)) (low : isInKer H v)
      (z : fst B) (tz : Period 2 B z) (nonzero : ¬ (z ≡ GroupStr.1g (snd B)))
      (killed : isInKer E z) (zero : isInKer H z)
      (classify : (x : fst B) → isInKer E x → Period 2 B x →
        T.∥ (x ≡ GroupStr.1g (snd B)) ⊎ (x ≡ z) ∥₁)
      (let double = compGroupHom f E)
      (descend : (x : fst Z) → isInIm double (pos 2 ℤ[ Z ]· x))
      (bound : Bound 64 (fst (Torsion.group G c 8)))
      (e : GroupEquiv (Coordinates.K ⊕ L) Z) where
    private
      module X = GroupStr (snd G)
      mono = isInjective→isMono f injective

      abstract
        reflect : (x : fst G) (y : fst B) → fst f x ≡ y → Period 2 B y → Period 2 G x
        reflect x y p t = injective _ (homPresℤ· f x (pos 2) ∙ cong (pos 2 ℤ[ B ]·_) p ∙ t)

      module With (m w : fst G) (p : fst f m ≡ z) (q : fst f w ≡ v) where
        abstract
          cases : (u : fst G) → isInKer double u → T.∥ (u ≡ X.1g) ⊎ (u ≡ m) ∥₁
          cases u t = T.map (λ where
            (inl a) → inl (injective u a)
            (inr a) → inr (mono (a ∙ sym p)))
            (classify (fst f u) t (joint _ t (suspends u)))

          live : ¬ (m ≡ X.1g)
          live t = nonzero (sym p ∙ cong (fst f) t ∙ pres1 (snd f))

          last : ¬ isInKer r (fst double w)
          last t = mark (cong (fst (compGroupHom E r)) (sym q) ∙ t)

        abstract
          chart : T.∥ Result G c ∥₁
          chart = Coordinates.At.chart {G} {Z} {L}
            c double r w (reflect w v q tv) last m (reflect m z p tz) live (cong (fst E) p ∙ killed)
            cases descend bound e

          flat : ((u : fst G) → ¬ (fst f (pos 4 ℤ[ G ]· u) ≡ z)) →
            T.∥ GroupEquiv Flat (Torsion.group G c 8) ∥₁
          flat avoid = Coordinates.At.flat {G} {Z} {L}
            c double r w (reflect w v q tv) last m (reflect m z p tz) live (cong (fst E) p ∙ killed)
            cases descend bound e (λ u h → avoid u (cong (fst f) h ∙ p))

    abstract
      alternatives : T.∥ Result G c ∥₁
      alternatives = T.rec2 T.squash₁ (λ { (m , p) (w , q) → With.chart m w p q })
        (exact z zero) (exact v low)

      flat : ((u : fst G) → ¬ (fst f (pos 4 ℤ[ G ]· u) ≡ z)) →
        T.∥ GroupEquiv Flat (Torsion.group G c 8) ∥₁
      flat avoid = T.rec2 T.squash₁ (λ { (m , p) (w , q) → With.flat m w p q avoid })
        (exact z zero) (exact v low)

  -- A disjoint alternative of propositions is itself a proposition.
  -- Thus the tag of the resulting cyclic decomposition needs no
  -- truncation, even when neither basis has been selected.
  open import Cubical.Data.Sum using (isProp⊎)
  open import Cubical.Foundations.Equiv using (invEq; retEq)
  open import Cubical.Data.Fin.Base using (fone; fzero)
  open import Cubical.Data.Nat.Properties using (znots)
  open import ThreeByThree using (send)
  open import TwoStepKernelBases using (module Test)
  import Cubical.Data.Empty as Empty

  module Decide {X : Group₀} where
    private
      u : fst Long
      u = fzero , fzero , fone

    Short = T.∥ GroupEquiv Flat X ∥₁
    Extended = T.∥ GroupEquiv Long X ∥₁

    abstract
      exclusive : Short → Extended → Empty.⊥
      exclusive = T.rec2 Empty.isProp⊥ (λ a b →
        znots (sym (cong (λ y → fst (snd (snd y))) (sym (retEq (fst b) (pos 4 ℤ[ Long ]· u))
          ∙ cong (invEq (fst b)) (homPresℤ· (GroupEquiv→GroupHom b) u (pos 4)
            ∙ Test.short {X} a (fst (fst b) u) ∙ sym (pres1 (snd b))) ∙ retEq (fst b) _))))

      decide : T.∥ GroupEquiv Flat X ⊎ GroupEquiv Long X ∥₁ → Short ⊎ Extended
      decide = T.rec (isProp⊎ T.squash₁ T.squash₁ exclusive)
        (λ where
          (inl a) → inl T.∣ a ∣₁
          (inr b) → inr T.∣ b ∣₁)

open import Cubical.Data.Nat.Properties using (znots)
open import Cubical.Data.Fin.Arithmetic using (+ₘ-comm)
open import Cubical.Algebra.Group.Base using (GroupStr)
open import StemSeven.TorsionTransfer using (module Torsion)
open import ThreeByThree using (send; Period)
open import HigherBinary using (module Stem18)
open import EighteenTwelveDouble using (A₁₂; A₁₃; E₁₁; E₁₂; H₁₂; module J)
open import EighteenTwelveEta using (double; descend)
open import EighteenBinaryBounds using (A; c; module Twelve; module Seventh)
open import EighteenRimCharts using (Lower; thirty-one-thirteen)
open import EighteenOrders using (twelve-mono)
open import EighteenAttachingOrders using (P₁₂)
open import EighteenElevenMono using (injective)
open import EighteenTenBound using (eleven)
open import TwoStepKernelBases public using (Flat; Long)
import StemThree.TwoPrimaryReadout
import EighteenTwelveLast as Last
import EighteenTwelveBelow
import EighteenTwelveJoint as Joint
import CyclicInvolutionLine
import DyadicSummand

open IsGroupHom

A₁₁ = A 11
Binary = Torsion.group A₁₁ (c 11) 8
Choice = TwoStepKernelLift.Result A₁₁ (c 11)

private
  module Bit = CyclicInvolutionLine.At {C 16} +ₘ-comm 15 8 idGroupEquiv refl using (involution; two)

  abstract
    nonzero : ¬ (Joint.m ≡ GroupStr.1g (snd A₁₂))
    nonzero t = znots (sym (cong fst (twelve-mono Bit.involution t)))

    period : Period 2 A₁₂ Joint.m
    period = send {n = 2} P₁₂ Bit.involution Bit.two

    killed : isInKer E₁₂ Joint.m
    killed = Twelve.Current.killed (fst Seventh.line Bit.involution)

  module With (e : GroupEquiv Lower A₁₃) where
    e' : GroupEquiv (Coordinates.K ⊕ Stem18.L) A₁₃
    e' = compGroupEquiv (DyadicSummand.associate {C 8} {C 8 ⊕ C 2} {Stem18.L}) e

    module Axis = TwoStepKernelLift.At {A₁₁} {A₁₂} {A₁₃} {J.Z} {Stem18.L}
      (c 11) E₁₁ E₁₂ H₁₂ injective J.suspends J.exact Joint.joint
      Last.r Last.w Last.two Last.last EighteenTwelveBelow.below
      Joint.m period nonzero killed Joint.zero Joint.cases descend (eleven 3) e'

abstract
  alternatives : T.∥ Choice ∥₁
  alternatives = T.rec T.squash₁ With.Axis.alternatives thirty-one-thirteen

open import Cubical.Data.Nat using (ℕ; _^_)
open import DyadicScale using (doubles)
open import TwoStepKernelBases using (module Test)
import BinaryPairChart
import Cubical.Data.Empty as Empty
import Cubical.HITs.SetTruncation as ST

abstract
  reduce : (k : ℕ) (x : fst A₁₁) → Period (2 ^ k) A₁₁ x → Period 8 A₁₁ x
  reduce k x t = T.rec (ST.squash₂ _ _)
    (λ z → BinaryPairChart.Full.exponent (c 11) 3 64 eleven (Test.size {Binary} z)
      (x , T.∣ k , doubles A₁₁ k x ∙ t ∣₁)) alternatives

  detects : (x : fst A₁₁) → Period 8 A₁₁ x → ¬ Period 4 A₁₁ x → T.∥ GroupEquiv Long Binary ∥₁
  detects x p t = T.map (λ where
    (inl a) → Empty.rec (t (cong fst (Test.short {Binary} a (x , p))))
    (inr b) → b) alternatives

  classification : T.∥ GroupEquiv Flat Binary ∥₁ ⊎ T.∥ GroupEquiv Long Binary ∥₁
  classification = TwoStepKernelLift.Decide.decide {Binary} alternatives

  flat : ((u : fst A₁₁) → ¬ (fst E₁₁ (pos 4 ℤ[ A₁₁ ]· u) ≡ Joint.m)) →
    T.∥ GroupEquiv Flat Binary ∥₁
  flat avoid = T.rec T.squash₁ (λ e → With.Axis.flat e avoid) thirty-one-thirteen

  long : (u : fst A₁₁) → fst E₁₁ (pos 4 ℤ[ A₁₁ ]· u) ≡ Joint.m → T.∥ GroupEquiv Long Binary ∥₁
  long u t = detects u eight (λ q → nonzero (sym t ∙ cong (fst E₁₁) q ∙ pres1 (snd E₁₁)))
    where
    eight : Period 8 A₁₁ u
    eight = injective _ (cong (fst E₁₁) (StemThree.TwoPrimaryReadout.multiply A₁₁ u 2 4)
      ∙ homPresℤ· E₁₁ _ (pos 2) ∙ cong (pos 2 ℤ[ A₁₂ ]·_) t ∙ period)
