{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module EighteenElevenReading where

-- Multiplication by σ₁₁ on the eleventh stem reads precisely
-- the long axis in the image of the ninth sphere. On the other
-- side, precomposition by σ₂₂ factors through the seventh sphere.

open import Cubical.Foundations.Prelude
open import Cubical.Data.Int.Base using (pos)
open import Cubical.Algebra.Group.Morphisms

private module CyclicLongExtension where
  -- When the fourth multiple meets a marked involution up to a
  -- different axis and an odd-period correction, the given class
  -- supplies an element of exact order eight.
  open import Cubical.Data.Sum.Base as Sum using (_⊎_)
  open import Cubical.Data.Sigma using (_×_)
  open import Cubical.Relation.Nullary using (¬_)
  import Cubical.Data.Empty
  import Cubical.HITs.PropositionalTruncation as T
  open import Cubical.Algebra.Group.Base using (GroupStr; Group₀)
  open import Cubical.Algebra.Group.ZAction using (_ℤ[_]·_; homPresℤ·; rUnitℤ·)
  open import StemSeven.TorsionTransfer using (Comm; module Torsion)
  open import StemThree.TwoPrimaryReadout using (multiply)
  open import ThreeByThree using (send; Period)
  open IsGroupHom

  module At {G : Group₀} (c : Comm G) (a b : fst G)
      (live : ¬ a ≡ GroupStr.1g (snd G)) (separate : ¬ a ≡ b)
      (first : Period 2 G a) (second : Period 2 G b) where
    private module A = GroupStr (snd G)
    scale = Torsion.scale G c 63
    twice = Torsion.scale G c 2
    Short : fst G → Type
    Short v = T.∥ (v ≡ A.1g) ⊎ (v ≡ b) ∥₁

    private
      abstract
        hit : (y : fst G) → Short y → Period 2 G y
        hit y = T.rec (A.is-set _ _) (Sum.rec
          (λ p → cong (fst twice) p ∙ pres1 (snd twice))
          (λ p → cong (fst twice) p ∙ second))

        out : (y : fst G) → Short y → ¬ a ≡ y
        out y s p = T.rec Cubical.Data.Empty.isProp⊥ (Sum.rec (λ q → live (p ∙ q)) (λ q → separate (p ∙ q))) s

        settle : (x y : fst G) → Short y → y A.· (pos 4 ℤ[ G ]· x) ≡ a →
          Period 8 G x × (¬ Period 4 G x)
        settle x y s p =
          (multiply G x 2 4 ∙ sym (A.·IdL _) ∙ cong (A._· fst twice (pos 4 ℤ[ G ]· x)) (sym (hit y s))
            ∙ sym (pres· (snd twice) y (pos 4 ℤ[ G ]· x)) ∙ cong (fst twice) p ∙ first) ,
          λ eq → out y s (sym p ∙ cong (y A.·_) eq ∙ A.·IdR _)

    abstract
      read : (x u v z : fst G) → u A.· ((pos 4 ℤ[ G ]· x) A.· v) ≡ z →
        Short (fst scale u) → Period 63 G v → fst scale z ≡ a →
        Period 8 G (fst scale x) × (¬ Period 4 G (fst scale x))
      read x u v z p s q r = settle (fst scale x) (fst scale u) s
        (cong (fst scale u A.·_) (sym (homPresℤ· scale x (pos 4)) ∙ sym (A.·IdR _)
          ∙ cong (fst scale (pos 4 ℤ[ G ]· x) A.·_) (sym q)
          ∙ sym (pres· (snd scale) (pos 4 ℤ[ G ]· x) v))
         ∙ sym (pres· (snd scale) u _) ∙ cong (fst scale) p ∙ r)

private module EighteenSeventhFourth where
  -- E⁴ kills the order-eight axis. The other axis maps to
  -- the second element of the marked plane on S¹¹.
  open import Cubical.Foundations.Equiv using (invEq)
  open import Cubical.Data.Sum.Base using (_⊎_; inl; inr)
  open import Cubical.Data.Fin.Base using (Fin)
  open import Cubical.Homotopy.Group.Base using (1π')
  open import Cubical.Algebra.Group.Base using (GroupStr)
  open import Cubical.Algebra.Group.MorphismProperties using (makeIsGroupHom; compGroupHom)
  open import Cubical.Algebra.Group.ZAction using (_ℤ[_]·_; homPresℤ·)
  open import EighteenBinaryBounds using (A)
  open import EighteenNineBound using (E₉)
  open import EighteenNineImage using (a; b)
  open import EighteenTenFibre using (E₁₀)
  open import EighteenTenAttachment using (suspends)
  open import EighteenOctonionicCharts using (doubling; z; module Seven)
  open import EighteenOctonion using (generator)
  open import SuspensionComposition using (iterate)
  open import ThreeByThree using (Period)
  import CyclicAxes

  E⁴ = iterate 24 6 4
  private
    module M = CyclicAxes.With 6 0 Seven.chart using (module Map)
    module G = GroupStr (snd (A 11))
    i : GroupHom Seven.A.group (A 7)
    i = fst , makeIsGroupHom (λ _ _ → refl)
    project = compGroupHom i E⁴
    short = fst E₁₀ b
    module R = M.Map project using (second)

    choose : (i : Fin 2) → (v : fst (A 11)) → v ≡ pos (fst i) ℤ[ A 11 ]· short →
      (v ≡ G.1g) ⊎ (v ≡ short)
    choose (0 , _) _ t = inl t
    choose (1 , _) _ t = inr (t ∙ G.·IdR _)
    choose (2 , ()) _ _

  abstract
    killed : isInKer E⁴ generator
    killed = cong (fst E₁₀) (cong (fst E₉) (sym doubling) ∙ homPresℤ· E₉ z (pos 2)) ∙ suspends

    cover : (x : fst (A 7)) → Period 8 (A 7) x →
      (fst E⁴ x ≡ 1π' 29) ⊎ (fst E⁴ x ≡ fst E₁₀ b)
    cover x t = choose (snd (invEq (fst Seven.chart) (x , t))) _ (R.second
      (cong (fst E⁴) Seven.first ∙ killed) (cong (fst E⁴) Seven.second) (x , t))

open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Equiv using (invEq; retEq)
open import Cubical.Data.Fin.Base using (fzero; fone; fzero≠fone)
import Cubical.Data.Sum.Base
import StemSeven.EtaPre as Pre
open import DyadicScale using (doubles)
open import Cubical.Data.Sigma using (Σ≡Prop)
open import Cubical.Relation.Nullary using (¬_)
import Cubical.HITs.Susp
open import Cubical.HITs.Sn.Base using (S₊∙)
import Cubical.HITs.SetTruncation as ST
import Cubical.HITs.PropositionalTruncation as T
open import Cubical.Homotopy.Group.Base using (π'Gr; 1π')
open import Cubical.Algebra.Group.Base using (GroupStr)
open import Cubical.Algebra.Group.MorphismProperties
open import Cubical.Algebra.Group.ZAction using (_ℤ[_]·_; homPresℤ·)
open import HigherStems.ScalarComposition using (source-degree)
open import StemSeven.Cyclic120 using (module Chart)
open import StemThree.TwoPrimaryReadout using (multiply)
open import ThreeByThree using (send; Period)
open import PeriodCharts using (along; both; period)
open import StableStems.SeventhRange using () renaming (projection to σ)
open import StableStems.Range using (module Stem)
open import StablePrecomposition using (module StableRight)
open import SuspensionComposition using (iterate; module Post)
open import SuspensionThrough using (split)
open import ZetaImage using (onto-five-eleven)
open import ChosenCharts using (C; module All)
open import RimProjection using (complete)
open import EighteenBinaryBounds using (A; c)
open import EighteenNineBound using (E₉)
import EighteenSevenEta as S
open import EighteenOctonion using (ζ₁₅)
open import EighteenEightBound using (U; module U₈)
open import EighteenNineImage as Image using (a; b)
open import EighteenTenFibre using (E₁₀)
open import EighteenTenAttachment using (suspends)
open import EighteenTenImage as Top using (plane)
open import EighteenElevenShuffle using (module Q; f; h; post)
open EighteenSeventhFourth using (E⁴; cover)
import IndexedSuspensions as I
import RightSuspension
import CyclicLongReading

import HopfWitnesses as W
open IsGroupHom
open ST using (∣_∣₂)

long = fst E₁₀ a
short = fst E₁₀ b
private
  module X = GroupStr (snd Q.G)
  e = compGroupEquiv (Stem.step 11 2)
    (compGroupEquiv (Stem.step 11 3) (Stem.step 11 4))

  abstract
    live : ¬ long ≡ X.1g
    live p = fzero≠fone {k = 0} (cong fst (sym (retEq (fst plane) (fzero , fzero))
      ∙ cong (invEq (fst plane)) (pres1 (snd plane) ∙ sym
        (Σ≡Prop (λ _ → T.squash₁) (Top.first ∙ p))) ∙ retEq (fst plane) (fone , fzero)))

    separate : ¬ long ≡ short
    separate p = fzero≠fone {k = 0} (cong fst (sym (retEq (fst plane) (fzero , fone))
      ∙ cong (invEq (fst plane)) (Σ≡Prop (λ _ → T.squash₁) (Top.second ∙ sym p ∙ sym Top.first))
      ∙ retEq (fst plane) (fone , fzero)))

    first : Period 2 Q.G long
    first = sym (homPresℤ· E₁₀ a (pos 2)) ∙ suspends

    second : Period 2 Q.G short
    second = send {n = 2} E₁₀ b (send {n = 2} E₉ _ (send {n = 2} S.double S.y S.two))

    actual : long ≡ fst post (fst (fst e) ζ₁₅)
    actual = Post.natural 25 14 7 W.σ 3 ζ₁₅

module Test = CyclicLongExtension.At (c 11) long short live separate first second
private
  module Line = CyclicLongReading.At e U₈.line U₈.cover (Chart.period 503 U (All.eleven complete 2))
    post (subst (Period 2 Q.G) actual first) using (involutive; read)

  abstract
    twice : (x : fst Q.R) → fst Q.post x ≡ pos 2 ℤ[ Q.G ]· fst post x
    twice = ST.elim (λ _ → ST.isSetPathImplicit) λ u →
      let pre = StableRight.precompose 11 5 u (S₊∙ 11)
      in cong (fst pre) (source-degree 17 2 f) ∙ homPresℤ· pre ∣ f ∣₂ (pos 2)

  Z = π'Gr 17 (S₊∙ 7)
  up = iterate 17 6 4
  module R = RightSuspension.Along 16 23 6 (σ 8) using (by; natural)
  abstract
    down : isSurjective up
    down x = T.map (λ { (v , t) → fst (iterate 15 4 2) v ,
      sym (I.Classes.unpack 21 10 (fst (iterate 15 4 6) v)
        (fst up (fst (iterate 15 4 2) v)) (split 15 4 2 4 v)) ∙ t }) (onto-five-eleven x)

    small : (v : fst Z) → Period 504 Z v
    small = along 504 (All.eighteen-seven complete)
      (both {C 2} {C 504} 504 (period 1 252) (period 503 1))

abstract
  read : (x : fst Q.R) → ¬ Period 252 Q.R x → fst Test.scale (fst post x) ≡ long
  read x t = Line.read x t ∙ sym actual

  after : (x : fst Q.R) → Period 63 Q.G (fst Q.post x)
  after x = cong (fst Test.scale) (twice x)
    ∙ homPresℤ· Test.scale (fst post x) (pos 2) ∙ Line.involutive x

  before : (x : fst Q.L) → Test.Short (fst Test.scale (fst Q.pre x))
  before x = T.map (λ { (v , p) →
    let y = pos 63 ℤ[ Z ]· v
        t = send {n = 8} R.by y (sym (multiply Z v 8 63) ∙ small v)
    in subst (λ u → (u ≡ X.1g) Cubical.Data.Sum.Base.⊎ (u ≡ short))
      (R.natural 4 y ∙ cong (fst Q.pre) (homPresℤ· up v (pos 63)
        ∙ cong (pos 63 ℤ[ Q.L ]·_) p) ∙ homPresℤ· Q.pre x (pos 63))
      (cover (fst R.by y) t) }) (down x)

  before-twice : (x : fst Q.L) → isInKer Test.scale
    (ST.map (_∘∙ Cubical.HITs.Susp.suspFun∙ (fst h)) (GroupStr._·_ (snd Q.L) x x))
  before-twice x =
    let y = fst Test.scale (fst Q.pre x) in cong (fst Test.scale)
      (cong (λ u → ST.map (_∘∙ u) (GroupStr._·_ (snd Q.L) x x)) (Pre.With.to-normal h)
        ∙ pres· (snd Q.pre) x x) ∙ pres· (snd Test.scale) (fst Q.pre x) (fst Q.pre x)
      ∙ doubles Q.G 1 y ∙ T.rec (X.is-set _ _) (Cubical.Data.Sum.Base.rec
        (λ p → cong (fst Test.twice) p ∙ pres1 (snd Test.twice))
        (λ p → cong (fst Test.twice) p ∙ second)) (before x)

  after-twice : (x : fst Q.R) → isInKer Test.scale (fst post (GroupStr._·_ (snd Q.R) x x))
  after-twice x = cong (fst Test.scale)
    (pres· (snd post) x x ∙ doubles Q.G 1 (fst post x) ∙ sym (twice x)) ∙ after x
