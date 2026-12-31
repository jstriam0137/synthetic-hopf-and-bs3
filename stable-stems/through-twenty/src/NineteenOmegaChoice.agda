{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality #-}
module NineteenOmegaChoice where

-- An order-two lift on S¹² of the nonzero coset modulo ση.
-- The same marked class from stem 12 gives the ση-axis via σ.

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.HITs.Sn.Base using (S₊∙)
open import Cubical.Algebra.Group.Morphisms

private module EpsilonChoice where
  -- The two values of ⟨f,2,ν²⟩ are distinguished by the James
  -- invariant. Normalize its value to ν̄. Neither a representative
  -- of f nor either nullhomotopy has to be chosen.

  import Cubical.HITs.PropositionalTruncation as T

  private module EpsilonPeriod where
    -- The shuffle gives 2x in f·π₂₉(S²²). Detection on the ησ line
    -- rules out every nonzero value there, since the Hopf target has exponent 2.
    open import Cubical.Foundations.Equiv using (invEq; secEq; retEq)
    open import Cubical.Data.Int.Base using (pos)
    import Cubical.HITs.SetTruncation as ST
    open import Cubical.Homotopy.Connected using (isConnected)
    open import Cubical.Homotopy.Group.Base using (π'Gr; π'∘∙Hom; 1π')
    open import Cubical.Algebra.Group.MorphismProperties
    open import Cubical.Algebra.Group.ZAction using (_ℤ[_]·_; homPresℤ·)
    open import HigherStems.ScalarComposition using (source-degree; target-degree)
    open import StemSeven.Cyclic120 using (module Chart)
    open import MarkedSixth using (sixth-stem)
    open import LowProducts using (η; ν; module StableRight)
    open import ThreeByThree using (Period)
    open import EpsilonLine
    open import EpsilonPreimage using (d; v; h; ν²)
    import TodaPeriodTest
    open ST using (∣_∣₂)
    open IsGroupHom

    private
      pre = StableRight.precompose 3 20 h (S₊∙ 22)
      abstract
        square : Period 2 (π'Gr 27 (S₊∙ 22)) ∣ ν² ∣₂
        square = Chart.period 1 _ (sixth-stem 14) ∣ ν² ∣₂

        tail : ∣ d ∘∙ ν² ∣₂ ≡ 1π' 28
        tail = cong ∣_∣₂ (sym (∘∙-assoc d v h)) ∙ cong (fst pre) (target-degree (ν 16) 2)
          ∙ homPresℤ· pre ∣ v ∣₂ (pos 2) ∙ square

    module At {X Y : Pointed₀} (c : isConnected 3 (typ X))
      (r : S₊∙ 21 →∙ Y) (e : GroupEquiv D (π'Gr 28 Y))
      (agrees : (x : fst D) → fst (π'∘∙Hom 28 r) x ≡ fst (fst e) x)
      (two : (z : fst D) → Period 2 D z)
      (b : X →∙ Y) (f : S₊∙ 22 →∙ X)
      (order : Period 2 (π'Gr 21 X) ∣ f ∣₂)
      (lift : ∣ b ∘∙ f ∣₂ ≡ ∣ r ∘∙ η 18 ∣₂) where
      module A = TodaPeriodTest.At f d ν² 2 c square
      module B = A.L.K
      module F = Along f order
      post = π'∘∙Hom 28 b
      read = compGroupHom post (GroupEquiv→GroupHom (invGroupEquiv e))
      abstract
        exists : T.∥ B.Candidate ∥₁
        exists = B.from-null-classes (source-degree 21 2 f ∙ order) tail

        agrees-on-image : (x : fst R) → fst read (fst F.post x) ≡ fst by-η x
        agrees-on-image = ST.elim (λ _ → ST.isSetPathImplicit) λ u →
          cong (invEq (fst e)) (cong ∣_∣₂ (sym (∘∙-assoc b f u))
            ∙ cong (ST.map (_∘∙ u)) lift ∙ cong ∣_∣₂ (∘∙-assoc r (η 18) u)
            ∙ agrees (fst by-η ∣ u ∣₂)) ∙ retEq (fst e) _

        twice : (x : fst F.G) → B.Member x → Period 2 F.G x
        twice x m = A.detect read (λ t p → F.faithful t (sym (agrees-on-image t) ∙ p))
          x m (two (fst read x))

  private module TodaFaithfulImage where
    -- A homomorphism distinguishes all members of a bracket if
    -- it detects one translation and the other vanishes. A prescribed
    -- reading can then be imposed by translating any candidate.
    open import Cubical.Data.Nat.Base using (ℕ; suc)
    open import Cubical.Data.Sigma using (_×_)
    open import Cubical.Algebra.Group.Base using (Group₀; GroupStr)
    open import Cubical.Algebra.Group.Properties using (module GroupTheory)
    import TodaCoset
    open IsGroupHom

    module At {m n : ℕ} {C D : Pointed₀} (f : C →∙ D) (g : S₊∙ (suc n) →∙ C)
      (h : S₊∙ (suc m) →∙ S₊∙ (suc n)) where
      module A = TodaCoset.For f g h
      open A.B.K using (Member)
      module Read {W : Group₀} (q : GroupHom A.G W)
        (zero : (t : fst A.L) → isInKer A.pre t)
        (faithful : (t : fst A.R) → isInKer q (fst A.post t) → isInKer A.post t) where
        module X = GroupStr (snd A.G)
        module Y = GroupStr (snd W)
        private
          abstract
            value : (x : fst A.G) (t : fst A.L) (u : fst A.R) →
              A.sum x t u ≡ x X.· fst A.post u
            value x t u = cong (X._· (x X.· fst A.post u)) (zero t) ∙ X.·IdL _

        abstract
          same : (x y : fst A.G) → Member x → Member y → fst q x ≡ fst q y → x ≡ y
          same x y p r e = T.rec (X.is-set x y) (λ { (t , u , d) →
            let a = sym (value x t u) ∙ d
                b = GroupTheory.·CancelL W (fst q x)
                  (sym (pres· (snd q) x (fst A.post u)) ∙ cong (fst q) a ∙ sym e ∙ sym (Y.·IdR _))
            in sym (X.·IdR x) ∙ cong (x X.·_) (sym (faithful u b)) ∙ a })
            (A.difference (x , p) (y , r))

          move : (x : fst A.G) → Member x → (z : fst W) → (u : fst A.R) →
            fst q x Y.· fst q (fst A.post u) ≡ z →
            Σ[ y ∈ fst A.G ] Member y × (fst q y ≡ z)
          move x p z u b = A.sum x unit u , A.translate (x , p) unit u ,
            cong (fst q) (value x unit u) ∙ pres· (snd q) x (fst A.post u) ∙ b
            where
            unit : fst A.L
            unit = GroupStr.1g (snd A.L)

  open import Cubical.Foundations.Equiv using (invEq; secEq)
  import KleinSection
  open import Cubical.Data.Sigma using (_×_; Σ≡Prop)
  open import Cubical.Foundations.HLevels using (isProp×)
  import Cubical.HITs.SetTruncation as ST
  open import Cubical.Algebra.Group.Base using (GroupStr)
  open import Cubical.Algebra.Group.MorphismProperties
  open import StableStems.SeventhRange using () renaming (projection to σ)
  open import ThreeByThree using (send; Period)
  open import EighthClassification using (eighth-stem; e₁; Klein; eighth-stem-at-second)
  open import EpsilonLine
  open import EpsilonPreimage using (d; ν²)
  open import Cubical.Homotopy.Group.Base using (π'Gr; π'∘∙Hom)
  open import Cubical.Homotopy.Connected using (isConnected)
  open import LowProducts using (η; module StableRight)
  open import RelativeMultiple using (Killed)
  import StemSeven.EtaPre as Pre

  import EpsilonPreimage

  import HigherStems.Toda as Toda
  import HigherStems.TodaNullVariation as Variation
  open ST using (∣_∣₂)
  open IsGroupHom

  chart = eighth-stem 11
  target = fst (fst chart) e₁
  private
    module A = GroupStr (snd D)

    module Normalize = KleinSection.Normalize chart test by-η ∣ σ 13 ∣₂
      (bit ∙ sym (eighth-stem-at-second 11)) (cong (fst test) (eighth-stem-at-second 11) ∙ vanishes)
    open Normalize using (adjust)

  module At {X Y : Pointed₀} (c : isConnected 3 (typ X))
    (r : S₊∙ 21 →∙ Y) (e : GroupEquiv D (π'Gr 28 Y))
    (agrees : (x : fst D) → fst (π'∘∙Hom 28 r) x ≡ fst (fst e) x)
    (small : isContr (fst (π'Gr 25 Y))) (two : Killed 2 D)
    (b : X →∙ Y) (f : fst (π'Gr 21 X))
    (twice : Period 2 (π'Gr 21 X) f)
    (image : fst (π'∘∙Hom 21 b) f ≡ ∣ r ∘∙ η 18 ∣₂)
    (zero : (x : fst (π'Gr 22 X)) → isInKer (Pre.With.At.by ν² X) x) where
    G = π'Gr 28 X
    q = compGroupHom (π'∘∙Hom 28 b) (GroupEquiv→GroupHom (invGroupEquiv e))
    pre = StableRight.precompose 7 13 (σ 13) X
    module Z = GroupStr (snd G)
    module Rim = EpsilonPreimage.Rim r e agrees small
    private
      abstract
        representatives : T.∥ Σ[ g ∈ (S₊∙ 22 →∙ X) ] ∣ g ∣₂ ≡ f ∥₁
        representatives = ST.elim {B = λ x → T.∥ Σ[ g ∈ (S₊∙ 22 →∙ X) ] ∣ g ∣₂ ≡ x ∥₁}
          (λ _ → isProp→isSet T.squash₁) (λ g → T.∣ g , refl ∣₁) f
    Marked : fst G → Type₀
    Marked x = T.∥ Σ[ g ∈ (S₊∙ 22 →∙ X) ] (∣ g ∣₂ ≡ f) × Toda.Bracket.Member g d ν² x ∥₁
    Pick = Σ[ x ∈ fst G ] Marked x × (fst q x ≡ target)

    private
      module Choose (g : S₊∙ 22 →∙ X) (p : ∣ g ∣₂ ≡ f) where
        module J = EpsilonPeriod.At c r e agrees two b g
          (subst (Period 2 (π'Gr 21 X)) (sym p) twice) (cong (fst (π'∘∙Hom 21 b)) p ∙ image)
        module B = Rim.Lifted b g (cong (fst (π'∘∙Hom 21 b)) p ∙ image)
        module Select = TodaFaithfulImage.At.Read g d ν² q zero
          (λ t a → J.F.faithful t (sym (J.agrees-on-image t) ∙ a))

        abstract
          twice-all : (x : fst G) → J.B.Member x → Period 2 G x
          twice-all = J.twice

          read-y : fst q (fst pre f) ≡ Bit.class
          read-y = cong (λ z → fst q (fst pre z)) (sym p) ∙ J.agrees-on-image ∣ σ 13 ∣₂ ∙ bit

          obtain : T.∥ Pick ∥₁
          obtain = T.map (λ { (x , m) →
            let u , a = adjust (fst q x) (B.detected x m)
                y , n , z = Select.move x m target u (cong (fst q x A.·_) (J.agrees-on-image u) ∙ a)
            in y , T.∣ g , p , n ∣₁ , z }) J.exists

      abstract
        unique : isProp Pick
        unique (x , s , v) (y , t , w) = Σ≡Prop (λ z → isProp× T.squash₁ (A.is-set _ _))
          (T.rec2 (Z.is-set x y) (λ { (g , p , a) (h , r , b) →
            Choose.Select.same g p x y a (Variation.SameLeftClass.member h g d ν² (r ∙ sym p) y b)
              (v ∙ sym w) }) s t)

        chosen : Pick
        chosen = T.rec unique (λ { (g , p) → T.rec unique (λ z → z) (Choose.obtain g p) }) representatives

    x = fst chosen
    y = fst pre f

    abstract
      member : Marked x
      member = fst (snd chosen)

      all : (z : fst G) → Marked z → Period 2 G z
      all z = T.rec (Z.is-set _ _) (λ { (g , p , t) → Choose.twice-all g p z t })

      order : Period 2 G x
      order = all x member

      invariant : fst q x ≡ target
      invariant = snd (snd chosen)

      axis-order : Period 2 G y
      axis-order = send {n = 2} pre f twice

      axis-image : fst q y ≡ Bit.class
      axis-image = T.rec (A.is-set _ _) (λ { (g , p) → Choose.read-y g p }) representatives

private module NineteenOmegaVariation where
  -- The first ambiguity of ⟨f,2,ν²⟩ vanishes. The two binary axes
  -- in π₂₅(S¹²) end in η, and the remaining summand is odd.
  open import Cubical.Foundations.Equiv using (invEq; secEq)
  open import Cubical.Data.Int.Base using (pos)
  open import Cubical.Data.Fin.Base using (Fin; fzero; fone)
  open import Cubical.Data.Unit using (tt)
  import Cubical.HITs.SetTruncation as ST
  open import Cubical.Homotopy.Group.Base using (π'Gr; π'∘∙Hom; 1π')
  open import Cubical.Homotopy.Group.SuspensionMap using (suspMap)
  open import Cubical.Algebra.Group.Base using (GroupStr)
  open import Cubical.Algebra.Group.MorphismProperties
  open import Cubical.Algebra.Group.ZAction using (_ℤ[_]·_; homPresℤ·; rUnitℤ·)
  open import StableStems.Vanishing using (fourth-stem)
  open import StemSeven.Cyclic120 using (module Chart)
  open import MarkedSixth using (sixth-stem)
  open import ThirteenJames using (E₁₁)
  open import HopfLiftDesuspension using (suspend-composite-at)
  open import LowProducts using (η; ν; module StableRight)
  open import MuProduct using (module Right)
  open import PeriodCharts using (period)
  open import ThreeByThree using (send; Period)
  open import ChosenCharts using (C; _⊕_)
  open import ThirteenUpperCharts using (module OnTwelve)
  open import NineteenLoopOmega using (X; module Early; module U)
  open import EpsilonPreimage using (ν²)
  import ThirteenColumns
  import JamesLoopChart
  import StemSeven.EtaPre as Pre
  open ST using (∣_∣₂)
  open IsGroupHom

  L = π'Gr 22 X
  G = π'Gr 28 X
  pre = Pre.With.At.by ν² X
  private
    module A = GroupStr (snd G)
    module J = JamesLoopChart.Right 9 20 (8 , refl) (7 , refl) (η 18) (7 , refl) (6 , refl)
    module H = GroupStr (snd ((C 3 ⊕ C 2) ⊕ C 2))
    chart = compGroupEquiv OnTwelve.chart J.B.under
    eval = compGroupHom (GroupEquiv→GroupHom chart) pre
    by-η = Right.by-η X 19
    last = StableRight.precompose 3 21 (ν 21) (S₊∙ 22)

    abstract
      null : ∣ η 19 ∘∙ suspMap 27 ν² ∣₂ ≡ 1π' 29
      null = cong ∣_∣₂ (cong (η 19 ∘∙_) (suspend-composite-at 24 27 (ν 17) (ν 20))
        ∙ sym (∘∙-assoc (η 19) (ν 18) (ν 21)))
        ∙ cong (fst last) (isContr→isProp (fourth-stem 16) ∣ η 19 ∘∙ ν 18 ∣₂ (1π' 26))
        ∙ pres1 (snd last)

      tail : (x : fst (π'Gr 21 X)) → isInKer pre (fst by-η x)
      tail = ST.elim (λ _ → ST.isSetPathImplicit) λ g →
        cong ∣_∣₂ (∘∙-assoc g (η 19) (suspMap 27 ν²))
        ∙ cong (fst (π'∘∙Hom 28 g)) null ∙ pres1 (snd (π'∘∙Hom 28 g))

      low : (x : fst Early.J.Y) → isInKer pre
        (fst (fst J.B.under) (fst (Right.by-η (S₊∙ 12) 21) x))
      low x = cong (fst pre) (J.natural x) ∙ tail (fst (fst Early.under) x)

      left : isInKer eval ((fzero , fone) , fzero)
      left = cong (λ z → fst pre (fst (fst J.B.under) z))
        (OnTwelve.whitehead ∙ ThirteenColumns.low-column ∙ commute U.generator)
        ∙ low (ST.map (suspMap {A = S₊∙ 11} 22) U.generator)
        where
        commute : (x : fst (π'Gr 22 (S₊∙ 11))) →
          fst E₁₁ (fst (Right.by-η (S₊∙ 11) 20) x) ≡
            fst (Right.by-η (S₊∙ 12) 21) (ST.map (suspMap {A = S₊∙ 11} 22) x)
        commute = ST.elim (λ _ → ST.isSetPathImplicit) λ g → cong ∣_∣₂ (suspend-composite-at 22 23 g (η 20))

      right : isInKer eval ((fzero , fzero) , fone)
      right = cong (λ z → fst pre (fst (fst J.B.under) z)) OnTwelve.correction ∙ low U.second-generator

      binary : (j k : Fin 2) → isInKer eval ((fzero , j) , k)
      binary (0 , tt) (0 , tt) = pres1 (snd eval)
      binary (0 , tt) (1 , tt) = right
      binary (1 , tt) (0 , tt) = left
      binary (1 , tt) (1 , tt) = pres· (snd eval) ((fzero , fone) , fzero) ((fzero , fzero) , fone)
        ∙ cong₂ A._·_ left right ∙ A.·IdR _

      twice : (x : fst L) → Period 2 G (fst pre x)
      twice = ST.elim (λ _ → ST.isSetPathImplicit) λ g →
        send {n = 2} (π'∘∙Hom 28 g) (∣ suspMap 27 ν² ∣₂) (Chart.period 1 _ (sixth-stem 15) _)

      odd : (i : Fin 3) → isInKer eval ((i , fzero) , fzero)
      odd i = let x = fst (fst chart) ((i , fzero) , fzero)
                  y = fst pre x in sym (A.·IdR y) ∙ cong (y A.·_) (sym (twice x))
        ∙ send {n = 3} eval ((i , fzero) , fzero) (λ t → (period 2 1 i t , fzero) , fzero)

      split : (i : Fin 3) (j k : Fin 2) → isInKer eval ((i , j) , k)
      split i j k = cong (fst eval) (λ t → ((sym (GroupStr.·IdR (snd (C 3)) i) t ,
        sym (GroupStr.·IdL (snd (C 2)) j) t) , sym (GroupStr.·IdL (snd (C 2)) k) t))
        ∙ pres· (snd eval) ((i , fzero) , fzero) ((fzero , j) , k)
        ∙ cong₂ A._·_ (odd i) (binary j k) ∙ A.·IdR _

  abstract
    zero : (x : fst L) → isInKer pre x
    zero x = let ((i , j) , k) = invEq (fst chart) x in
      cong (fst pre) (sym (secEq (fst chart) x)) ∙ split i j k

open import Cubical.Foundations.Equiv using (invEq; retEq)
open import Cubical.Data.Sigma using (_×_)
open import Cubical.Data.Int.Base using (pos)
open import Cubical.Relation.Nullary using (¬_)
import Cubical.HITs.PropositionalTruncation as T
import Cubical.HITs.SetTruncation as ST
open import Cubical.Homotopy.Group.Base using (π'Gr)
open import Cubical.Algebra.Group.MorphismProperties
open import StableStems.SeventhRange using () renaming (projection to σ)
open import LowProducts using (η; module StableRight)
open import ThreeByThree using (send; Period)
open import PeriodCharts using (both; along; period)
open import RelativeMultiple using (Killed)
open import BinaryFlagChart using (Bit)
open import EighthClassification using (eighth-stem)
open import EpsilonLine hiding (module Bit)
open import EpsilonPreimage using (d; ν²)
open import NineteenLoopOmega
import EpsilonLine
open EpsilonChoice public using (chart; target)

A₁₂ = Late.J.Y
H₁₂ = Late.J.H
post = GroupEquiv→GroupHom Late.restore

abstract
  two : Killed 2 D
  two = along 2 (eighth-stem 11) (both {Bit} {Bit} 2 (period 1 1) (period 1 1))

module Selection = EpsilonChoice.At connected r e (λ _ → refl) small two b f twice image NineteenOmegaVariation.zero

ω′ = fst post Selection.x
axis = fst post Selection.y

abstract
  order : Period 2 A₁₂ ω′
  order = send {n = 2} post Selection.x Selection.order

  invariant : fst H₁₂ ω′ ≡ target
  invariant = Late.read Selection.x ∙ Selection.invariant

  axis-order : Period 2 A₁₂ axis
  axis-order = send {n = 2} post Selection.y Selection.axis-order

  axis-image : fst H₁₂ axis ≡ EpsilonLine.Bit.class
  axis-image = Late.read Selection.y ∙ Selection.axis-image
