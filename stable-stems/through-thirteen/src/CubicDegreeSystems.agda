{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module CubicDegreeSystems where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Isomorphism using (Iso)
open import Cubical.Foundations.HLevels using (isPropΠ)
open import Cubical.Data.Empty using (isProp⊥; ⊥)
open import Cubical.Data.Sigma using (ΣPathP)
open import Cubical.HITs.Sn using (S₊∙)
open import Cubical.HITs.Susp using (suspFun∙)
import Cubical.HITs.PropositionalTruncation as T
import Cubical.HITs.SetTruncation as ST
open ST using (∣_∣₂; ∥_∥₂)
open import Cubical.Homotopy.Group.Base using (π'Gr; π'∘∙Hom; 1π'; ∙Π; ∙Π-rUnit)
open import Cubical.Homotopy.Group.SuspensionMap using (suspMap; suspMapπ'Hom)
open import Cubical.Algebra.Group.Base using (GroupStr)
open import Cubical.Algebra.Group.Morphisms using (IsGroupHom; isInKer)
open import Cubical.Algebra.Group.MorphismProperties using (isInjective→isMono)
open import Cubical.Algebra.Group.ZAction using (_ℤ[_]·_; homPresℤ·; rUnitℤ·)
open import Cubical.Data.Int.Base using (pos)
open import HigherStems.ScalarComposition using (degree; source-degree; target-degree)
open import HigherStems.SuspendedDegree using (ordinary-source-degree; ordinary-degree-class)
open import TodaThreeWord using (triple; pinch)
import SuspendedWord as W
open import StemThree.TwoPrimaryReadout using (multiply)
open import StemSeven.DoubleThree using (double; injective)
open import RimInjection using (b)
open import ThirdSquare using (Good; exists)
import HigherStems.TodaNullVariation as Variation
import HigherStems.TodaNaturality as Natural
import HigherStems.Toda as Toda
open import Cubical.Data.Unit using (tt)
open import UnstableClient using (fourth-stem; eight-four)
open import SuspendedClasses using (normalize)
open import StemSeven.TorsionTransfer using (two)
import StemSeven.EtaPre as Pre
import NineJamesFour as Four
import BetaOne as B
import CubicNullComponents as Components


module Degree where
  -- A fourfold multiple preserves a class killed by three, but
  -- it kills all the variations in an exponent-two group.
  private
    A = S₊∙ 6
    B = S₊∙ 7
    T₃ = triple A
    d = degree 6 3
    u : B →∙ B
    u = idfun∙ B

  four : B →∙ B
  four = suspFun∙ (fst (degree 5 4))

  private
    abstract
      standard : T₃ ≡ d
      standard = pinch A ∙ cong (∙Π u) (cong (∙Π u) (sym (∙Π-rUnit u)))

      natural : four ∘∙ T₃ ≡ T₃ ∘∙ four
      natural = ΣPathP (funExt (W.N (pt A) (fst (degree 5 4))) , refl)

  abstract
    commute : four ∘∙ d ≡ d ∘∙ four
    commute = cong (four ∘∙_) (sym standard) ∙ natural ∙ cong (_∘∙ four) standard

  module Over (X : Pointed₀)
    (even : (u : fst (π'Gr 7 X)) → pos 2 ℤ[ π'Gr 7 X ]· u ≡ 1π' 8) where
    private
      G = π'Gr 7 X
      H = π'Gr 6 X

      abstract
        kills : (u : S₊∙ 8 →∙ X) → ∣ u ∘∙ suspFun∙ (fst four) ∣₂ ≡ 1π' 8
        kills u = cong (fst (π'∘∙Hom 7 u))
            (cong (ST.map (λ v → suspFun∙ (fst v))) (ordinary-degree-class 5 4))
          ∙ ordinary-source-degree 6 4 u ∙ multiply G ∣ u ∣₂ 2 2
          ∙ cong (pos 2 ℤ[ G ]·_) (even ∣ u ∣₂) ∙ rUnitℤ· G (pos 2)

    module For (f : B →∙ X) (p : ∣ f ∘∙ d ∣₂ ≡ 1π' 7) where
      module C = Components.On.At {D = X} four kills (f ∘∙ d)
      f′ = f ∘∙ four
      Choices = ∥ f′ ∘∙ d ≡ const∙ B X ∥₂
      private
        change : f′ ∘∙ d ≡ (f ∘∙ d) ∘∙ four
        change = ∘∙-assoc f four d ∙ cong (f ∘∙_) commute ∙ sym (∘∙-assoc f d four)

      abstract
        same : ∣ f′ ∣₂ ≡ ∣ f ∣₂
        same = ordinary-source-degree 5 4 f
          ∙ cong (GroupStr._·_ (snd H) ∣ f ∣₂) (sym (source-degree 6 3 f) ∙ p)
          ∙ GroupStr.·IdR (snd H) _

        selected : Choices
        selected = ST.map (change ∙_) (C.choose p)

        agrees : (q : C.Null) → selected ≡ ST.map (change ∙_) (C.pull q)
        agrees q = cong (ST.map (change ∙_)) (C.agrees p q)

γ : S₊∙ 10 →∙ S₊∙ 7
γ = B.α₁ 2

module L = Components.Unique {A = S₊∙ 10} {D = S₊∙ 7} (fourth-stem 1) (degree 6 3 ∘∙ γ)
module R = Components.Unique {A = S₊∙ 10} {D = S₊∙ 7} (fourth-stem 1) (γ ∘∙ degree 9 3)

abstract
  left-zero : ∣ degree 6 3 ∘∙ γ ∣₂ ≡ 1π' 10
  left-zero = cong (fst (π'∘∙Hom 9 (degree 6 3))) (sym (B.step 1))
    ∙ target-degree (B.α₁ 1) 3 ∙ cong (pos 3 ℤ[ π'Gr 9 (S₊∙ 7) ]·_) (B.step 1)
    ∙ B.three 2

  right-zero : ∣ γ ∘∙ degree 9 3 ∣₂ ≡ 1π' 10
  right-zero = source-degree 9 3 γ ∙ B.three 2

  left : ∥ L.Null ∥₂
  left = L.canonical left-zero

  right : ∥ R.Null ∥₂
  right = R.canonical right-zero

  left-agrees : (p : L.Null) → left ≡ ∣ p ∣₂
  left-agrees = L.agrees left-zero

  right-agrees : (p : R.Null) → right ≡ ∣ p ∣₂
  right-agrees = R.agrees right-zero

private
  open IsGroupHom
  X = S₊∙ 4
  H = π'Gr 7 X
  G = π'Gr 10 X
  P = Pre.With.At.by γ X

  abstract
    even : (u : fst H) → pos 2 ℤ[ H ]· u ≡ 1π' 8
    even = Four.Mark.exponent H (fst (fst eight-four) ((1 , tt) , (0 , tt))) (eight-four , refl)

    killed : (u : S₊∙ 8 →∙ X) → ∣ u ∘∙ suspMap 9 γ ∣₂ ≡ 1π' 11
    killed u = sym (snd (two 1) G w p) ∙ cong (pos 2 ℤ[ G ]·_) q ∙ rUnitℤ· G (pos 2)
      where
      w : fst G
      w = fst P ∣ u ∣₂
      p : pos 3 ℤ[ G ]· w ≡ 1π' 11
      p = sym (homPresℤ· (π'∘∙Hom 10 u) ∣ suspMap 9 γ ∣₂ (pos 3))
        ∙ cong (fst (π'∘∙Hom 10 u)) (cong (pos 3 ℤ[ π'Gr 10 (S₊∙ 8) ]·_) (B.step 2)
          ∙ B.three 3) ∙ pres1 (snd (π'∘∙Hom 10 u))
      q : pos 2 ℤ[ G ]· w ≡ 1π' 11
      q = sym (homPresℤ· P ∣ u ∣₂ (pos 2)) ∙ cong (fst P) (even ∣ u ∣₂) ∙ pres1 (snd P)

abstract
  kills : (u : S₊∙ 8 →∙ X) → ∣ u ∘∙ suspFun∙ (fst γ) ∣₂ ≡ 1π' 11
  kills u = cong ∣_∣₂ (cong (u ∘∙_) (normalize 9 γ)) ∙ killed u

module Pull = Components.On {D = X} γ kills

-- Double suspension detects the class of a good desuspension.
-- All the remaining fields are propositions.  Hence any set-valued
-- construction on good representatives descends without further choices.
private
  module Compare (c d : Good) where
    open Good
    abstract
      same-map : ∣ a c ∣₂ ≡ ∣ a d ∣₂
      same-map = isInjective→isMono double injective (raised c ∙ sym (raised d))

      path : a c ≡ a d → c ≡ d
      path p i = ThirdSquare.good (p i)
        (isProp→PathP {B = λ j → pos 3 ℤ[ π'Gr 5 (S₊∙ 3) ]· ∣ p j ∣₂ ≡ 1π' 6}
          (λ _ → ST.squash₂ _ _) (three c) (three d) i)
        (isProp→PathP {B = λ j → fst double ∣ p j ∣₂ ≡ ∣ B.α₁ 0 ∣₂}
          (λ _ → ST.squash₂ _ _) (raised c) (raised d) i)
        (isProp→PathP {B = λ j → ∣ p j ∘∙ B.α₁ 1 ∣₂ ≡ 1π' 9 → ⊥}
          (λ _ → isPropΠ λ _ → isProp⊥) (nonzero c) (nonzero d) i)
        (isProp→PathP {B = λ j → isInKer (π'∘∙Hom 9 b)
          (fst (suspMapπ'Hom {A = S₊∙ 3} 8) ∣ p j ∘∙ B.α₁ 1 ∣₂)}
          (λ _ → ST.squash₂ _ _) (kernel c) (kernel d) i)

module Descend {Y : Type₀} (set : isSet Y) (F : Good → Y) where
  private
    abstract
      agree : (c d : Good) → F c ≡ F d
      agree c d = T.rec (set _ _) (λ p → cong F (Compare.path c d p))
        (Iso.fun ST.PathIdTrunc₀Iso (Compare.same-map c d))
    select = T.rec→Set set F agree

  abstract
    chosen : Y
    chosen = select exists

    computes : (c : Good) → chosen ≡ F c
    computes c = cong select (T.squash₁ exists T.∣ c ∣₁)

module Value where
  -- The middle placement on S⁴ has a specified integral value, even
  -- though the representative of the desuspended alpha is only given
  -- under propositional truncation.
  private
    E = suspMapπ'Hom {A = S₊∙ 3} 5
    D = π'Gr 10 X

  module On (f : S₊∙ 7 →∙ X) where
    module M = Toda.Bracket f (degree 6 3) γ
    module Adj = Variation.For f (degree 6 3) γ
    module F = Pull.At (f ∘∙ degree 6 3)
    module P = Natural.Post b f (degree 6 3) γ
    module V = Toda.Bracket (b ∘∙ f) (degree 6 3) γ
    abstract
      independent : M.Independent
      independent = Adj.independent kills (λ v → cong (fst (π'∘∙Hom 10 f))
        (isContr→isProp (fourth-stem 1) ∣ v ∣₂ _) ∙ IsGroupHom.pres1 (snd (π'∘∙Hom 10 f)))

      unique : isProp M.Candidate
      unique = M.candidate-is-prop independent

  module At (c : Good) where
    a = Good.a c
    f = suspMap 5 a
    open On f public

    abstract
      initial : ∣ f ∘∙ degree 6 3 ∣₂ ≡ 1π' 7
      initial = source-degree 6 3 f ∙ sym (homPresℤ· E ∣ a ∣₂ (pos 3))
        ∙ cong (fst E) (Good.three c) ∙ IsGroupHom.pres1 (snd E)

      pulled : F.Pull
      pulled = F.choose initial

      pulled-agrees : (p : M.LeftNull) → pulled ≡ F.pull p
      pulled-agrees = F.agrees initial

      candidate : M.Candidate
      candidate = M.canonical independent (M.from-null-classes initial left-zero)

      same : (d : Good) → ∣ f ∣₂ ≡ ∣ suspMap 5 (Good.a d) ∣₂
      same d = cong (fst E) (Compare.same-map c d)

  open Descend ST.squash₂ (λ c → fst (At.candidate c)) public
    renaming (chosen to middle)

  abstract
    member : (c : Good) → At.M.Member c middle
    member c = subst (At.M.Member c) (sym (computes c)) (snd (At.candidate c))

    on-stage : (c : Good) → At.V.Member c (fst (π'∘∙Hom 10 b) middle)
    on-stage c = snd (At.P.candidate c (middle , member c))


private module Change = Degree.Over X even

-- The two defining nulls of the middle placement and the terminal
-- degree null are supplied simultaneously, up to pointed homotopy
-- relative to the endpoints.  No choice of a representative of
-- the desuspension is needed to evaluate their middle bracket.
module At (c : Good) where
  module A = Value.At c
  module C = Change.For A.f A.initial
  f = C.f′
  open Value.On f
  y = b ∘∙ f
  module U = Toda.Bracket y γ (degree 9 3)

  abstract
    same : ∣ f ∣₂ ≡ ∣ A.f ∣₂
    same = C.same

    same-stage : ∣ y ∣₂ ≡ ∣ b ∘∙ A.f ∣₂
    same-stage = cong (fst (π'∘∙Hom 6 b)) same

    first : ∥ M.LeftNull ∥₂
    first = C.selected

  System = Σ[ p ∈ M.LeftNull ] Σ[ q ∈ M.RightNull ] U.RightNull

  abstract
    system : ∥ System ∥₂
    system = ST.rec ST.squash₂ (λ p → ST.rec ST.squash₂
      (λ q → ST.map (λ r → p , q , r) right) left) first

    is-member : M.Member Value.middle
    is-member = Variation.SameLeftClass.member A.f f (degree 6 3) γ (sym same) _ (Value.member c)

    realizes : (s : System) → M.value (fst s , fst (snd s)) ≡ Value.middle
    realizes (p , q , _) = cong fst (unique (M.from-choices (p , q)) (Value.middle , is-member))

    evaluates : ST.rec {B = M.Classes} ST.squash₂
      (λ s → M.value (fst s , fst (snd s))) system ≡ Value.middle
    evaluates = ST.elim {B = λ x → ST.rec {B = M.Classes} ST.squash₂
      (λ s → M.value (fst s , fst (snd s))) x ≡ Value.middle}
      (λ _ → ST.isSetPathImplicit) realizes system

    on-stage : V.Member (fst (π'∘∙Hom 10 b) Value.middle)
    on-stage = snd (P.candidate (Value.middle , is-member))

-- A single component of the joint defining system, including the
-- representative on S³. This does not choose a point of the component.
System : Type₀
System = Σ[ c ∈ Good ] At.System c

open Descend ST.squash₂ (λ c → ST.map (c ,_) (At.system c)) public
  renaming (chosen to system)

evaluate : ∥ System ∥₂ → fst G
evaluate = ST.rec ST.squash₂ λ { (c , p , q , r) → Value.On.M.value (At.f c) (p , q) }

abstract
  evaluates : evaluate system ≡ Value.middle
  evaluates = ST.elim {B = λ x → evaluate x ≡ Value.middle}
    (λ _ → ST.isSetPathImplicit) (λ { (c , x) → At.realizes c x }) system
