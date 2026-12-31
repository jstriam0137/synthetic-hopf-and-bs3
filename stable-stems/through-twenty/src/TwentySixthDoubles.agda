{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module TwentySixthDoubles where

-- The short axis may be chosen so that its double is ν₆κ₉ν₂₃.
-- The two axes on the subgroup of doubles are consequently fixed
-- without choosing either a Toda track or an orientation of the lift.

open import Cubical.Foundations.Prelude
open import Cubical.Data.Int.Base using (pos)
import Cubical.HITs.PropositionalTruncation as T
open import Cubical.Algebra.Group.Morphisms

private module DyadicPairImage where
  -- Two specified image elements can determine the entire image chart
  -- even when their lifts are only known to form some generating pair.
  open import Cubical.Foundations.Equiv using (invEq; secEq)
  open import Cubical.Data.Nat using (ℕ; suc; _+_)
  open import Cubical.Data.Sigma using (Σ≡Prop; _×_; ≡-×)
  open import Cubical.Algebra.Group.Base using (GroupStr; Group₀)
  open import Cubical.Algebra.Group.MorphismProperties
  open import Cubical.Algebra.Group.ZAction using (_ℤ[_]·_; homPresℤ·)
  open import StemSeven.TorsionTransfer using (Comm)
  open import DyadicPowers using (size)
  open import CyclicDyadicPair using (Independent; module Pair)
  import DyadicImage
  import TwoCyclicMarks
  open IsGroupHom

  module Span (k l : ℕ) where
    module A = TwoCyclicMarks.Cyclic k
    module B = TwoCyclicMarks.Cyclic l
    open TwoCyclicMarks.Pair k l using (P; left; right) public

    abstract
      covers : {G H : Group₀} (f : GroupHom P G) (h : GroupHom H G)
        (x y : fst H) → fst h x ≡ fst f left → fst h y ≡ fst f right →
        (u : fst P) → isInIm h (fst f u)
      covers {G} {H} f h x y p q (i , j) = T.∣
        (pos (fst i) ℤ[ H ]· x) U.· (pos (fst j) ℤ[ H ]· y) ,
        pres· (snd h) _ _ ∙ cong₂ V._·_
          (homPresℤ· h x (pos (fst i)) ∙ cong (pos (fst i) ℤ[ G ]·_) p
            ∙ sym (homPresℤ· f left (pos (fst i))))
          (homPresℤ· h y (pos (fst j)) ∙ cong (pos (fst j) ℤ[ G ]·_) q
            ∙ sym (homPresℤ· f right (pos (fst j))))
          ∙ sym (pres· (snd f) _ _) ∙ cong (fst f) coordinates ∣₁
        where
        module U = GroupStr (snd H)
        module V = GroupStr (snd G)
        module X = GroupStr (snd A.group)
        module Y = GroupStr (snd B.group)
        a : GroupHom A.group P
        a = (λ z → z , Y.1g) , makeIsGroupHom (λ _ _ → ≡-× refl (sym (Y.·IdR _)))
        b : GroupHom B.group P
        b = (λ z → X.1g , z) , makeIsGroupHom (λ _ _ → ≡-× (sym (X.·IdR _)) refl)
        module W = GroupStr (snd P)
        coordinates : (pos (fst i) ℤ[ P ]· left) W.· (pos (fst j) ℤ[ P ]· right) ≡ (i , j)
        coordinates = cong₂ W._·_
          (sym (homPresℤ· a A.C.generator (pos (fst i))) ∙ cong (fst a) (A.C.generates i))
          (sym (homPresℤ· b B.C.generator (pos (fst j))) ∙ cong (fst b) (B.C.generates j))
          ∙ ≡-× (X.·IdR i) (Y.·IdL j)

  module Along {G H : Group₀} (c : Comm H) (f : GroupHom G H)
    (r s m n : ℕ) (a : size (suc r) ≡ 2 + m) (b : size (suc s) ≡ 2 + n)
    (x y : fst H) (proof : Independent H r s x y)
    (k l : ℕ) where
    module I = DyadicImage.At c f
    module S = Span k l
    module M = Pair r s m n a b
    Cover = Σ[ e ∈ GroupEquiv S.P G ]
      (fst f (fst (fst e) S.left) ≡ x) × (fst f (fst (fst e) S.right) ≡ y)

    module From (w : T.∥ Cover ∥₁) where
      private
        X : fst I.image
        X = x , T.map (λ { (e , p , q) → fst (fst e) S.left , p }) w
        Y : fst I.image
        Y = y , T.map (λ { (e , p , q) → fst (fst e) S.right , q }) w
        comm : Comm I.image
        comm v z = Σ≡Prop (λ _ → T.squash₁) (c (fst v) (fst z))
        module W = M.With I.image comm X Y (I.independent r s X Y proof)
        axis = compGroupHom W.f I.include

        abstract
          generates : Cover → (z : fst G) → isInIm axis (fst f z)
          generates (e , p , q) z = subst (isInIm axis)
            (cong (fst f) (secEq (fst e) z)) (S.covers (compGroupHom (GroupEquiv→GroupHom e) f) axis
              (M.A.one , GroupStr.1g (snd M.B.C)) (GroupStr.1g (snd M.A.C) , M.B.one)
              (cong fst W.first ∙ sym p) (cong fst W.second ∙ sym q) (invEq (fst e) z))

          onto : isSurjective W.f
          onto (u , t) = T.rec2 T.squash₁ (λ { h (z , p) →
            T.map (λ { (v , q) → v , Σ≡Prop (λ _ → T.squash₁) (q ∙ p) }) (generates h z) }) w t

      chart : GroupEquiv M.C I.image
      chart = BijectionIsoToGroupEquiv (bijIso W.f W.injective onto)

      abstract
        first : fst (fst (fst chart) (M.A.one , GroupStr.1g (snd M.B.C))) ≡ x
        first = cong fst W.first

        second : fst (fst (fst chart) (GroupStr.1g (snd M.A.C) , M.B.one)) ≡ y
        second = cong fst W.second

open import Cubical.Data.Fin.Base using (fzero; fone)
open import Cubical.Data.Sigma using (_×_)
open import Cubical.Relation.Nullary using (¬_)
open import Cubical.Algebra.Group.Base using (GroupStr)
open import Cubical.Algebra.Group.Subgroup using (kerGroup≡; imGroup)
open import Cubical.Algebra.Group.ZAction using (_ℤ[_]·_; homPresℤ·; rUnitℤ·)
open import StemSeven.TorsionTransfer using (module Torsion)
open import StemThree.TwoPrimaryReadout using (multiply)
open import ChosenCharts using (C; _⊕_)
open import KernelLabels using (restricted; widen)
open import ThreeByThree using (Period)
open import DyadicPowers using (dyadic; natural)
open import DyadicScale using (doubles)
open import CyclicDyadicPair using (Independent)
open import SuspensionComposition using (iterate)
open import SuspensionThrough using (split)
open import TwentySeventhCut using (A₆; A₇; E₆; c₆)
open import TwentySixthExact using (E₅)
open import TwentySixthLine using (vanishing)
open import TwentySixthChart using (Model; Binary; long; module L; Short)
open import TwentyLowerResults using (Sixth; module Six; binary; module With)
open import TwentyLowerMarked using (twenty-five-five; last)
open import OrderedBinaryBasis using (axis)
import IndexedSuspensions as I
import TwentyFourthSquare as W
import KappaNuSquare

import InvolutionRoots as R
open IsGroupHom

half : fst A₆ → Type₀
half y = pos 2 ℤ[ A₆ ]· y ≡ W.six

private
  module A = Torsion A₆ c₆ 32
  module U = GroupStr (snd A₆)
  module V = GroupStr (snd A₇)
  double = Torsion.scale A₆ c₆ 2

  abstract
    survives : ¬ isInKer E₆ W.six
    survives t = KappaNuSquare.nonzero (sym W.sixth
      ∙ I.Classes.unpack 65 45 _ _ (split 25 5 1 39 W.six)
      ∙ cong (fst (iterate 26 6 39)) t ∙ pres1 (snd (iterate 26 6 39)))

    select : GroupEquiv Model Binary → Σ[ y ∈ fst A₆ ] half y
    select e = fst (fst h) , cong (λ (z : fst Binary) → fst z) (snd h)
      where
      w : fst Binary
      w = W.six , widen A₆ 1 5 (4 , refl) W.six W.on-six
      h : Σ[ z ∈ fst Binary ] pos 2 ℤ[ Binary ]· z ≡ w
      h = R.transfer {Model} {Binary} e (R.pair {C 32} {C 4} (R.cyclic 8 31 refl) (R.cyclic 1 3 refl))
        w (kerGroup≡ A.scale W.on-six)

abstract
  live : ¬ isInKer E₆ W.six
  live = survives

  exists : T.∥ Σ[ y ∈ fst A₆ ] half y ∥₁
  exists = T.map select binary

  short : (y : fst A₆) → half y → Short y
  short y p = (multiply A₆ y 2 2 ∙ cong (fst double) p ∙ W.on-six) ,
    λ t → survives (cong (fst E₆) (sym p) ∙ homPresℤ· E₆ y (pos 2) ∙ t)

module Chosen (y : fst A₆) (p : half y) where
  module S = With y (short y p)
  open S public using (module Axes)
  open S.Integral public using () renaming (table to twenty-six-six)
  abstract
    first : fst (fst twenty-six-six) ((fone , fzero) , fzero , fzero , fzero) ≡ long
    first = S.Integral.binary (fone , fzero) ∙ Axes.first

    second : fst (fst twenty-six-six) ((fzero , fone) , fzero , fzero , fzero) ≡ y
    second = S.Integral.binary (fzero , fone) ∙ Axes.second

    compatibility : pos 2 ℤ[ A₆ ]· y ≡ fst E₅ (fst (fst twenty-five-five) (axis 2 , fzero))
    compatibility = p ∙ cong (fst E₅) (sym last)

twice : GroupHom Binary A₆
twice = restricted c₆ double 5
Doubles = imGroup twice
x = dyadic A₆ 1 long

private
  abstract
    independent : Independent A₆ 3 0 x W.six
    independent = (doubles A₆ 5 long ∙ Six.order) , (doubles A₆ 1 W.six ∙ W.on-six) ,
      (λ p → Six.live (sym (doubles A₆ 4 long) ∙ p)) , W.live ,
      λ p → survives (cong (fst E₆) (sym p) ∙ natural E₆ 4 long
        ∙ cong (dyadic A₇ 4) (vanishing L.generator)
        ∙ doubles A₇ 4 V.1g ∙ rUnitℤ· A₇ (pos 16))

  module Image = DyadicPairImage.Along c₆ twice 3 0 14 0 refl refl x W.six independent 31 3

  abstract
    cover : T.∥ Image.Cover ∥₁
    cover = T.map (λ { (v , t) → let module F = Chosen v t in
      F.Axes.chart , (cong (fst double) F.Axes.first ∙ sym (doubles A₆ 1 long)) ,
        (cong (fst double) F.Axes.second ∙ t) }) exists

  module B = Image.From cover

chart : GroupEquiv (C 16 ⊕ C 2) Doubles
chart = B.chart
abstract
  first : fst (fst (fst chart) (fone , fzero)) ≡ pos 2 ℤ[ A₆ ]· long
  first = B.first ∙ doubles A₆ 1 long

  second : fst (fst (fst chart) (fzero , fone)) ≡ W.six
  second = B.second
