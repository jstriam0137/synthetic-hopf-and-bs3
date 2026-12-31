{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module ThirdCubicValue where

-- An order-nine class ζ₅ gives an order-three class α₁(3)Σζ₅.
-- The bottom triple relation kills the triple of E²ζ₅ under the
-- boundary. Hence no boundary represents the lifted order-nine class.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.HLevels using (isPropΠ)
open import Cubical.Foundations.Isomorphism using (Iso)
open import Cubical.Data.Nat using (ℕ)
open import Cubical.Data.Int.Base using (pos)
open import Cubical.Relation.Nullary using (¬_)
import Cubical.Data.Empty as Empty
open import Cubical.HITs.Sn using (S₊∙)
import Cubical.HITs.PropositionalTruncation as T
import Cubical.HITs.SetTruncation as S
open import Cubical.Homotopy.Group.Base using (π'; π'Gr; π'∘∙Hom; 1π'; π'-comm)
open import Cubical.Homotopy.Group.SuspensionMap using (suspMap; suspMapπ'Hom)
open import Cubical.Algebra.Group.Morphisms
open import Cubical.Algebra.Group.MorphismProperties
open import Cubical.Algebra.Group.ZAction using (_ℤ[_]·_; homPresℤ·)
open import StemSeven.TorsionTransfer using (inverse; module Torsion)
open import StemThree.TwoPrimaryReadout using (multiply)
open import ChosenCharts using (C)
open import ThreeByThree using (send; Period; Reflects)
open import ThirdCubicInvariant using (James)
open import ThirdCubicBridge using (Bridge)
open import ThirdCubicDescent using (G; W; R; Charts; module Given; module Three)
open import ThirdCubicBottom using (H; d; post)
open import HigherStems.ScalarComposition using (target-degree)
open import HigherStems.SuspendedDegree using (suspended-degree-class)
open import HopfLiftDesuspension using (suspend-composite-at)
open import PrimitiveDegree using (Primitive)
open import BinaryExponent using (times)
import TorsionLifts as L
import CyclicPrimaryImage as Image
open IsGroupHom

E₅ = suspMapπ'Hom {A = S₊∙ 5} 15
E² = compGroupHom E₅ (suspMapπ'Hom {A = S₊∙ 6} 16)
comm = π'-comm 15 {A = S₊∙ 3}
module T₃ = Torsion G comm 3
module Five = Image.Primary W (π'-comm 14 {A = S₊∙ 5}) 9
module Seven = Image.Primary H (π'-comm 16 {A = S₊∙ 7}) 9

record Element : Type₀ where
  field
    ζ : fst W
    nine : Period 9 W ζ
    full : ¬ Period 3 W ζ
    five : Five.Spans ζ
    seven : Seven.Spans (fst E² ζ)
    exponent : (x : fst H) → Period 504 H x
    reduce : (x : fst W) → Period 27 W x → Period 9 W x
    reflect : Reflects 3 E₅

module On (c : Charts) (m : Element) where
  open Element m
  module A = Given c
  read : fst R → GroupHom W G
  read = S.rec isSetGroupHom λ a → compGroupHom (π'∘∙Hom 15 a) (Three.up 15)
  sendα = read A.α
  value = fst sendα ζ

  abstract
    period : Period 3 G value
    period = Charts.reduced c value (sym (multiply G value 3 3) ∙ send {n = 9} sendα ζ nine)

  private
    abstract
      after : (w : fst W) → fst E₅ (fst post w) ≡ pos 3 ℤ[ π'Gr 16 (S₊∙ 6) ]· fst E₅ w
      after = S.elim (λ _ → S.isSetPathImplicit) λ g →
        cong S.∣_∣₂ (suspend-composite-at 4 15 d g)
          ∙ cong (S.map (_∘∙ suspMap 15 g)) (suspended-degree-class 4 3)
          ∙ target-degree g 3

      erase : (w : fst W) → Period 3 W w → isInKer post w
      erase w t = reflect _ (send {n = 3} post w t) (after w ∙ send {n = 3} E₅ w t)

    module Over (h : James) (s : Bridge h) where
      module V = A.At h s
      open Bridge s
      module At (u : S₊∙ 5 →∙ X) (p : fst V.g S.∣ u ∣₂ ≡ A.α) where
        module U = V.Generator u p
        open ThirdCubicBottom.At h s u using (module B; module Mark; v)
        module Test = Mark (subst (Period 3 R) (sym p) A.three)
          (subst (Primitive R) (sym p) A.indivisible)
        D = π'Gr 15 F.fib
        δ = B.δ 15
        i = F.fib→A 15
        z = fst V.K (fst U.l ζ)
        w = pos 3 ℤ[ W ]· ζ

        abstract
          annihilate : (x : fst W) → Period 3 W x → isInKer δ (fst E² x)
          annihilate = S.elim (λ _ → isProp→isSet (isPropΠ λ _ → S.squash₂ _ _))
            λ f a → Test.Right.vanish f (send {n = 3} E² S.∣ f ∣₂ a) (erase S.∣ f ∣₂ a)

          triple : Period 3 D (fst δ (fst E² ζ))
          triple = sym (homPresℤ· (compGroupHom E² δ) ζ (pos 3))
            ∙ annihilate w (sym (multiply W ζ 3 3) ∙ nine)

          bound : (x : fst H) → Period 9 H x → Period 3 D (fst δ x)
          bound x a = let n , t = seven x a in
            subst (Period 3 D) (sym (homPresℤ· δ (fst E² ζ) (pos n)) ∙ cong (fst δ) t)
              (times D n 3 (fst δ (fst E² ζ)) triple)

          nine-z : Period 9 D z
          nine-z = send {n = 9} (compGroupHom U.l V.K) ζ nine

          on-image : (y : fst D) → Period 9 D y → isInIm δ y → Period 3 D y
          on-image y a = T.rec (S.squash₂ _ _) λ { (x , e) →
            cong (pos 3 ℤ[ D ]·_) (sym (snd (inverse 9 56 5 31 refl) D y a)
              ∙ cong (pos 5 ℤ[ D ]·_) (cong (pos 56 ℤ[ D ]·_) (sym e) ∙ sym (homPresℤ· δ x (pos 56))))
            ∙ times D 5 3 _ (bound (pos 56 ℤ[ H ]· x) (sym (multiply H x 9 56) ∙ exponent x)) }

          read-nine : (x : fst W) → Period 3 W x → isInKer U.d x → x ≡ 1π' 16
          read-nine x a e = T.rec (S.squash₂ _ _) (λ { (t , r) → sym r
            ∙ reduce t (multiply W t 3 9 ∙ cong (pos 3 ℤ[ W ]·_) r ∙ a) })
            (L.kernel U.d 9 (L.nine U.d (PrimitiveDegree.Sphere.divide 0 (q ∘∙ u) 12 U.unit)) x e)

          preserve : (x : π' 16 X) → Period 3 (π'Gr 15 X) x → isInKer V.K x → isInKer V.Q x
          preserve x a e = T.rec (S.squash₂ _ _) (λ { (t , r) → cong (fst V.Q) (sym r)
            ∙ homPresℤ· V.Q t (pos 9)
            ∙ reduce (fst V.Q t) (send {n = 27} V.Q t
              (multiply (π'Gr 15 X) t 3 9 ∙ cong (pos 3 ℤ[ π'Gr 15 X ]·_) r ∙ a)) })
            (L.kernel V.K 9 (L.nine V.K (to-fibre 12 0 refl)) x e)

          order : ¬ Period 3 D z
          order e = full (read-nine w t (sym (U.right w)
            ∙ preserve (fst U.l w) (send {n = 3} U.l w t)
              (homPresℤ· (compGroupHom U.l V.K) ζ (pos 3) ∙ e)))
            where
            t : Period 3 W w
            t = sym (multiply W ζ 3 3) ∙ nine

          equation : (x : fst W) → fst sendα x ≡ fst V.f (fst U.l x)
          equation x = cong (λ j → fst (read j) x) (sym p) ∙ U.left x

          nonzero : ¬ (value ≡ 1π' 17)
          nonzero e = order (on-image z nine-z
            (B.exact 15 z (sym (Iso.ret (fst (Three.adj 15)) (fst i z))
              ∙ cong (fst (Three.down 15)) (sym (equation ζ) ∙ e) ∙ pres1 (snd (Three.down 15)))))

          represents : (y : π' 16 X) → Period 27 (π'Gr 15 X) y →
            T.∥ Σ[ n ∈ ℕ ] pos n ℤ[ G ]· value ≡ fst V.f y ∥₁
          represents y a = T.map (λ { (x , o , e) →
            let n , t = five x (reduce x o) in n ,
            sym (homPresℤ· sendα ζ (pos n)) ∙ cong (fst sendα) t ∙ equation x
              ∙ V.compare (fst U.l x) y (send {n = 27} U.l x o) a (U.right x ∙ e) })
            (L.lift U.d 27 (L.cubic U.d (PrimitiveDegree.Sphere.divide 0 (q ∘∙ u) 12 U.unit))
              (fst V.Q y) (send {n = 27} V.Q y a))

    Spans = (y : fst G) → Period 3 G y → T.∥ Σ[ n ∈ ℕ ] pos n ℤ[ G ]· value ≡ y ∥₁
    Live = ¬ (value ≡ 1π' 17)

    abstract
      with-lift : {P : Type₀} → isProp P → ((h : James) (s : Bridge h) (u : S₊∙ 5 →∙ Bridge.X s) →
        fst (A.At.g h s) S.∣ u ∣₂ ≡ A.α → P) → P
      with-lift {P} prop use = T.rec prop (λ { (h , a) → T.rec prop (choose h)
        (ThirdCubicBridge.exists h a) }) ThirdCubicInvariant.exists
        where
        choose : (h : James) (s : Bridge h) → P
        choose h s = T.rec prop (λ { (x , t) → take x t }) (Bridge.onto s A.α)
          where
          take : (x : π' 5 (Bridge.X s)) → fst (A.At.g h s) x ≡ A.α → P
          take = S.elim (λ _ → isProp→isSet (isPropΠ λ _ → prop)) (use h s)

      spans : Spans
      spans y t = with-lift T.squash₁ (λ h s u p → T.rec T.squash₁
        (λ { (v , r , e) → T.map (λ { (n , j) → n , j ∙ e }) (Over.At.represents h s u p v r) })
        (A.At.cover h s y t))

  abstract
    nonzero : ¬ (value ≡ 1π' 17)
    nonzero = with-lift (isPropΠ λ _ → Empty.isProp⊥) Over.At.nonzero

  chart : GroupEquiv (C 3) T₃.group
  chart = Image.Three.chart G comm value period nonzero spans

  -- The next kernel calculation uses the same class and the same
  -- bottom characteristic, with no second choice of orientation.
  module Boundary (h : James) (s : Bridge h) (u : S₊∙ 5 →∙ Bridge.X s)
    (p : fst (A.At.g h s) S.∣ u ∣₂ ≡ A.α) where
    open Over.At h s u p public using (D; δ; i; z; triple; bound; order; nine-z; on-image; equation; preserve)
