{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module TurnCalibration where

open import Cubical.Foundations.Prelude
open import Cubical.HITs.Join using (join; inl; inr; push)

private module CircleHalfTurn where
  -- Label the four edges of the square by two vertices of the
  -- circle and two paths between them. The half-turn interchanges
  -- the vertices and reverses the order and direction of the paths.
  open import Cubical.Foundations.GroupoidLaws using (lUnit; rUnit; cong-∙)
  open import Cubical.Foundations.HLevels using (isOfHLevelPathP')
  open import Cubical.HITs.S1
    using (S¹; base; loop; rotLoop; _·_; isGroupoidS¹; invLooper)
  import CancelTurns as D
  open D using (_⊕_)

  record Boundary : Type₀ where
    constructor box
    field
      x y : S¹
      l r : x ≡ y
  open Boundary

  turn : Boundary → Boundary
  turn (box x y l r) = box y x (sym r) (sym l)

  family : S¹ → Boundary
  family a = box a a (rotLoop a) refl

  b = family base
  half : turn b ≡ b
  half i = box base (loop i) (λ j → loop (i ∧ j)) (λ j → loop (i ∨ ~ j))

  abstract
    diagonal : {p q : b ≡ b} → cong x p ≡ cong x q → cong y p ≡ cong y q → p ≡ q
    diagonal {p} {q} h k i j = box (h i j) (k i j) (left i j) (right i j)
      where
      left : SquareP (λ i j → h i j ≡ k i j) (cong l p) (cong l q) refl refl
      left = isProp→PathP (λ i → isOfHLevelPathP' {A = λ j → h i j ≡ k i j} 1 (isGroupoidS¹ _ _) _ _) _ _
      right : SquareP (λ i j → h i j ≡ k i j) (cong r p) (cong r q) refl refl
      right = isProp→PathP (λ i → isOfHLevelPathP' {A = λ j → h i j ≡ k i j} 1 (isGroupoidS¹ _ _) _ _) _ _

    rotation : cong turn half ⊕ half ≡ cong family loop
    rotation = D.expose (cong turn half) half ⊕ diagonal
      (cong-∙ x (cong turn half) half ∙ sym (rUnit loop))
      (cong-∙ y (cong turn half) half ∙ sym (lUnit loop))

  module Label {Y : Type₀} {L R : Y} (v : S¹ → L ≡ R) where
    Z = Path (L ≡ L) refl refl

    cap : Boundary → Z
    cap w i j = hcomp (λ k → λ
      { (i = i0) → v (x w) (~ k)
      ; (i = i1) → v (y w) (~ k)
      ; (j = i0) → v (l w i) (~ k)
      ; (j = i1) → v (r w i) (~ k) }) R

    reflect : Z → Z
    reflect z i j = z (~ i) (~ j)

    equivariant : (w : Boundary) → cap (turn w) ≡ reflect (cap w)
    equivariant w = refl

    private
      distribute : {M N : Type₀} (f : M → N) {x y z : M} (p : x ≡ y) (q : y ≡ z) →
        cong f (p ⊕ q) ≡ cong f p ⊕ cong f q
      distribute f p q = cong (cong f) (D.expose p q)
        ⊕ cong-∙ f p q ⊕ sym (D.expose _ _)

    compare : cong reflect (cong cap half) ⊕ cong cap half ≡ cong (λ z → cap (family z)) loop
    compare = sym (distribute cap (cong turn half) half) ⊕ cong (cong cap) rotation

    hopf : join S¹ S¹ → Y
    hopf (inl t) = L
    hopf (inr z) = R
    hopf (push t z i) = v (invLooper t · z) i

    private
      trace : (z : S¹) → S¹ → L ≡ L
      trace z base = refl
      trace z (loop i) = cap (family z) i

      face : (z t : S¹) → Square (trace z t) refl (v (t · z)) (v z)
      face z base i j = v z i
      face z (loop r) i j = hfill (λ k → λ
        { (r = i0) → v z (~ k)
        ; (r = i1) → v z (~ k)
        ; (j = i0) → v (rotLoop z r) (~ k)
        ; (j = i1) → v z (~ k) })
        (inS R) (~ i)

    abstract
      detect : cong reflect (cong cap half) ⊕ cong cap half ≡ refl →
        (x : join S¹ S¹) → hopf x ≡ L
      detect p = null
        where
        constant : (z : S¹) → cap (family z) ≡ cap (family base)
        constant base = refl
        constant (loop i) j = (sym compare ⊕ p) j i
        unroll : (z t : S¹) → trace z t ≡ trace base t
        unroll z base = refl
        unroll z (loop i) j = constant z j i
        null : (x : join S¹ S¹) → hopf x ≡ L
        null (inl t) = trace base (invLooper t)
        null (inr z) = sym (v z)
        null (push t z i) j = hcomp (λ k → λ
          { (i = i0) → unroll z (invLooper t) k j
          ; (i = i1) → v z (~ j ∨ ~ k)
          ; (j = i0) → v (invLooper t · z) i
          ; (j = i1) → v z (i ∧ ~ k) })
          (face z (invLooper t) i j)

open import Cubical.Foundations.GroupoidLaws using (lCancel)
open import Cubical.Foundations.Pointed using (Pointed₀; typ)
open import Cubical.Foundations.Isomorphism using (Iso)
open import Cubical.Data.Empty using (⊥; isProp⊥)
import Cubical.HITs.PropositionalTruncation as PT
open import Cubical.HITs.Susp using (north; merid)
open import Cubical.HITs.S1 using (S¹)
open import Cubical.Homotopy.Hopf using (module S¹Hopf)
open S¹Hopf using (JoinS¹S¹→TotalHopf)
open import Cubical.HITs.Sn.Multiplication using (IsoSphereJoin)
open import Cubical.Homotopy.Loopspace using (Ω)
open import Cubical.Homotopy.HopfInvariant.HopfMap using (HopfMap)
open import TurnAdjunction using (Detected)
open import EvenSquareNorm using (Zero)
open import TwoComponents using (Two; fixed; reverse)
module Circle = CircleHalfTurn
import CancelTurns as D
open D using (_⊕_)

module At (Y : Pointed₀) where
  Z = typ (Ω (Ω Y))

  half : Z → Z
  half z i j = z (~ i) (~ j)

  Test : Type₀
  Test = ((a b : Z) → Two (a ≡ b)) → Σ[ z ∈ Z ] (Zero half z refl → ⊥)

module Proof (Y : Pointed₀) (d : Detected 2 1 (fst HopfMap) Y) where
  private
    g = fst d
    M : Pointed₀
    M = typ Y , fst g north
    module J = Circle.Label (λ t → cong (fst g) (merid t))
    module A = At M

    p : A.half (J.cap Circle.b) ≡ J.cap Circle.b
    p = cong J.cap Circle.half

    P = A.half (J.cap Circle.b) ≡ J.cap Circle.b

    f : P → P
    f q = sym (cong A.half q)

    abstract
      agrees : (x : join S¹ S¹) → fst g (fst (JoinS¹S¹→TotalHopf x)) ≡ J.hopf x
      agrees (inl x) = refl
      agrees (inr y) = refl
      agrees (push x y i) = refl

      nonzero : f p ≡ p → ⊥
      nonzero e = snd d λ x → agrees (Iso.inv (IsoSphereJoin 1 1) x) ⊕ J.detect q (Iso.inv (IsoSphereJoin 1 1) x) ⊕ snd g
        where
        q : cong J.reflect p ⊕ p ≡ refl
        q = cong (_⊕ p) (cong sym e) ⊕ D.expose (sym p) p ⊕ lCancel p

      impossible : A.Test
      impossible s = J.cap Circle.b , λ z → PT.rec isProp⊥ nonzero
        (fixed (s _ _) f (λ _ → refl) (fst z) (reverse (snd z)) p)

  abstract
    obstruction : At.Test Y
    obstruction = subst (λ y → At.Test (typ Y , y)) (snd g) impossible
