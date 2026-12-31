{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module RimAxisBounds where

-- The two axes agree with the loop space up to a Moore space
-- of degree two. Only its first and third groups are needed.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Function using (_∘_)
open import Cubical.Foundations.Equiv using (idEquiv; invEquiv)
open import Cubical.Data.Nat using (ℕ)
open import Cubical.Data.Int.Base using (pos; abs)
open import Cubical.Data.Unit using (tt)
open import Cubical.HITs.Sn using (S₊; S₊∙; sphereConnected)
open import Cubical.HITs.Sn.Degree using (degree; degreeSusp)
open import Cubical.HITs.Susp using (north; Susp; Susp^')
import Cubical.HITs.Pushout as P
import Cubical.HITs.SetTruncation as ST
import Cubical.HITs.PropositionalTruncation as T
open import Cubical.Homotopy.Connected
open import Cubical.Homotopy.Group.Base using (π'; 1π'; π'Gr; π'∘∙Hom)
open import Cubical.Algebra.Group.Morphisms using (isInKer)
open import Cubical.Algebra.Group.ZAction using (_ℤ[_]·_; homPresℤ·)
open import StemSeven.NineRunExcision using (up; c-up; cf-up; quotient)
open import HopfKernel.AttachmentKernel using (post-surjective)
open import CellObstruction using (pointed; module Arithmetic)
open import RimDesuspension using (d; Marked; module Pair; marked)
open import RimTriangle using (Power; place; based)
open import RimSpheres using (Bounds)
import CofibrePowers as B
import RimPairMoore as Model
import QuaternionicRim as Lift
import MooreIncidence
open import DegreeMagnitude using (sign)

D = P.cofib d

private
  abstract
    higher : (g : S₊ 14 → S₊ 14) → degree 14 g ≡ degree 32 (up 18 g)
    higher g = degreeSusp 14 (up 0 g)
      ∙ degreeSusp 15 (up 1 g)
      ∙ degreeSusp 16 (up 2 g)
      ∙ degreeSusp 17 (up 3 g)
      ∙ degreeSusp 18 (up 4 g)
      ∙ degreeSusp 19 (up 5 g)
      ∙ degreeSusp 20 (up 6 g)
      ∙ degreeSusp 21 (up 7 g)
      ∙ degreeSusp 22 (up 8 g)
      ∙ degreeSusp 23 (up 9 g)
      ∙ degreeSusp 24 (up 10 g)
      ∙ degreeSusp 25 (up 11 g)
      ∙ degreeSusp 26 (up 12 g)
      ∙ degreeSusp 27 (up 13 g)
      ∙ degreeSusp 28 (up 14 g)
      ∙ degreeSusp 29 (up 15 g)
      ∙ degreeSusp 30 (up 16 g)
      ∙ degreeSusp 31 (up 17 g)

  module First (g : S₊ 32 → S₊ 32) (wt : abs (degree 32 g) ≡ 2)
      (p : g north ≡ north) where
    u : S₊∙ 32 →∙ S₊∙ 32
    u = g , p
    v : S₊∙ 32 →∙ P.cofib∙ g
    v = P.inr , sym (cong P.inr p) ∙ sym (P.push north)
    i = π'∘∙Hom 31 v
    G = π'Gr 31 (P.cofib∙ g)
    j = π'∘∙Hom 31 u
    t = sign 31 u wt

    abstract
      hit : (x : π' 32 (S₊∙ 32)) → isInKer i (fst j x)
      hit = ST.elim (λ _ → ST.isSetPathImplicit) λ z →
        pointed (v ∘∙ (u ∘∙ z)) T.∣ P.inl tt , funExt (λ b → sym (P.push (fst z b))) ∣₁

      twice : (x : π' 32 (S₊∙ 32)) → pos 2 ℤ[ G ]· fst i x ≡ 1π' 32
      twice x = cong (λ n → pos n ℤ[ G ]· fst i x) (sym (fst (snd t)))
        ∙ Arithmetic.positive G (fst i x) (fst t) (sym (homPresℤ· i x (fst t)) ∙ cong (fst i)
            (sym (MooreIncidence.Action.scale 30 30 (30 , refl) u t x)) ∙ hit x)

      enough : Power 2 (P.cofib g)
      enough = based 2 {X = P.cofib∙ g} (isConnectedCofib 0 {f = g}
        (isConnectedFunCancel' g (λ _ → tt) 1
          (isConnected→isConnectedFun 2 (isConnectedSubtr 2 31 (sphereConnected 32)))
          (isConnected→isConnectedFun 1 (isConnectedSubtr 1 32 (sphereConnected 32)))))
        (λ x → T.rec (ST.squash₂ _ _) (λ { (v , t) → cong (pos 2 ℤ[ G ]·_) (sym t) ∙ twice v })
          (post-surjective 31 v (inrConnected 33 (λ _ → tt) g
            (isConnected→isConnectedFun 33 (sphereConnected 32))) x))

  abstract
    move : (k : ℕ) {A Z : Type₀} (u : A → Z) → isConnectedFun 33 u → isConnected 2 Z →
      (a : A) → Power k A → Power k Z
    move k u sur c a ex = based k {X = _ , u a} c
      (B.onto (π'∘∙Hom 31 (u , refl)) k (ex a) (post-surjective 31 (u , refl) sur))

  module At (w : Model.V) (a : Marked (Pair.j ∘∙ w)) (v : Lift.Lift) where
    model = Model.Axes.model v w a
    g = fst model
    weight = fst (snd model)
    e = Model.identify w a
    τ = fst e ∘ fst (snd (snd model))

    abstract
      high : isConnectedFun 17 τ
      high = isConnectedComp _ _ 17 (isEquiv→isConnected _ (snd e) 17) (snd (snd (snd model)))

      six : Power 2 (Susp^' 26 D)
      six = move 2 (up 18 τ) (isConnectedFunSubtr 33 2 _ (cf-up 18 17 τ high))
        (c-up 2 0 (isConnectedZero _)) north (place 2 (invEquiv (quotient 18 g (idEquiv _)))
          (First.enough (up 18 g) (cong abs (sym (higher g)) ∙ weight) refl))

      eight : Bounds → Power 4 (Susp^' 24 D)
      eight b = move 4 (up 16 τ) (cf-up 16 17 τ high)
        (c-up 2 0 (isConnectedZero _)) north (place 4 (invEquiv (quotient 16 g (idEquiv _)))
          (B.Cone.quotient 31 17 16 refl {A = S₊∙ 30} {B = S₊∙ 30} (up 16 g , refl)
            (isConnectedSubtr 17 14 (sphereConnected 30))
            (isConnectedSubtr 18 13 (sphereConnected 30))
            (isConnectedCofib 0 {f = up 16 g} (cf-up 1 0 (up 15 g) (λ _ → isConnectedZero _)))
            2 2 (Bounds.two b) (Bounds.one b)))

abstract
  six : Power 2 (Susp^' 26 D)
  six z x = T.rec (ST.squash₂ _ _) (λ { (w , a) → T.rec (ST.squash₂ _ _) (λ v → At.six w a v z x) Lift.exists }) marked

  eight : Bounds → Power 4 (Susp^' 24 D)
  eight b z x = T.rec (ST.squash₂ _ _) (λ { (w , a) → T.rec (ST.squash₂ _ _) (λ v → At.eight w a v b z x) Lift.exists }) marked
