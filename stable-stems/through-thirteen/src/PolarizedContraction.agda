{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module PolarizedContraction where

-- Retain the nullhomotopy of the Hopf construction before passing to
-- homotopy classes. All coordinate changes use the same middle sphere.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.GroupoidLaws using (rUnit)
open import Cubical.Foundations.Function using (idfun; _∘_)
open import Cubical.Foundations.Pointed using (_→∙_; _∘∙_; invEquiv∙; const∙)
open import Cubical.Foundations.Equiv using (_≃_; compEquiv; invEquiv; invEq; retEq; secEq)
open import Cubical.Data.Nat using (ℕ)
open import Cubical.Data.Sigma using (ΣPathP)
open import Cubical.HITs.Sn using (S₊; S₊∙)
open import Cubical.HITs.Sn.Multiplication using (joinSphereEquiv∙)
open import Cubical.HITs.Join using (join; join→; inl; inr; push)
open import Cubical.HITs.Susp using (Susp; north; south; merid; suspFun; suspFun∙; suspFunComp)
open import StemSeven.JamesJoin using (left; natural-left; up)
open import TorsorDouble using (Q; module Octonions)
open import HopfAction using (hopf)
open import SingleAction using (module Add)
open import SuspendedDouble using (compose-up)
import ActionCancellation as AC
import QuaternionicComparison as QA
import PolarizedProjection as P

Contraction : {X Y : Type₀} → (X → Y) → Type₀
Contraction {X} {Y} f = Σ[ y ∈ Y ] ((x : X) → f x ≡ y)

private
  id : {A : Type₀} → A → A
  id = idfun _

  abstract
    trivial : {T X Y : Type₀} (u : T → X → Y) (f : X → Y) →
      ((t : T) (x : X) → u t x ≡ f x) → Contraction (hopf u)
    trivial {T} u f p = subst (λ a → Contraction (hopf a))
      (sym (funExt {g = λ (_ : T) → f} λ t → funExt (p t)))
      (north , λ
        { (inl t) → refl
        ; (inr x) → sym (merid (f x))
        ; (push t x i) → λ j → merid (f x) (i ∧ ~ j) })

module Stabilize {X Y : Type₀} (u : Q → X → Y) (p : X → Y) where
  private
    module A = Add (S₊ 7) u
    e = compEquiv A.source (left 7 (join Q X))
    t = fst (left 7 (Susp Y)) ∘ fst A.target
    g = up 8 (hopf u)

  abstract
    contract : ((a : Q) (w : join (S₊ 7) X) → A.action a w ≡ join→ id p w) →
      Contraction g
    contract h = t (fst v) , λ x → cong g (sym (secEq e x)) ∙ along (invEq e x)
      where
      v : Contraction (hopf A.action)
      v = trivial A.action (join→ id p) h
      along : (z : join Q (join (S₊ 7) X)) → g (fst e z) ≡ t (fst v)
      along z = sym (natural-left 7 (hopf u) (fst A.source z))
        ∙ cong (fst (left 7 (Susp Y))) (sym (A.square z)) ∙ cong t (snd v z)


module Transport {X Y Z U V : Type₀} (n : ℕ) (q : Z → V) (d : Y → Z) (p : X → Y)
    (s : U → V) (a : X → U) (compare-all : (x : X) → q (d (p x)) ≡ s (a x)) where
  abstract
    transport-all : Contraction (up n a) → Contraction (up n q ∘ up n d ∘ up n p)
    transport-all (z , h) = up n s z , λ x → funExt⁻ path x ∙ cong (up n s) (h x)
      where
      path : up n q ∘ up n d ∘ up n p ≡ up n s ∘ up n a
      path = sym (compose-up n q (d ∘ p) ∙ cong (up n q ∘_) (compose-up n d p))
        ∙ cong (up n) (funExt compare-all) ∙ compose-up n s a

private
  abstract
    through : {X Y Z : Type₀} (n : ℕ) (a : Y → Z) (r : X → Y) →
      Contraction (up n a) → Contraction (up n (a ∘ r))
    through n a r (z , h) = z , λ x → funExt⁻ (compose-up n a r) x ∙ h (up n r x)

    three : {X Y Z U : Type₀} (f : Z → U) (d : Y → Z) (g : X → Y) →
      suspFun∙ (f ∘ d ∘ g) ≡ suspFun∙ f ∘∙ (suspFun∙ d ∘∙ suspFun∙ g)
    three f d g = ΣPathP (suspFunComp f (d ∘ g) , rUnit refl)
      ∙ cong (suspFun∙ f ∘∙_) (ΣPathP (suspFunComp d g , rUnit refl))

-- d is allowed to have either orientation. Its suspension acts by
-- an equivalence on the seventh stem, so it need never be replaced
-- by a signed identity in the defining system.
d : S₊ 12 ≃ S₊ 12
d = compEquiv (invEquiv (left 3 (S₊ 8))) QA.source

private
  module D = AC.D
  module A = AC.Rotations (S₊ 7) AC.swap-seven P.H.p Octonions.rotate
    Octonions.rotate-unit P.Action.equivariant

  e = fst (invEquiv∙ (joinSphereEquiv∙ 7 7))
  v : Q → S₊ 8 → S₊ 8
  v a = suspFun (Octonions.rotate a)
  b = join→ (λ t → D.multiply t t) (fst e)
  j = join→ (idfun Q) (fst P.projection)
  t = left 3 (S₊ 15)
  p = up 4 (fst P.projection)
  q = up 5 (fst QA.projection)

  abstract
    compare : (z : join Q (S₊ 15)) → hopf v (j z) ≡ hopf A.single (b z)
    compare (inl a) = refl
    compare (inr x) = refl
    compare (push a x i) k = merid (A.twice D.multiply AC.rotate-square a (fst e x) (~ k)) i

    middle : (z : join Q (S₊ 15)) → fst QA.source (j z) ≡ fst d (p (fst t z))
    middle z = cong (fst QA.source) (sym (retEq (left 3 (S₊ 8)) (j z))
      ∙ cong (invEq (left 3 (S₊ 8))) (natural-left 3 (fst P.projection) z))

    compare-all : (x : S₊ 19) → q (fst d (p x)) ≡
      fst QA.target (hopf A.single (b (invEq t x)))
    compare-all x = cong (q ∘ fst d ∘ p) (sym (secEq t x))
      ∙ cong q (sym (middle z)) ∙ sym (QA.square (j z)) ∙ cong (fst QA.target) (compare z)
      where
      z : join Q (S₊ 15)
      z = invEq t x

    before : Contraction (up 8 q ∘ up 8 (fst d) ∘ up 8 p)
    before = Transport.transport-all 8 q (fst d) p (fst QA.target) (hopf A.single ∘ b ∘ invEq t)
      compare-all (through 8 (hopf A.single) (b ∘ invEq t)
        (Stabilize.contract A.single P.H.p A.constant))

  abstract
    pointed : {X Y : Type₀} (f : X → Y) → Contraction f →
      suspFun∙ f ≡ const∙ _ _
    pointed {X} f (z , h) = cong suspFun∙ (funExt h) ∙ ΣPathP (funExt path , refl)
      where
      path : (x : Susp X) → suspFun (λ (_ : X) → z) x ≡ north
      path north = refl
      path south = sym (merid z)
      path (merid u i) j = merid z (i ∧ ~ j)

first : S₊∙ 21 →∙ S₊∙ 18
first = suspFun∙ (up 13 (fst QA.projection))

change : S₊∙ 21 →∙ S₊∙ 21
change = suspFun∙ (up 8 (fst d))

second : S₊∙ 28 →∙ S₊∙ 21
second = change ∘∙ suspFun∙ (up 12 (fst P.projection))

abstract
  product : first ∘∙ second ≡ const∙ _ _
  product = sym (three (up 8 q) (up 8 (fst d)) (up 8 p)) ∙ pointed (up 8 q ∘ up 8 (fst d) ∘ up 8 p) before
