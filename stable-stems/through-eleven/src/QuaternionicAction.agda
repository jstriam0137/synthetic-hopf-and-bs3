{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module QuaternionicAction where

-- The Hopf construction on the suspended rotation of S⁷ is, up to
-- sphere coordinates, the fifth suspension of the right action on S³.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Function using (idfun; _∘_)
open import Cubical.Foundations.Pointed using (_→∙_; invEquiv∙)
open import Cubical.Foundations.Equiv using (_≃_; compEquiv; invEquiv; idEquiv;
  equivToIso; invEq; retEq; secEq)
open import Cubical.Foundations.Isomorphism using (isoToEquiv)
open import Cubical.Data.Nat.Base using (ℕ; suc)
open import Cubical.HITs.Sn.Base using (S₊; S₊∙; ptSn)
open import Cubical.HITs.Sn.Multiplication using (joinSphereEquiv∙)
open import Cubical.HITs.Susp using (Susp; north; south; merid; suspFun; congSuspEquiv)
open import Cubical.HITs.Join as J using (join; inl; inr; push; join→)
import SyntheticGeometry.BS3.Polar.JoinMaps as JM
import SyntheticGeometry.BS3.LoopMultiplication as L
import SyntheticGeometry.BS3.Octahedral.SupplementsFromAgreement as Supplements
import SyntheticGeometry.BS3.Octahedral.PolarAgreement as Polar
open import TorsorDouble using (Q; module Octonions)
open import HopfAction using (hopf)
open import SingleAction using (module Add)
open import StemSeven.JamesJoin using (left; natural-left; up; Suspⁿ)

private
  module D = Supplements.Construction Polar.agreement

right : Q → Q → Q
right t x = D.multiply x t

private
  chart = invEquiv∙ (joinSphereEquiv∙ 3 3)

projection : S₊∙ 7 →∙ S₊∙ 4
projection = (hopf right ∘ fst (fst chart)) , cong (hopf right) (snd chart)

private
  module Raise {T X Y : Type₀} (n : ℕ) (P : T → X → Y) where
    module A = Add (S₊ n) P
    open A public using (action)
    source = compEquiv A.source (left n (join T X))
    target = compEquiv A.target (left n (Susp Y))

    abstract
      square : (z : join T (join (S₊ n) X)) →
        fst target (hopf action z) ≡ up (suc n) (hopf P) (fst source z)
      square z = cong (fst (left n _)) (A.square z)
        ∙ natural-left n (hopf P) (fst A.source z)

  module A = Raise 3 right
  module B = Raise 0 A.action
  JJ = join Q Q
  c = fst Octonions.coordinates
  e = fst D.sphere-to-loops

  enter : JJ ≃ Octonions.Fibre.Space
  enter = isoToEquiv (J.Iso→joinIso (equivToIso (idEquiv Q)) (equivToIso e))

  step : (a : Q) (x : JJ) → fst enter (A.action a x) ≡ Octonions.β a (fst enter x)
  step a (inl b) = refl
  step a (inr b) j = inr (L.preserves D.BS3∙ (S₊∙ 3) D.sphere-to-loops b a j)
  step a (push b d i) j = push b (L.preserves D.BS3∙ (S₊∙ 3) D.sphere-to-loops d a j) i

abstract
  seven : join Q Q ≃ S₊ 7
  seven = compEquiv enter c

  base : fst seven (inl north) ≡ ptSn 7
  base = snd Octonions.coordinates

  on-seven : (a : Q) (x : join Q Q) →
    fst seven (join→ (idfun Q) (right a) x) ≡ Octonions.rotate a (fst seven x)
  on-seven a x = cong (fst c) (step a x ∙ cong (Octonions.β a) (sym (retEq c (fst enter x))))

private

  suspend : {X Y U V : Type₀} (p : X → U) (q : Y → V) (f : X → Y) (g : U → V)
    (h : (x : X) → q (f x) ≡ g (p x)) (z : Susp X) →
    suspFun q (suspFun f z) ≡ suspFun g (suspFun p z)
  suspend p q f g h north = refl
  suspend p q f g h south = refl
  suspend p q f g h (merid x i) j = merid (h x j) i

  JK = join (S₊ 0) JJ
  eight : JK ≃ S₊ 8
  eight = compEquiv (left 0 JJ) (congSuspEquiv seven)

  act : Q → S₊ 8 → S₊ 8
  act t = suspFun (Octonions.rotate t)

  abstract
    on-eight : (a : Q) (x : JK) → fst eight (B.action a x) ≡ act a (fst eight x)
    on-eight a x = cong (suspFun (fst seven)) (natural-left 0 (A.action a) x)
      ∙ suspend (fst seven) (fst seven) (A.action a) (Octonions.rotate a)
        (on-seven a) (fst (left 0 JJ) x)

  change = JM.map-equiv (idEquiv Q) eight
  out = compEquiv B.target (congSuspEquiv A.target)

  natural : (z : join Q JK) → suspFun (fst eight) (hopf B.action z) ≡ hopf act (fst change z)
  natural (inl a) = refl
  natural (inr x) = refl
  natural (push a x i) j = merid (on-eight a x j) i

  liftEquiv : (n : ℕ) {X Y : Type₀} → X ≃ Y → Suspⁿ n X ≃ Suspⁿ n Y
  liftEquiv 0 p = p
  liftEquiv (suc n) p = congSuspEquiv (liftEquiv n p)

  chart-law : (n : ℕ) (z : Suspⁿ n JJ) →
    up n (hopf right) z ≡ up n (fst projection) (fst (liftEquiv n (invEquiv (fst chart))) z)
  chart-law 0 z = cong (hopf right) (sym (secEq (fst chart) z))
  chart-law (suc n) north = refl
  chart-law (suc n) south = refl
  chart-law (suc n) (merid z i) j = merid (chart-law n z j) i

  start = compEquiv B.source (congSuspEquiv A.source)

abstract
  source : join Q (S₊ 8) ≃ S₊ 12
  source = compEquiv (invEquiv change) (compEquiv start (liftEquiv 5 (invEquiv (fst chart))))

  target : S₊ 9 ≃ S₊ 9
  target = compEquiv (invEquiv (congSuspEquiv eight)) out

  square : (z : join Q (S₊ 8)) →
    fst target (hopf (λ t → suspFun (Octonions.rotate t)) z) ≡ up 5 (fst projection) (fst source z)
  square z = cong (fst target ∘ hopf act) (sym (secEq change z))
    ∙ cong (fst target) (sym (natural w))
    ∙ cong (fst out) (retEq (congSuspEquiv eight) (hopf B.action w))
    ∙ cong (suspFun (fst A.target)) (B.square w)
    ∙ suspend (fst A.source) (fst A.target) (hopf A.action) (up 4 (hopf right))
      A.square (fst B.source w)
    ∙ chart-law 5 (fst start w)
    where
    w : join Q JK
    w = invEq change z
