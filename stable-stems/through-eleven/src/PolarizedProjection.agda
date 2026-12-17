{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=120 #-}
module PolarizedProjection where

private
  module PolarizedAction where
    -- The polarized multiplication from the odd-prime calculation has
    -- a free endpoint y. Moving that endpoint acts simultaneously on
    -- both arguments and the output, including the entire mixed square.
    open import Cubical.Foundations.Prelude
    open import Cubical.Foundations.Function using (_∘_; idfun)
    open import Cubical.Foundations.Pointed using (Pointed; typ; pt; _≃∙_)
    open import Cubical.Foundations.Equiv using (_≃_; retEq; invEq)
    open import Cubical.Foundations.GroupoidLaws using (rUnit)
    open import Cubical.HITs.Sn.Base using (S₊; ptSn)
    open import Cubical.HITs.Join using (join; inl; inr; push; join→)
    open import Cubical.Homotopy.Loopspace using (Ω)
    open import Cubical.Homotopy.Connected using (isConnected)
    import SyntheticGeometry.BS3.LoopMultiplication as L
    open import CrossLow using (Q; Q∙; o)
    open import CrossBase using (Seven)
    import CrossClutch

    module Over {ℓ : Level} (P : Pointed ℓ) (e : Q∙ ≃∙ Ω P) (c : isConnected 2 (typ P)) where
      module C = CrossClutch.On P e c
      module M = C.X.M
      private
        open C using (source; target; section; chart; HS; HT)
        p = pt P
        T = typ P
        z : Seven
        z = inl o
        μ = M.multiply

        shift : {ℓ' : Level} {V : Type ℓ'} {x y : T} → x ≡ y → join V (p ≡ x) → join V (p ≡ y)
        shift q (inl a) = inl a
        shift q (inr b) = inr (b ∙ q)
        shift q (push a b i) = push a (b ∙ q) i

        shift-id : {ℓ' : Level} {V : Type ℓ'} {x : T} (u : join V (p ≡ x)) → shift refl u ≡ u
        shift-id (inl a) = refl
        shift-id (inr b) j = inr (rUnit b (~ j))
        shift-id (push a b i) j = push a (rUnit b (~ j)) i

        loop = fst (fst e)
        act : Q → Seven → Seven
        act a = join→ (idfun Q) (λ b → C.X.X b a)

        on-source : (a : Q) (w : Seven) → fst source (act a w) ≡ shift (loop a) (fst source w)
        on-source a (inl b) = refl
        on-source a (inr b) j = inr (L.preserves P Q∙ e b a j)
        on-source a (push b d i) j = push b (L.preserves P Q∙ e d a j) i

        on-target : (a : Q) (w : Seven) → fst target (act a w) ≡ shift (loop a) (fst target w)
        on-target a (inl b) = refl
        on-target a (inr b) j = inr (L.preserves P Q∙ e b a j)
        on-target a (push b d i) j = push (loop b) (L.preserves P Q∙ e d a j) i

        abstract
          move : {x y : T} (q : x ≡ y) (a : HT p x) (b : HS p x) →
            shift q (section p x a b) ≡ section p y (shift q a) (shift q b)
          move {x} = J (λ y q → (a : HT p x) (b : HS p x) →
            shift q (section p x a b) ≡ section p y (shift q a) (shift q b))
            (λ a b → shift-id _ ∙ sym (cong₂ (section p x) (shift-id a) (shift-id b)))

      abstract
        preserves : (a : Q) (x y : Seven) → act a (μ x y) ≡ μ (act a x) (act a y)
        preserves a x y = sym (retEq target _) ∙ cong (invEq target)
          (on-target a (μ x y) ∙ cong (shift (loop a)) (sym (chart x y))
            ∙ move (loop a) (fst target x) (fst source y)
            ∙ cong₂ (section p p) (sym (on-target a x)) (sym (on-source a y))
            ∙ chart (act a x) (act a y)) ∙ retEq target _

        left : (x : Seven) → μ z x ≡ x
        left (inl a) = C.X.Double.unit-left (inl a)
        left (inr b) = C.X.Double.unit-left (inr b)
        left (push a b i) = C.X.Double.unit-left (push a b i)

        right : (x : Seven) → μ x z ≡ x
        right (inl a) = C.X.Double.unit-right (inl a)
        right (inr b) = C.X.Double.unit-right (inr b)
        right (push a b i) = C.X.Double.unit-right (push a b i)

      module In (mark : Seven ≃ S₊ 7) (base : fst mark z ≡ ptSn 7)
        (r : Q → S₊ 7 → S₊ 7) (on : (a : Q) (w : Seven) → fst mark (act a w) ≡ r a (fst mark w)) where
        private
          to = fst mark
          back = invEq mark

        product : S₊ 7 → S₊ 7 → S₊ 7
        product x y = to (μ (back x) (back y))

        abstract
          recover : (w v : Seven) → product (to w) (to v) ≡ to (μ w v)
          recover w v = cong to (cong₂ μ (retEq mark w) (retEq mark v))

          unit-left : (x : S₊ 7) → product (ptSn 7) x ≡ x
          unit-left x = cong to (cong (λ b → μ b (back x)) (cong back (sym base) ∙ retEq mark z)
            ∙ left (back x)) ∙ Cubical.Foundations.Equiv.secEq mark x

          unit-right : (x : S₊ 7) → product x (ptSn 7) ≡ x
          unit-right x = cong to (cong (μ (back x)) (cong back (sym base) ∙ retEq mark z)
            ∙ right (back x)) ∙ Cubical.Foundations.Equiv.secEq mark x

          automorphism : (a : Q) (x y : S₊ 7) → r a (product x y) ≡ product (r a x) (r a y)
          automorphism a x y = sym (on a _) ∙ cong to (preserves a (back x) (back y)
            ∙ cong₂ μ (along x) (along y))
            where
            along : (w : S₊ 7) → act a (back w) ≡ back (r a w)
            along w = sym (retEq mark _) ∙ cong back (on a (back w)
              ∙ cong (r a) (Cubical.Foundations.Equiv.secEq mark w))

-- The polarized square has both required features. Its endpoint
-- action is multiplicative, and the same multiplication occurs in
-- the comparison on the fourth projective stage.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Equiv using (invEq; retEq; secEq)
open import Cubical.Foundations.Pointed using (invEquiv∙; _→∙_; pt)
open import Cubical.Data.Nat using (ℕ; zero; suc; _·_)
open import Cubical.Data.Unit using (tt)
open import Cubical.Data.Sigma using (Σ-cong-equiv-fst)
open import Cubical.HITs.Sn using (S₊; S₊∙; sphereConnected)
open import Cubical.HITs.Sn.Multiplication using (joinSphereEquiv∙)
open import Cubical.HITs.Susp using (north; merid; toSusp)
import Cubical.HITs.Pushout as P
import Cubical.HITs.PropositionalTruncation as T
open import Cubical.Homotopy.Connected using (isConnectedSubtr)
open import StemSeven.Projection using (SphereFibre)
import SyntheticGeometry.BS3.HopfJoin as Family
open import CrossBase using (twice)
open import CrossPower using (bottom)
open import TorsorDouble using (module Octonions)
import BS3Cross as X
import BS3Diagonal as D
import CofiberLoopPower
import CrossDiagonal
import QuaternionicAction as Q
import DivisionLaw

private
  module B = D.B
  module O = PolarizedAction.Over B.BS3∙ B.sphere-to-loops B.connected
  module C = CrossDiagonal.On B.BS3∙ B.sphere-to-loops B.connected
  module A = C.At D.t D.base D.over-three
  module M (k : ℕ) = C.C.Marked Q.seven k
  u = fst Q.seven
  e = invEquiv∙ (joinSphereEquiv∙ 7 7)

module Product = O.In Q.seven Q.base Octonions.rotate Q.on-seven

private
  open Product
  module F = Family.Construction (S₊∙ 7) product unit-left unit-right
    (isConnectedSubtr 2 6 (sphereConnected 7))
  module Law = DivisionLaw.On (S₊∙ 7) product unit-left unit-right
    (λ a → snd (F.left a)) (λ a → snd (F.right a))

module H = Law.H
module Action = H.Action Octonions.rotate (λ t x y → Product.automorphism t y x)

projection : S₊∙ 15 →∙ S₊∙ 8
projection = (λ x → H.p (fst (fst e) x)) , cong H.p (snd e)

module Power = CofiberLoopPower.On 14 (S₊∙ 8) projection

private
  same : (k : ℕ) (x : S₊ 8) → fst (Power.power k) x ≡ bottom k x
  same zero x = refl
  same (suc k) x = cong (toSusp (S₊∙ 8) x ∙_) (same k x)

  abstract
    read : (k : ℕ) → Power.Extension k → M.V.Law k
    read k (g , h) z w = Law.law (bottom k) (g (P.inl tt)) null (u (twice z)) (u (twice w))
      ∙ cong (λ x → cong (bottom k) (merid x)) (Product.recover (twice z) (twice w))
      where
      null : (v : H.JX) → g (P.inl tt) ≡ bottom k (H.p v)
      null v = cong g (P.push x) ∙ h (fst projection x) ∙ same k (fst projection x)
        ∙ cong (λ b → bottom k (H.p b)) (secEq (fst e) v)
        where
        x : S₊ 15
        x = invEq (fst e) v

abstract
  spherical : SphereFibre projection
  spherical = T.∣ Cubical.Foundations.Equiv.compEquiv
    (Σ-cong-equiv-fst {B = λ z → H.p z ≡ north} (fst e)) H.fibre ∣₁

  diagonal : (k : ℕ) → Power.Null k → T.∥ X.Result (16 · k) ∥₁
  diagonal k p = T.map (λ h → A.Build.result (16 · k) (M.settle k (read k h)))
    (Power.null→extension k p)
