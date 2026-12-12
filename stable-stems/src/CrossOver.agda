{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=120 #-}
module CrossOver where

-- An identification of the marked row in sphere coordinates
-- suffices to identify all rows on the actual path fibers.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed using (Pointed; typ; pt; _≃∙_)
open import Cubical.Foundations.Equiv
open import Cubical.Foundations.Equiv.Properties using (congEquiv)
open import Cubical.Foundations.Function using (_∘_)
open import Cubical.Data.Nat using (ℕ; _·_)
open import Cubical.HITs.Susp using (Susp; north; merid; suspFun; suspFunComp; congSuspIso)
open import Cubical.Foundations.Isomorphism using (isoToEquiv)
open import Cubical.HITs.Sn using (S₊; ptSn)
open import Cubical.Homotopy.Loopspace using (Ω)
open import Cubical.Homotopy.Connected using (isConnected)
import Cubical.HITs.PropositionalTruncation as T
open import StemSeven.JamesThirdStem using (EtaOnto)
open import CrossLow using (Q∙)
open import CrossBase using (Seven)
open import CrossPower using (Loops; bottom; induced; natural)
import CrossClutch
import CrossAction

private
  congSuspEquiv : ∀ {i j} {A : Type i} {B : Type j} → A ≃ B → Susp A ≃ Susp B
  congSuspEquiv h = isoToEquiv (congSuspIso (equivToIso h))

  module Change {ℓ : Level} {H F : Type ℓ} (s : Seven ≃ H) (t : F ≃ S₊ 7) (k : ℕ) where
    L : Loops F ≃ Loops (S₊ 7)
    L = congEquiv {x = north} {y = north} (congSuspEquiv (congSuspEquiv t))

    read : (f : H → F) (z : Susp Seven) →
      fst L (induced k f (suspFun (fst s) z)) ≡ induced k (fst t ∘ f ∘ fst s) z
    read f z = natural k (fst t) (suspFun f (suspFun (fst s) z))
      ∙ cong (bottom k) (λ i → suspFun (fst t) (suspFunComp f (fst s) (~ i) z))
      ∙ cong (bottom k) (λ i → suspFunComp (fst t) (f ∘ fst s) (~ i) z)

    abstract
      reflect : (f g : H → F) → induced k (fst t ∘ f ∘ fst s) ≡ induced k (fst t ∘ g ∘ fst s) →
        induced k f ≡ induced k g
      reflect f g h = funExt λ x →
        let u = congSuspEquiv s
            y = invEq u x
            a = read f y ∙ cong (λ j → j y) h ∙ sym (read g y)
        in cong (induced k f) (sym (secEq u x))
          ∙ invEq (congEquiv L) a ∙ cong (induced k g) (secEq u x)

module On {ℓ : Level} (P : Pointed ℓ) (e : Q∙ ≃∙ Ω P) (c : isConnected 2 (typ P)) where
  module C = CrossClutch.On P e c
  open C public using (HS; HT; section; comparison; source; target)
  p = pt P

  Constant : ℕ → typ P → Type ℓ
  Constant n x = (z z' : HT x x) → induced n (section x x z) ≡ induced n (section x x z')

  module Marked (mark : Seven ≃ S₊ 7) (k : ℕ) where
    open C.X using (module M; module Double)
    module V = CrossAction.On (S₊ 7) k (ptSn 7) (fst mark) M.multiply
    module D = CrossAction.On (S₊ 7) k (ptSn 7) (fst mark) Double.multiply

    private
      t = compEquiv (invEquiv target) mark

      row : (z : HT p p) →
        induced (16 · k) (fst t ∘ section p p z ∘ fst source)
          ≡ induced (16 · k) (fst mark ∘ M.multiply (invEq target z))
      row z = cong (induced (16 · k)) (funExt λ w →
        cong (fst t) (cong (λ u → section p p u (fst source w)) (sym (secEq target z))
          ∙ C.chart (invEq target z) w)
        ∙ cong (fst mark) (retEq target _))

    abstract
      settle : V.Law → Constant (16 · k) p
      settle h z z' = Change.reflect source t (16 · k) (section p p z) (section p p z')
        (row z ∙ V.constant h (invEq target z) (invEq target z') ∙ sym (row z'))

      close : EtaOnto → D.Law → T.∥ Constant (16 · k) p ∥₁
      close eta h = T.map (λ r → settle (λ z w → h z w
        ∙ cong (λ a → cong (bottom k) (Cubical.HITs.Susp.merid (fst mark a))) (sym (r z w))))
        (C.X.base eta)
