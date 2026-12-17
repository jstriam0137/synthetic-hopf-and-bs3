{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module CellExponent where

-- An exponent for a cell attachment in the excision range. A class
-- with trivial top coordinate lifts to the previous skeleton.
open import Cubical.Foundations.Prelude
import Cubical.Foundations.HLevels
open import Cubical.Foundations.Function using (_∘_)
open import Cubical.Foundations.Equiv using (invEq; retEq)
open import Cubical.Foundations.Pointed
open import Cubical.Data.Nat using (ℕ; suc; _+_; _·_; +-comm)
open import Cubical.Data.Unit using (tt)
open import Cubical.Data.Int.Base using (pos)
open import Cubical.HITs.Sn using (S₊; S₊∙; ptSn; sphereConnected)
import Cubical.HITs.SetTruncation as ST
import Cubical.HITs.PropositionalTruncation as T
import Cubical.HITs.Pushout as P
import Cubical.HITs.Truncation as Tr
open import Cubical.Homotopy.Connected
open import Cubical.Homotopy.Group.Base using (π'Gr; π'∘∙Hom; 1π')
open import Cubical.Algebra.Group.Morphisms using (IsGroupHom; isInIm; isInKer)
open import Cubical.Algebra.Group.ZAction using (_ℤ[_]·_; homPresℤ·)
open import StemSeven.PairCollapse using (collapse; module Under)
open import StemSeven.CircleExponents using (Exponent)
open import StemThree.TwoPrimaryReadout using (multiply)
open import CellObstruction using (pointed; free)
open import FibreConeExcision using (module Attachment)

module At {X : Pointed₀} (d : ℕ) (u : S₊ (7 + d) → typ X) (c : isConnected 8 (typ X)) where
  Y = P.cofib∙ u
  inc₀ : typ X → typ Y
  inc₀ = P.inr

  q : Y →∙ S₊∙ (8 + d)
  q = collapse , refl

  abstract
    connected : isConnectedFun 8 inc₀
    connected = inrConnected 8 (λ _ → tt) u (isConnected→isConnectedFun 8
      (isConnectedSubtr 8 d (subst (λ j → isConnected j (S₊ (7 + d))) (+-comm 8 d) (sphereConnected (7 + d)))))

    next : isConnected 8 (typ Y)
    next = isConnectedFun→isConnected 8 (isConnectedFunCancel inc₀ (λ _ → tt) 7
      (isConnectedFunSubtr 7 1 _ connected) (isConnected→isConnectedFun 8 c))

  module Exact (k a b : ℕ) (eq : a + b ≡ suc k + 1)
      (cx : isConnected (suc a) (typ X)) (ci : isConnectedFun (suc b) inc₀)
      (p : u (ptSn (7 + d)) ≡ pt X) where
    i : X →∙ Y
    i = P.inr , sym (cong P.inr p) ∙ sym (P.push (ptSn (7 + d)))
    module B = Attachment k a b eq cx i ci
    G = π'Gr k Y
    inc = π'∘∙Hom k i
    top = π'∘∙Hom k q
    private
      abstract
        trivial : (x : fst G) → isInKer top x → isInKer (π'∘∙Hom k B.j) x
        trivial = ST.elim (λ _ → isProp→isSet
          (Cubical.Foundations.HLevels.isPropΠ λ _ → ST.squash₂ _ _))
          λ y p → pointed (B.j ∘∙ y) (T.map (λ { (v , e) →
            let h = Under.sphere u
            in invEq h v , funExt λ z → sym (retEq h (P.inr (fst y z)))
              ∙ cong (invEq h) (Under.law u (fst y z) ∙ funExt⁻ e z) }) (free (q ∘∙ y) p))
    abstract
      kernel : (x : fst G) → isInKer top x → isInIm inc x
      kernel x p = B.kernel x (trivial x p)

      bound : (m n : ℕ) → Exponent m (π'Gr k X) → Exponent n (π'Gr k (S₊∙ (8 + d))) →
        Exponent (m · n) G
      bound m n low high x = T.rec (ST.squash₂ _ _) (λ { (v , e) →
        multiply G x m n ∙ cong (pos m ℤ[ G ]·_) (sym e) ∙ sym (homPresℤ· inc v (pos m))
        ∙ cong (fst inc) (low v) ∙ IsGroupHom.pres1 (snd inc) })
        (kernel _ (homPresℤ· top x (pos n) ∙ high (fst top x)))

  module Thirteen (p : u (ptSn (7 + d)) ≡ pt X) = Exact 12 7 7 refl c connected p

  abstract
    exponent : (m n : ℕ) → Exponent m (π'Gr 12 X) → Exponent n (π'Gr 12 (S₊∙ (8 + d))) →
      Exponent (m · n) (π'Gr 12 Y)
    exponent m n low high x = Tr.rec (ST.squash₂ _ _) (λ p → Thirteen.bound p m n low high x)
      (fst (isConnectedPath 1 (isConnectedSubtr 2 6 c) (u (ptSn (7 + d))) (pt X)))
